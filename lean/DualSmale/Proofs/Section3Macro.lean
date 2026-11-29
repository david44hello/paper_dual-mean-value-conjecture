/-
DualSmale — Chebyshev minimal deviation, Proposition 3.1 scale bounds, and Proposition 3.2 counting.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Defs.RatPos
public import DualSmale.Defs.BackgroundFacts
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.RationalPositivity
public import DualSmale.Proofs.LinearAssembly
public import DualSmale.Proofs.MacroAndFinalCore
public import DualSmale.Proofs.LemniscateConnected
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

/-! ### Part 1: Chebyshev Minimal Deviation Theorem on `[0, R]` -/

private def chebT : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C 2 * X * chebT (n + 1) - chebT n

private lemma chebT_eval_cos : ∀ (n : ℕ) (θ : ℝ),
    (chebT n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebT]
  | 1, θ => by simp [chebT]
  | n + 2, θ => by
    simp only [chebT, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, chebT_eval_cos (n + 1) θ, chebT_eval_cos n θ]
    have h1 : (((n + 2 : ℕ) : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : ((n : ℝ) * θ) = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring

private lemma chebT_deg_and_lead : ∀ n : ℕ, 1 ≤ n →
    (chebT n).natDegree = n ∧ (chebT n).leadingCoeff = (2 : ℝ) ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 =>
      simp [chebT]
    | 2 =>
      have h2 : chebT 2 = C 2 * X ^ 2 - 1 := by
        simp only [chebT]
        ring
      rw [h2]
      have hlt : (1 : ℝ[X]).natDegree < (C 2 * X ^ 2 : ℝ[X]).natDegree := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0),
          Polynomial.natDegree_X_pow]
        omega
      have hdeg : (C 2 * X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
          Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), Polynomial.natDegree_X_pow]
      have hlead : (C 2 * X ^ 2 - 1 : ℝ[X]).leadingCoeff = 2 := by
        rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt),
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow,
          mul_one]
      exact ⟨hdeg, by simpa using hlead⟩
    | m + 3 =>
      have ih1 := ih (m + 2) (by omega) (by omega)
      have ih0 := ih (m + 1) (by omega) (by omega)
      have hne1 : chebT (m + 2) ≠ 0 := by
        intro h0
        have := ih1.1
        rw [h0, Polynomial.natDegree_zero] at this
        omega
      have h2X_ne : (C 2 * X : ℝ[X]) ≠ 0 := by
        intro h0
        have := congr_arg (fun p : ℝ[X] => p.coeff 1) h0
        simp at this
      have hmul_deg : (C 2 * X * chebT (m + 2)).natDegree = m + 3 := by
        rw [Polynomial.natDegree_mul h2X_ne hne1,
          Polynomial.natDegree_C_mul_X (2 : ℝ) (by norm_num), ih1.1]
        omega
      have hlt : (chebT (m + 1)).natDegree < (C 2 * X * chebT (m + 2)).natDegree := by
        rw [ih0.1, hmul_deg]
        omega
      have hrec : chebT (m + 3) = C 2 * X * chebT (m + 2) - chebT (m + 1) := rfl
      have hdeg : (chebT (m + 3)).natDegree = m + 3 := by
        rw [hrec, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hmul_deg]
      have hlead : (chebT (m + 3)).leadingCoeff = (2 : ℝ) ^ (m + 2) := by
        rw [hrec, Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt),
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_X, mul_one, ih1.2]
        have : m + 2 - 1 = m + 1 := by omega
        rw [this, ← pow_succ']
      exact ⟨hdeg, hlead⟩

/-- Chebyshev minimal-deviation theorem on `[0, R]` for monic real polynomials of degree `d ≥ 1`. -/
theorem prop_3_1_chebyshev_minimal_deviation (d : ℕ) (hd : 1 ≤ d) (R : ℝ) (hR : 0 < R)
    (Q : ℝ[X]) (hmonic : Q.Monic) (hdeg : Q.natDegree = d) :
    ∃ x ∈ Set.Icc 0 R, 2 * (R / 4) ^ d ≤ |Q.eval x| := by
  by_contra hall
  push Not at hall
  set c : ℝ := 2 * (R / 4) ^ d
  have hc_pos : 0 < c := by dsimp [c]; positivity
  set L : ℝ[X] := C (2 / R) * X - 1
  have h2R_ne : (2 / R : ℝ) ≠ 0 := by positivity
  have hL_deg : L.natDegree = 1 := by
    dsimp [L]
    have hlt : (1 : ℝ[X]).natDegree < (C (2 / R) * X : ℝ[X]).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X _ h2R_ne]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_C_mul_X _ h2R_ne]
  have hL_lead : L.leadingCoeff = 2 / R := by
    dsimp [L]
    have hlt : (1 : ℝ[X]).natDegree < (C (2 / R) * X : ℝ[X]).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X _ h2R_ne]
      omega
    rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hlt),
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
  set Pcheb : ℝ[X] := C c * (chebT d).comp L
  obtain ⟨hTd_deg, hTd_lead⟩ := chebT_deg_and_lead d hd
  have hcomp_deg : ((chebT d).comp L).natDegree = d := by
    rw [Polynomial.natDegree_comp, hTd_deg, hL_deg, mul_one]
  have hPcheb_deg : Pcheb.natDegree = d := by
    dsimp [Pcheb]
    rw [Polynomial.natDegree_C_mul (ne_of_gt hc_pos), hcomp_deg]
  have hPcheb_lead : Pcheb.leadingCoeff = 1 := by
    dsimp [Pcheb]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by rw [hL_deg]; omega),
      hTd_lead, hTd_deg, hL_lead]
    dsimp [c]
    have h4pow : (4 : ℝ) ^ d = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by
      rw [← mul_pow]; norm_num
    have h2pow : (2 : ℝ) * (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hRne : R ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hR)
    have h2ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
    rw [div_pow, div_pow, h4pow]
    calc
      2 * (R ^ d / (2 ^ d * 2 ^ d)) * (2 ^ (d - 1) * (2 ^ d / R ^ d))
          = (2 * 2 ^ (d - 1)) * (R ^ d / R ^ d) * (2 ^ d / (2 ^ d * 2 ^ d)) := by ring
      _ = 2 ^ d * 1 * (2 ^ d / (2 ^ d * 2 ^ d)) := by rw [h2pow, div_self hRne]
      _ = 1 := by field_simp [h2ne]
  -- D = Pcheb - Q has degree < d
  set D : ℝ[X] := Pcheb - Q
  have hD_deg_lt : D.natDegree < d ∨ D = 0 := by
    by_cases hD0 : D = 0
    · exact Or.inr hD0
    · left
      have hle : D.natDegree ≤ d :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (le_of_eq hPcheb_deg) (le_of_eq hdeg))
      have hne_d : D.natDegree ≠ d := by
        intro heq
        have htop : D.coeff d = 0 := by
          dsimp [D]
          rw [Polynomial.coeff_sub]
          have h1 : Pcheb.coeff d = 1 := by rw [← hPcheb_deg]; exact hPcheb_lead
          have h2 : Q.coeff d = 1 := by rw [← hdeg]; exact hmonic.leadingCoeff
          rw [h1, h2, sub_self]
        have hlead_ne : D.coeff d ≠ 0 := by
          rw [← heq]
          exact Polynomial.leadingCoeff_ne_zero.mpr hD0
        exact hlead_ne htop
      omega
  -- Equioscillation nodes y_j = R * (1 + cos((d - j) * π / d)) / 2, strictly increasing in j
  set y : Fin (d + 1) → ℝ := fun j =>
    R * (1 + Real.cos (((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ))) / 2
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_strict : StrictMono y := by
    intro i j hij
    dsimp [y]
    have hlt_nat : d - j.1 < d - i.1 := by omega
    have harg_lt :
        ((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ) < ((d - i.1 : ℕ) : ℝ) * Real.pi / (d : ℝ) := by
      apply div_lt_div_of_pos_right _ hdR_pos
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hlt_nat) Real.pi_pos
    have h0 : 0 ≤ ((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ) := by positivity
    have hpi : ((d - i.1 : ℕ) : ℝ) * Real.pi / (d : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hdR_pos]
      have : ((d - i.1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d i.1)
      nlinarith [Real.pi_pos]
    have hcos := Real.strictAntiOn_cos ⟨h0, le_trans (le_of_lt harg_lt) hpi⟩
      ⟨le_trans h0 (le_of_lt harg_lt), hpi⟩ harg_lt
    nlinarith
  have hy_mem : ∀ j : Fin (d + 1), y j ∈ Set.Icc 0 R := by
    intro j
    dsimp [y]
    have h1 := Real.neg_one_le_cos (((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ))
    have h2 := Real.cos_le_one (((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ))
    constructor <;> nlinarith
  have hPcheb_y : ∀ j : Fin (d + 1), Pcheb.eval (y j) = c * (-1 : ℝ) ^ (d - j.1) := by
    intro j
    dsimp [Pcheb, L]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    have harg : 2 / R * y j - 1 = Real.cos (((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) := by
      dsimp [y]
      field_simp [ne_of_gt hR]
      ring
    rw [harg, chebT_eval_cos]
    have hmul : (d : ℝ) * (((d - j.1 : ℕ) : ℝ) * Real.pi / (d : ℝ)) =
        ((d - j.1 : ℕ) : ℝ) * Real.pi := by
      field_simp [ne_of_gt hdR_pos]
    rw [hmul, Real.cos_nat_mul_pi]
  have hD_sign : ∀ j : Fin (d + 1),
      (Even (d - j.1) → 0 < D.eval (y j)) ∧ (Odd (d - j.1) → D.eval (y j) < 0) := by
    intro j
    have hQj : |Q.eval (y j)| < c := hall (y j) (hy_mem j)
    have hQbounds := abs_lt.mp hQj
    have hDj : D.eval (y j) = c * (-1 : ℝ) ^ (d - j.1) - Q.eval (y j) := by
      dsimp [D]
      rw [Polynomial.eval_sub, hPcheb_y j]
    constructor
    · intro hev
      rw [hDj, hev.neg_one_pow, mul_one]
      linarith
    · intro hodd
      rw [hDj, hodd.neg_one_pow, mul_neg_one]
      linarith
  have hD_ne0 : D ≠ 0 := by
    intro h0
    have hval := congr_arg (fun p : ℝ[X] => p.eval (y ⟨0, by omega⟩)) h0
    rw [Polynomial.eval_zero] at hval
    rcases Nat.even_or_odd (d - 0) with hev | hodd
    · linarith [(hD_sign ⟨0, by omega⟩).1 hev]
    · linarith [(hD_sign ⟨0, by omega⟩).2 hodd]
  -- IVT gives a root r_k ∈ (y_k, y_{k+1}) for each k : Fin d
  have hex_root : ∀ k : Fin d,
      ∃ r ∈ Set.Ioo (y ⟨k.1, by omega⟩) (y ⟨k.1 + 1, by omega⟩), D.eval r = 0 := by
    intro k
    set a := y ⟨k.1, by omega⟩
    set b := y ⟨k.1 + 1, by omega⟩
    have hab : a < b := hy_strict (show (⟨k.1, by omega⟩ : Fin (d + 1)) < ⟨k.1 + 1, by omega⟩ from
      by simp [Fin.lt_def])
    have hcont : ContinuousOn (fun x => D.eval x) (Set.Icc a b) := D.continuous.continuousOn
    have hsub : d - k.1 = (d - (k.1 + 1)) + 1 := by omega
    rcases Nat.even_or_odd (d - k.1) with hev | hodd
    · have ha_pos : 0 < D.eval a := (hD_sign ⟨k.1, by omega⟩).1 hev
      have hodd' : Odd (d - (k.1 + 1)) := by
        rw [hsub] at hev
        exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      have hb_neg : D.eval b < 0 := (hD_sign ⟨k.1 + 1, by omega⟩).2 hodd'
      exact intermediate_value_Ioo' (le_of_lt hab) hcont ⟨hb_neg, ha_pos⟩
    · have ha_neg : D.eval a < 0 := (hD_sign ⟨k.1, by omega⟩).2 hodd
      have hev' : Even (d - (k.1 + 1)) := by
        rw [hsub] at hodd
        exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have hb_pos : 0 < D.eval b := (hD_sign ⟨k.1 + 1, by omega⟩).1 hev'
      exact intermediate_value_Ioo (le_of_lt hab) hcont ⟨ha_neg, hb_pos⟩
  choose r hr_mem hr_zero using hex_root
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : r i < y ⟨i.1 + 1, by omega⟩ := (hr_mem i).2
      have h2 : y ⟨i.1 + 1, by omega⟩ ≤ y ⟨j.1, by omega⟩ :=
        hy_strict.monotone (show (⟨i.1 + 1, by omega⟩ : Fin (d + 1)) ≤ ⟨j.1, by omega⟩ from
          by simp [Fin.le_def]; omega)
      have h3 : y ⟨j.1, by omega⟩ < r j := (hr_mem j).1
      linarith
    · have h1 : r j < y ⟨j.1 + 1, by omega⟩ := (hr_mem j).2
      have h2 : y ⟨j.1 + 1, by omega⟩ ≤ y ⟨i.1, by omega⟩ :=
        hy_strict.monotone (show (⟨j.1 + 1, by omega⟩ : Fin (d + 1)) ≤ ⟨i.1, by omega⟩ from
          by simp [Fin.le_def]; omega)
      have h3 : y ⟨i.1, by omega⟩ < r i := (hr_mem i).1
      linarith
  have hsub_roots : Finset.image r Finset.univ ⊆ D.roots.toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne0, Polynomial.IsRoot.def]
    exact hr_zero k
  have hcard1 : (Finset.image r Finset.univ).card = d := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_fin]
  have hcard_le : d ≤ D.natDegree := by
    calc
      d = (Finset.image r Finset.univ).card := hcard1.symm
      _ ≤ D.roots.toFinset.card := Finset.card_le_card hsub_roots
      _ ≤ D.roots.card := Multiset.toFinset_card_le _
      _ ≤ D.natDegree := Polynomial.card_roots' _
  rcases hD_deg_lt with hlt | h0
  · omega
  · exact hD_ne0 h0

/-! ### Part 2: Proposition 3.1 First Display & Full Proposition 3.1 -/

private lemma norm_multiset_prod_complex (s : Multiset ℂ) : ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [ih]

private lemma norm_leadingCoeff_eq_critGeomMean {d : ℕ} (hd : 2 ≤ d)
    {P : ℂ[X]} (hP : IsNormalized d P) :
    ‖P.leadingCoeff‖ = critGeomMean P ^ (d - 1) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP'_ne : P.derivative ≠ 0 := derivative_ne_zero_of_natDegree hd hP.1
  have hP'_deg : P.derivative.natDegree = d - 1 := natDegree_derivative_eq_sub_one hd hP.1
  have hP'_lead : P.derivative.leadingCoeff = (d : ℂ) * P.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hP'_deg, Polynomial.coeff_derivative]
    have hsub : d - 1 + 1 = d := by omega
    rw [hsub, ← hP.1, ← Polynomial.leadingCoeff, hP.1]
    have hdcast : (((d - 1 : ℕ) : ℂ) + 1) = (d : ℂ) := by
      exact_mod_cast (by omega : d - 1 + 1 = d)
    rw [hdcast, mul_comm]
  have hsp : P.derivative.Splits := IsAlgClosed.splits P.derivative
  have hfac := congr_arg (fun q : ℂ[X] => q.eval 0) hsp.eq_prod_roots
  rw [hP.2.2, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hfac
  have hnorm1 := congr_arg norm hfac
  rw [norm_one, norm_mul, norm_multiset_prod_complex] at hnorm1
  have hmap_norm :
      ((P.derivative.roots.map (fun r => X - C r)).map (fun q => q.eval 0)).map norm =
        (criticalCopies P).map (fun c : ℂ => ‖c‖) := by
    unfold criticalCopies
    rw [Multiset.map_map, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro c _
    simp
  rw [hmap_norm] at hnorm1
  have hcrit_pos : ∀ c ∈ criticalCopies P, 0 < ‖c‖ := by
    intro c hc
    have h0 : c ≠ 0 := by
      intro hc0
      subst hc0
      have hroot : P.derivative.eval 0 = 0 := (Polynomial.mem_roots hP'_ne).mp hc
      rw [hP.2.2] at hroot
      exact one_ne_zero hroot
    exact norm_pos_iff.mpr h0
  have hprod_pos : 0 < ((criticalCopies P).map (fun c : ℂ => ‖c‖)).prod := by
    apply Multiset.prod_pos
    intro r hr
    rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
    exact hcrit_pos c hc
  have hprod_inv :
      ((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod =
        (((criticalCopies P).map (fun c : ℂ => ‖c‖)).prod)⁻¹ := by
    have hcomp :
        (criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹) =
          ((criticalCopies P).map (fun c : ℂ => ‖c‖)).map Inv.inv := by
      rw [Multiset.map_map]; rfl
    rw [hcomp, Multiset.prod_map_inv]
    simp
  have hGpow : critGeomMean P ^ (d - 1) = ((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod := by
    unfold critGeomMean
    rw [hP.1, one_div]
    have hnn : 0 ≤ ((criticalCopies P).map (fun c : ℂ => ‖c‖⁻¹)).prod := by
      rw [hprod_inv]
      exact inv_nonneg.mpr (le_of_lt hprod_pos)
    exact Real.rpow_inv_natCast_pow hnn (by omega)
  rw [hGpow, hprod_inv]
  rw [hP'_lead, norm_mul, Complex.norm_natCast] at hnorm1
  have hprod_ne : ((criticalCopies P).map (fun c : ℂ => ‖c‖)).prod ≠ 0 := ne_of_gt hprod_pos
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  field_simp [hd_ne, hprod_ne]
  linarith [hnorm1]

private lemma maxCritRadius_attained_sec3 {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P) :
    (∃ c ∈ criticalPoints P, maxCritRadius P = ‖c‖) ∧
    (∀ c ∈ criticalPoints P, ‖c‖ ≤ maxCritRadius P) ∧
    0 < maxCritRadius P := by
  have hset := criticalPoints_eq_coe_finset hd hP.1
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hP.1
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖c‖) hne
  have hc₀S : c₀ ∈ criticalPoints P := by rw [hset]; exact hc₀_mem
  have hgr : IsGreatest ((fun c : ℂ => ‖c‖) '' criticalPoints P) ‖c₀‖ :=
    ⟨⟨c₀, hc₀S, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hc₀_max c hc⟩
  have hsup : maxCritRadius P = ‖c₀‖ := hgr.csSup_eq
  have hc₀_ne0 : c₀ ≠ 0 := by
    intro h0; subst h0; exact one_ne_zero (by rw [← hP.2.2]; exact hc₀S)
  exact ⟨⟨c₀, hc₀S, hsup⟩, fun c hc => by rw [hsup]; rw [hset] at hc; exact hc₀_max c hc,
    by rw [hsup]; exact norm_pos_iff.mpr hc₀_ne0⟩

private lemma maxCritValue_le_D_mul_R {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P) :
    0 ≤ maxCritValue P ∧
    (∀ c ∈ criticalPoints P, ‖P.eval c‖ ≤ maxCritValue P) ∧
    maxCritValue P ≤ dualSmaleD0 P * maxCritRadius P := by
  have hset := criticalPoints_eq_coe_finset hd hP.1
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hP.1
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖P.eval c‖) hne
  have hc₀S : c₀ ∈ criticalPoints P := by rw [hset]; exact hc₀_mem
  have hgr : IsGreatest ((fun c : ℂ => ‖P.eval c‖) '' criticalPoints P) ‖P.eval c₀‖ :=
    ⟨⟨c₀, hc₀S, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hc₀_max c hc⟩
  have hsup : maxCritValue P = ‖P.eval c₀‖ := hgr.csSup_eq
  obtain ⟨_, hR_ge, _⟩ := maxCritRadius_attained_sec3 hd hP
  have ha0 : P.derivative.eval 0 ≠ 0 := by rw [hP.2.2]; exact one_ne_zero
  obtain ⟨_, _, hne0, _, hD_ge⟩ := dualSmaleD_attained d hd P hP.1 0 ha0
  have hle_DR : maxCritValue P ≤ dualSmaleD0 P * maxCritRadius P := by
    rw [hsup]
    have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr (hne0 c₀ hc₀S)
    have hsec : secantRatio P 0 c₀ = ‖P.eval c₀‖ / ‖c₀‖ := by
      unfold secantRatio
      rw [hP.2.1, hP.2.2, sub_zero, sub_zero, mul_one, norm_div]
    have h1 : ‖P.eval c₀‖ / ‖c₀‖ ≤ dualSmaleD0 P := by rw [← hsec]; exact hD_ge c₀ hc₀S
    have h2 : ‖P.eval c₀‖ ≤ dualSmaleD0 P * ‖c₀‖ := (div_le_iff₀ hc₀_pos).mp h1
    have hD_nn : 0 ≤ dualSmaleD0 P := le_trans (div_nonneg (norm_nonneg _) (le_of_lt hc₀_pos)) h1
    exact le_trans h2 (mul_le_mul_of_nonneg_left (hR_ge c₀ hc₀S) hD_nn)
  exact ⟨by rw [hsup]; exact norm_nonneg _,
    fun c hc => by rw [hsup]; rw [hset] at hc; exact hc₀_max c hc, hle_DR⟩

/-- Proposition 3.1 (`prop:lemniscate-scale`) first display `X ≥ (R G / 4)^n / 2`
    proved unconditionally via Chebyshev projection and `lemniscate_connected`. -/
theorem prop_3_1_chebyshev_first_display
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P) :
    ((maxCritRadius P * critGeomMean P) / 4) ^ (d - 1) / 2 ≤ (d : ℝ) * dualSmaleD0 P := by
  have hConn := fun d' hd' P' hdeg' T' hT' => lemniscate_connected d' hd' P' hdeg' T' hT'
  set R : ℝ := maxCritRadius P
  set G : ℝ := critGeomMean P
  set M : ℝ := maxCritValue P
  obtain ⟨⟨cR, hcR_crit, hcR_eq⟩, _, hR_pos⟩ := maxCritRadius_attained_sec3 hd hP
  obtain ⟨hM_nn, hM_ge, hM_le_DR⟩ := maxCritValue_le_D_mul_R hd hP
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlead_eq : ‖P.leadingCoeff‖ = G ^ (d - 1) / (d : ℝ) :=
    norm_leadingCoeff_eq_critGeomMean hd hP
  have hP_ne0 : P ≠ 0 := by
    intro h0; have := hP.1; rw [h0, Polynomial.natDegree_zero] at this; omega
  have hG_pos : 0 < G := by
    have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne0)
    have hpow_pos : 0 < G ^ (d - 1) := by
      have : 0 < G ^ (d - 1) / (d : ℝ) := hlead_eq ▸ hlead_pos
      exact (div_pos_iff_of_pos_right hd_pos).mp this
    by_contra hle
    have hGnn : 0 ≤ G := by
      dsimp [G, critGeomMean]
      apply Real.rpow_nonneg
      apply Multiset.prod_nonneg
      intro r hr
      rcases Multiset.mem_map.mp hr with ⟨c, _, rfl⟩
      exact inv_nonneg.mpr (norm_nonneg c)
    have hG0 : G = 0 := le_antisymm (not_lt.mp hle) hGnn
    rw [hG0, zero_pow (by omega)] at hpow_pos
    exact lt_irrefl 0 hpow_pos
  -- Rotate by u = cR / R so that u * R = cR
  set u : ℂ := cR / (R : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, ← hcR_eq, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos),
      div_self (ne_of_gt hR_pos)]
  have hu_ne : u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  set Prot : ℂ[X] := P.comp (C u * X)
  have hProt_deg : Prot.natDegree = d := by
    dsimp [Prot]
    rw [Polynomial.natDegree_comp, hP.1, Polynomial.natDegree_C_mul_X _ hu_ne, mul_one]
  have hProt_lead : ‖Prot.leadingCoeff‖ = G ^ (d - 1) / (d : ℝ) := by
    dsimp [Prot]
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_C_mul_X _ hu_ne]; omega),
      hP.1, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X,
      mul_one, norm_mul, norm_pow, hu_norm, one_pow, mul_one, hlead_eq]
  have hProt_sp : Prot.Splits := IsAlgClosed.splits Prot
  have hProt_roots_card : Prot.roots.card = d := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hProt_sp, hProt_deg]
  -- Define monic real projection polynomial Q(x) = ∏_{ζ ∈ Prot.roots} (X - C ζ.re)
  set Q : ℝ[X] := (Prot.roots.map (fun ζ : ℂ => X - C ζ.re)).prod
  have hQ_monic : Q.Monic := by
    dsimp [Q]
    apply Polynomial.monic_multiset_prod_of_monic
    intro ζ _
    exact Polynomial.monic_X_sub_C ζ.re
  have hQ_deg : Q.natDegree = d := by
    dsimp [Q]
    have hrew : (Prot.roots.map (fun ζ : ℂ => X - C ζ.re)) =
        (Prot.roots.map Complex.re).map (fun r : ℝ => X - C r) := by
      rw [Multiset.map_map]; rfl
    rw [hrew, Polynomial.natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, hProt_roots_card]
  obtain ⟨x₀, hx₀_mem, hx₀_ge⟩ :=
    prop_3_1_chebyshev_minimal_deviation d (by omega) R hR_pos Q hQ_monic hQ_deg
  -- For every T > M, connectedness of {|P| < T} yields a point z with Re(z * star u) = x₀
  have hbound_T : ∀ T : ℝ, M < T → 2 * (R / 4) ^ d ≤ ((d : ℝ) / G ^ (d - 1)) * T := by
    intro T hT
    have hconn := hConn d hd P hP.1 T hT
    have h0_in : (0 : ℂ) ∈ {z : ℂ | ‖P.eval z‖ < T} := by
      show ‖P.eval 0‖ < T
      rw [hP.2.1, norm_zero]
      linarith
    have hcR_in : cR ∈ {z : ℂ | ‖P.eval z‖ < T} := by
      show ‖P.eval cR‖ < T
      exact lt_of_le_of_lt (hM_ge cR hcR_crit) hT
    have hproj_cont : ContinuousOn (fun z : ℂ => (z * star u).re) {z : ℂ | ‖P.eval z‖ < T} :=
      (Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousOn
    have himg_conn : IsPreconnected ((fun z : ℂ => (z * star u).re) '' {z : ℂ | ‖P.eval z‖ < T}) :=
      hconn.isPreconnected.image _ hproj_cont
    have h0_img : (0 : ℝ) ∈ (fun z : ℂ => (z * star u).re) '' {z : ℂ | ‖P.eval z‖ < T} :=
      ⟨0, h0_in, by simp⟩
    have hR_img : R ∈ (fun z : ℂ => (z * star u).re) '' {z : ℂ | ‖P.eval z‖ < T} := by
      refine ⟨cR, hcR_in, ?_⟩
      have hcR_eq_uR : cR = u * (R : ℂ) := by
        dsimp [u]
        have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
        field_simp [hRne]
      have hu_star : u * star u = 1 := by
        have h1 := Complex.mul_conj u
        rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one] at h1
        exact h1
      dsimp only
      rw [hcR_eq_uR]
      have : u * (R : ℂ) * star u = (R : ℂ) := by
        calc
          u * (R : ℂ) * star u = (u * star u) * (R : ℂ) := by ring
          _ = 1 * (R : ℂ) := by rw [hu_star]
          _ = (R : ℂ) := one_mul _
      rw [this, Complex.ofReal_re]
    obtain ⟨z, hz_in, hz_re⟩ := himg_conn.Icc_subset h0_img hR_img hx₀_mem
    set w : ℂ := z * star u
    have hw_re : w.re = x₀ := hz_re
    have huw : u * w = z := by
      dsimp [w]
      have hu_star : u * star u = 1 := by
        have h1 := Complex.mul_conj u
        rw [Complex.normSq_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one] at h1
        exact h1
      calc
        u * (z * star u) = (u * star u) * z := by ring
        _ = 1 * z := by rw [hu_star]
        _ = z := one_mul z
    have hProt_w : ‖Prot.eval w‖ < T := by
      dsimp [Prot]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, huw]
      exact hz_in
    -- Compare |Q.eval x₀| ≤ ∏ |w - ζ| = ‖Prot.eval w‖ / ‖Prot.leadingCoeff‖
    have hQ_le_prod : |Q.eval x₀| ≤ (Prot.roots.map (fun ζ : ℂ => ‖w - ζ‖)).prod := by
      dsimp [Q]
      rw [Polynomial.eval_multiset_prod]
      have hind : ∀ s : Multiset ℂ,
          |((s.map (fun ζ : ℂ => X - C ζ.re)).map (fun p => p.eval x₀)).prod| ≤
            (s.map (fun ζ : ℂ => ‖w - ζ‖)).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons ζ t ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, abs_mul]
          have hstep : |x₀ - ζ.re| ≤ ‖w - ζ‖ := by
            rw [← hw_re, ← Complex.sub_re]
            exact Complex.abs_re_le_norm (w - ζ)
          exact mul_le_mul hstep ih (abs_nonneg _) (norm_nonneg _)
      exact hind Prot.roots
    have hProt_fac : ‖Prot.eval w‖ = ‖Prot.leadingCoeff‖ * (Prot.roots.map (fun ζ : ℂ => ‖w - ζ‖)).prod := by
      have hf := congr_arg (fun p : ℂ[X] => p.eval w) hProt_sp.eq_prod_roots
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hf
      have hn := congr_arg norm hf
      rw [norm_mul, norm_multiset_prod_complex] at hn
      have hmap :
          ((Prot.roots.map (fun ζ : ℂ => X - C ζ)).map (fun p => p.eval w)).map norm =
            Prot.roots.map (fun ζ : ℂ => ‖w - ζ‖) := by
        rw [Multiset.map_map, Multiset.map_map]
        apply Multiset.map_congr rfl
        intro ζ _
        simp
      rw [hmap] at hn
      exact hn
    have hQ_lt : |Q.eval x₀| < ((d : ℝ) / G ^ (d - 1)) * T := by
      have hprod_eq : (Prot.roots.map (fun ζ : ℂ => ‖w - ζ‖)).prod =
          ((d : ℝ) / G ^ (d - 1)) * ‖Prot.eval w‖ := by
        rw [hProt_fac, hProt_lead]
        have hGn : G ^ (d - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hG_pos)
        field_simp [ne_of_gt hd_pos, hGn]
      have hmul_lt : ((d : ℝ) / G ^ (d - 1)) * ‖Prot.eval w‖ < ((d : ℝ) / G ^ (d - 1)) * T :=
        mul_lt_mul_of_pos_left hProt_w (by positivity)
      linarith
    exact le_of_lt (lt_of_le_of_lt hx₀_ge hQ_lt)
  -- Let T ↓ M
  have hbound_M : 2 * (R / 4) ^ d ≤ ((d : ℝ) / G ^ (d - 1)) * M := by
    by_contra hlt
    push Not at hlt
    set coeff : ℝ := (d : ℝ) / G ^ (d - 1)
    have hcoeff_pos : 0 < coeff := by dsimp [coeff]; positivity
    set ε : ℝ := (2 * (R / 4) ^ d - coeff * M) / (2 * coeff)
    have hε_pos : 0 < ε := by dsimp [ε]; exact div_pos (by linarith) (by positivity)
    have h1 := hbound_T (M + ε) (by linarith)
    have h2 : coeff * (M + ε) = (2 * (R / 4) ^ d + coeff * M) / 2 := by
      dsimp [ε]
      field_simp [ne_of_gt hcoeff_pos]
      ring
    linarith
  have hbound_DR : 2 * (R / 4) ^ d ≤ ((d : ℝ) / G ^ (d - 1)) * (dualSmaleD0 P * R) :=
    le_trans hbound_M (mul_le_mul_of_nonneg_left hM_le_DR (by positivity))
  -- Rearrange 2 * (R/4)^d ≤ (d / G^(d-1)) * D * R into ((R*G)/4)^(d-1) / 2 ≤ d * D
  have hpow_split : (R / 4) ^ d = (R / 4) ^ (d - 1) * (R / 4) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
  rw [hpow_split] at hbound_DR
  have hGpow_pos : 0 < G ^ (d - 1) := pow_pos hG_pos _
  have h1 := mul_le_mul_of_nonneg_left hbound_DR (le_of_lt hGpow_pos)
  have hLHS : G ^ (d - 1) * (2 * ((R / 4) ^ (d - 1) * (R / 4))) =
      (((R * G) / 4) ^ (d - 1) / 2) * R := by
    rw [div_pow, div_pow, mul_pow]
    ring
  have hRHS : G ^ (d - 1) * ((d : ℝ) / G ^ (d - 1) * (dualSmaleD0 P * R)) =
      ((d : ℝ) * dualSmaleD0 P) * R := by
    field_simp [ne_of_gt hGpow_pos]
  rw [hLHS, hRHS] at h1
  exact le_of_mul_le_mul_right h1 hR_pos

/-- Full Proposition 3.1 (`prop:lemniscate-scale`, both displays of `eq:RG-scale`)
    given `Section2ConformalHeightFact` (with lemniscate connectedness proved unconditionally). -/
theorem prop_3_1_lemniscate_scale_given_conformal
    (hConf : DualSmale.Background.Section2ConformalHeightFact)
    (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P) :
    ∃ (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ),
      IsFirstInverseBranch P f ρ ∧
      IsFirstSingularTarget P f ρ v c₁ ∧
      let X := (d : ℝ) * dualSmaleD0 P
      let K := 4 * (2 * X) ^ (1 / ((d - 1 : ℕ) : ℝ))
      ((maxCritRadius P * critGeomMean P) / 4) ^ (d - 1) / 2 ≤ X ∧
      1 / (4 * K ^ (25 * X ^ 2)) ≤ (d : ℝ) * ρ / maxCritRadius P ∧
      (d : ℝ) * ρ / maxCritRadius P ≤ X := by
  obtain ⟨f, ρ, v, c₁, hinv, hsing⟩ := hConf.1 d hd P hP
  have hCheb := prop_3_1_chebyshev_first_display d hd P hP
  have hv_eq : ‖v‖ = ρ := hsing.1
  have hv_pos : 0 < ‖v‖ := by rw [hv_eq]; exact hinv.1
  -- Derive M(1/2) > 6/25 from Section2ConformalHeightFact + Lemma 2.5 + height_sum
  have hMhalf : 6 / 25 < layerMassM P v c₁ (1 / 2) := by
    set h : ℝ := 1 / 2
    have hh0 : 0 < h := by norm_num
    have hh1 : h < 1 := by norm_num
    set r : ℝ := Real.sqrt h
    have hr0 : 0 < r := Real.sqrt_pos.mpr hh0
    have hr1 : r < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hh0) hh1
    have hr2 : r ^ 2 = h := Real.sq_sqrt (le_of_lt hh0)
    obtain ⟨m, pts, Xh, u, x, hpts, hXpos, hXlow, hxpos, hunonneg, hsp, hprod, hkern⟩ :=
      (hConf.2 d hd P hP f ρ v c₁ hinv hsing).2 h hh0 hh1
    obtain ⟨hσ0, hσ1, _, hrat⟩ := lemma_2_5_rat_pos r hr0 hr1
    obtain ⟨_, _, hJH⟩ := thm_1_3_comparisonJ_identities r hr0 hr1
    have hhs := height_sum_of_blaschke_product Finset.univ u (fun j => x (pts j)) Xh (ratPosSigma r)
      hXpos hσ0 hσ1 (fun j _ => hxpos j) (fun j _ => hunonneg j) (fun j _ => hsp j) hprod
    have hratio_pos : 0 < (1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r)) := by
      have hs1 : Real.sqrt (ratPosSigma r) < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hσ0) hσ1
      have hs0 : 0 ≤ Real.sqrt (ratPosSigma r) := Real.sqrt_nonneg _
      exact div_pos (by linarith) (by linarith)
    have hJ_le_sum :
        comparisonJReal (ratPosLowerT r) (ratPosW r) *
          ((1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r))) ≤
        ∑ j : Fin m, x (pts j) :=
      le_trans (mul_le_mul_of_nonneg_right hXlow (le_of_lt hratio_pos)) hhs
    have hs_pos : 0 < ratPosS r := by dsimp [ratPosS, ratPosA]; nlinarith
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hsum_kern :
        (2 / ratPosS r ^ 2) * ∑ j : Fin m, x (pts j) ≤
          (d : ℝ) * ∑ j : Fin m, (‖v‖ ^ 2 / ‖pts j‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have h1 := mul_le_mul_of_nonneg_left (hkern j) (le_of_lt hd_pos)
      have hsimp : (d : ℝ) * (2 * x (pts j) / ((d : ℝ) * ratPosS r ^ 2)) =
          (2 / ratPosS r ^ 2) * x (pts j) := by
        field_simp [ne_of_gt hd_pos, ne_of_gt hs_pos]
      linarith
    have hsub_sum :
        ∑ j : Fin m, (‖v‖ ^ 2 / ‖pts j‖ ^ 2) ≤
          (((criticalCopies P).filter (fun c => c ∈ layerDomain P v c₁ h)).map
            (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)).sum := by
      have hl : ((((List.ofFn pts : List ℂ) : Multiset ℂ).map
          (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)).sum) = ∑ j : Fin m, (‖v‖ ^ 2 / ‖pts j‖ ^ 2) := by
        rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn]
        exact List.sum_ofFn (f := fun j : Fin m => ‖v‖ ^ 2 / ‖pts j‖ ^ 2)
      rw [← hl]
      rcases Multiset.le_iff_exists_add.mp hpts with ⟨Krest, hKrest⟩
      rw [hKrest, Multiset.map_add, Multiset.sum_add]
      have hKnn : 0 ≤ (Krest.map (fun c : ℂ => ‖v‖ ^ 2 / ‖c‖ ^ 2)).sum := by
        apply Multiset.sum_nonneg
        intro y hy
        rcases Multiset.mem_map.mp hy with ⟨c, _, rfl⟩
        positivity
      linarith
    have hM_ge : (2 / ratPosS r ^ 2) * ∑ j : Fin m, x (pts j) ≤ layerMassM P v c₁ h := by
      unfold layerMassM
      rw [hP.1]
      exact le_trans hsum_kern (mul_le_mul_of_nonneg_left hsub_sum (le_of_lt hd_pos))
    have h1mh : (0 : ℝ) < 1 - h := by norm_num
    have h2J_eq : 2 / ratPosS r ^ 2 * comparisonJReal (ratPosLowerT r) (ratPosW r) =
        ratPosH r * (1 - h) := by
      have hJH' : 2 * comparisonJReal (ratPosLowerT r) (ratPosW r) /
          (ratPosS r ^ 2 * (1 - h)) = ratPosH r := by simpa [hr2] using hJH
      rw [← hJH']
      field_simp [ne_of_gt hs_pos, ne_of_gt h1mh]
    have hstep1 : 12 / 25 * (1 - h) <
        ratPosH r * (1 - h) * ((1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r))) := by
      have := mul_lt_mul_of_pos_right hrat h1mh
      linarith
    have hstep2 :
        ratPosH r * (1 - h) * ((1 - Real.sqrt (ratPosSigma r)) / (1 + Real.sqrt (ratPosSigma r))) ≤
          (2 / ratPosS r ^ 2) * ∑ j : Fin m, x (pts j) := by
      rw [← h2J_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hJ_le_sum (by positivity)
    have hfinal := lt_of_lt_of_le hstep1 (le_trans hstep2 hM_ge)
    dsimp [h] at hfinal
    linarith
  -- Derive hFirst : ‖v‖ ≤ dualSmaleD0 P * maxCritRadius P from IsFirstSingularTarget
  have hFirst : ‖v‖ ≤ dualSmaleD0 P * maxCritRadius P := by
    have hc₁_crit : c₁ ∈ criticalPoints P := hsing.2.1
    obtain ⟨_, hR_ge, _⟩ := maxCritRadius_attained_sec3 hd hP
    have ha0 : P.derivative.eval 0 ≠ 0 := by rw [hP.2.2]; exact one_ne_zero
    obtain ⟨_, _, hne0, _, hD_ge⟩ := dualSmaleD_attained d hd P hP.1 0 ha0
    have hc₁_pos : 0 < ‖c₁‖ := norm_pos_iff.mpr (hne0 c₁ hc₁_crit)
    have hsec : secantRatio P 0 c₁ = ‖P.eval c₁‖ / ‖c₁‖ := by
      unfold secantRatio
      rw [hP.2.1, hP.2.2, sub_zero, sub_zero, mul_one, norm_div]
    have h1 : ‖v‖ / ‖c₁‖ ≤ dualSmaleD0 P := by
      rw [← hsing.2.2.1, ← hsec]
      exact hD_ge c₁ hc₁_crit
    have h2 : ‖v‖ ≤ dualSmaleD0 P * ‖c₁‖ := (div_le_iff₀ hc₁_pos).mp h1
    have hD_nn : 0 ≤ dualSmaleD0 P := le_trans (div_nonneg (norm_nonneg _) (le_of_lt hc₁_pos)) h1
    exact le_trans h2 (mul_le_mul_of_nonneg_left (hR_ge c₁ hc₁_crit) hD_nn)
  obtain ⟨hlow, hup⟩ := prop_3_1_scale_ratio_of_chebyshev_and_Mhalf d hd P hP v c₁ hv_pos
    hMhalf hCheb hFirst
  refine ⟨f, ρ, v, c₁, hinv, hsing, ?_⟩
  dsimp only
  rw [← hv_eq]
  exact ⟨hCheb, hlow, hup⟩

/-! ### Part 3: Proposition 3.2 `arcosh` Bounds and Square-Root Counting -/

private lemma one_add_sq_div_two_le_cosh_sec3 (t : ℝ) (ht : 0 ≤ t) :
    1 + t ^ 2 / 2 ≤ Real.cosh t := by
  set u : ℝ := t / 2
  have hu : 0 ≤ u := by positivity
  set A : ℝ := 1 + u + u ^ 2 / 2
  have hA_ge1 : 1 ≤ A := by dsimp [A]; nlinarith only [hu]
  have hA_pos : 0 < A := by linarith only [hA_ge1]
  set E : ℝ := Real.exp u
  have hE_pos : 0 < E := Real.exp_pos u
  have hA_le_E : A ≤ E := by
    have hsum := Real.sum_le_exp_of_nonneg hu 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    dsimp only [A, E]
    linarith only [hsum]
  have hA_diff : t ≤ A - A⁻¹ := by
    have hid : (A - A⁻¹) - t = u ^ 4 / (4 * A) := by
      dsimp only [A, u]; field_simp [ne_of_gt hA_pos]; ring
    have hnn : 0 ≤ u ^ 4 / (4 * A) := by positivity
    linarith only [hid, hnn]
  have hE_diff : A - A⁻¹ ≤ E - E⁻¹ := by
    have hinv : E⁻¹ ≤ A⁻¹ := inv_anti₀ hA_pos hA_le_E
    linarith only [hA_le_E, hinv]
  have hsq : t ^ 2 ≤ (E - E⁻¹) ^ 2 := pow_le_pow_left₀ ht (le_trans hA_diff hE_diff) 2
  have hE_sq : (E - E⁻¹) ^ 2 = Real.exp t - 2 + Real.exp (-t) := by
    have h1 : E ^ 2 = Real.exp t := by
      dsimp only [E, u]; rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : (E⁻¹) ^ 2 = Real.exp (-t) := by rw [inv_pow, h1, Real.exp_neg]
    have h3 : E * E⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hE_pos)
    calc
      (E - E⁻¹) ^ 2 = E ^ 2 - 2 * (E * E⁻¹) + (E⁻¹) ^ 2 := by ring
      _ = Real.exp t - 2 + Real.exp (-t) := by rw [h1, h2, h3]; ring
  rw [hE_sq] at hsq
  rw [Real.cosh_eq]
  linarith only [hsq]

private lemma arcosh_le_of_le_cosh {u y : ℝ} (hu : 1 ≤ u) (hy : 0 ≤ y)
    (hle : u ≤ Real.cosh y) : Real.arcosh u ≤ y := by
  by_contra hgt
  push Not at hgt
  have _ha0 : 0 ≤ Real.arcosh u := Real.arcosh_nonneg hu
  have hea : 1 ≤ Real.exp y := Real.one_le_exp hy
  have heb : Real.exp y < Real.exp (Real.arcosh u) := Real.exp_lt_exp.mpr hgt
  have hea_pos : 0 < Real.exp y := Real.exp_pos y
  have heb_pos : 0 < Real.exp (Real.arcosh u) := Real.exp_pos _
  have hdiff :
      Real.cosh (Real.arcosh u) - Real.cosh y =
        (Real.exp (Real.arcosh u) - Real.exp y) *
          (Real.exp y * Real.exp (Real.arcosh u) - 1) /
          (2 * Real.exp y * Real.exp (Real.arcosh u)) := by
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
    field_simp [ne_of_gt hea_pos, ne_of_gt heb_pos]
    ring
  have hpos : 0 < Real.cosh (Real.arcosh u) - Real.cosh y := by
    rw [hdiff]
    exact div_pos (mul_pos (by linarith) (by nlinarith)) (by positivity)
  rw [Real.cosh_arcosh hu] at hpos
  linarith

/-- Elementary `arcosh` and hyperbolic growth inequalities used in Proposition 3.2. -/
theorem prop_3_2_arcosh_and_chebyshev_bounds :
    (∀ s : ℝ, 0 ≤ s → Real.arcosh (1 + 4 * s) ≤ Real.sqrt (8 * s)) ∧
    (∀ d : ℕ, 1 ≤ d → Real.arcosh (1 + 2 / (d : ℝ) ^ 2) ≤ 2 / (d : ℝ)) ∧
    (∀ (d : ℕ) (x : ℝ), 1 ≤ x →
      Real.cosh ((d : ℝ) * Real.arcosh x) ≤ Real.exp ((d : ℝ) * Real.arcosh x)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    apply arcosh_le_of_le_cosh (by linarith) (Real.sqrt_nonneg _)
    have h1 := one_add_sq_div_two_le_cosh_sec3 (Real.sqrt (8 * s)) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)] at h1
    linarith
  · intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hge1 : (1 : ℝ) ≤ 1 + 2 / (d : ℝ) ^ 2 := by
      have : (0 : ℝ) ≤ 2 / (d : ℝ) ^ 2 := by positivity
      linarith
    apply arcosh_le_of_le_cosh hge1 (by positivity)
    have h1 := one_add_sq_div_two_le_cosh_sec3 (2 / (d : ℝ)) (by positivity)
    have hsq : (2 / (d : ℝ)) ^ 2 / 2 = 2 / (d : ℝ) ^ 2 := by ring
    rw [hsq] at h1
    exact h1
  · intro d x hx
    set t : ℝ := (d : ℝ) * Real.arcosh x
    have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg d) (Real.arcosh_nonneg hx)
    rw [Real.cosh_eq]
    have hle : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- Proposition 3.2(a) square-root critical-copy counting bound `#\{j : |c_j| ≤ r\} ≤ C √(d r)`
    deduced from `eq:radial-tail`, Koebe's lower bound `|c_j| ≥ 1/4`, and `R ≍ d`. -/
theorem prop_3_2_sqrt_counting_of_radial_tail (X c₁ c₂ : ℝ)
    (hX : 0 < X) (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d : ℕ), 2 ≤ d → ∀ (P : ℂ[X]), IsNormalized d P →
        c₁ * (d : ℝ) ≤ maxCritRadius P → maxCritRadius P ≤ c₂ * (d : ℝ) →
        (∀ c ∈ criticalCopies P, (1 / 4 : ℝ) ≤ ‖c‖) →
        (∀ s : ℝ, 0 < s →
          ((criticalCopies P).map (fun c => logPos (s / (‖c‖ / maxCritRadius P)))).sum ≤
            Real.log (X / ((d : ℝ) * s)) + (d : ℝ) * Real.sqrt (8 * s)) →
        ∀ r : ℝ, 0 < r →
          (((criticalCopies P).filter (fun c => ‖c‖ ≤ r)).card : ℝ) ≤ C * Real.sqrt ((d : ℝ) * r) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set C₀ : ℝ := (max 0 (Real.log (X * c₂ / 2)) + 4 / Real.sqrt c₁) / Real.log 2
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]
    apply div_pos _ hlog2_pos
    have h1 : 0 ≤ max 0 (Real.log (X * c₂ / 2)) := le_max_left _ _
    have h2 : 0 < 4 / Real.sqrt c₁ := div_pos (by norm_num) (Real.sqrt_pos.mpr hc₁)
    linarith
  refine ⟨2 * C₀, by linarith, ?_⟩
  intro d hd P _hP hR_low hR_high hkoebe htail r hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
  set R : ℝ := maxCritRadius P
  have hR_pos : 0 < R := lt_of_lt_of_le (mul_pos hc₁ hd_pos) hR_low
  -- First prove the bound with C₀ for any r' ≥ 1
  have hge1 : ∀ r' : ℝ, 1 ≤ r' →
      (((criticalCopies P).filter (fun c => ‖c‖ ≤ r')).card : ℝ) ≤ C₀ * Real.sqrt ((d : ℝ) * r') := by
    intro r' hr'
    have hr'_pos : 0 < r' := by linarith
    set s : ℝ := 2 * r' / R
    have hs_pos : 0 < s := by positivity
    have htail_s := htail s hs_pos
    -- Lower bound LHS by card * log 2
    set Sfilt : Multiset ℂ := (criticalCopies P).filter (fun c => ‖c‖ ≤ r')
    have hlhs_ge : (Sfilt.card : ℝ) * Real.log 2 ≤
        ((criticalCopies P).map (fun c => logPos (s / (‖c‖ / R)))).sum := by
      have hsplit := (Multiset.filter_add_not (fun c : ℂ => ‖c‖ ≤ r') (criticalCopies P)).symm
      conv_rhs => rw [hsplit, Multiset.map_add, Multiset.sum_add]
      have hrest_nn : 0 ≤ (((criticalCopies P).filter (fun c => ¬ ‖c‖ ≤ r')).map
          (fun c => logPos (s / (‖c‖ / R)))).sum := by
        apply Multiset.sum_nonneg
        intro y hy
        rcases Multiset.mem_map.mp hy with ⟨c, _, rfl⟩
        exact le_max_left 0 _
      have hfilt_ge : (Sfilt.card : ℝ) * Real.log 2 ≤
          (Sfilt.map (fun c => logPos (s / (‖c‖ / R)))).sum := by
        have hterm : ∀ c ∈ Sfilt, Real.log 2 ≤ logPos (s / (‖c‖ / R)) := by
          intro c hc
          have hc_root := (Multiset.mem_filter.mp hc).1
          have hc_le : ‖c‖ ≤ r' := (Multiset.mem_filter.mp hc).2
          have hc_pos : 0 < ‖c‖ := lt_of_lt_of_le (by norm_num) (hkoebe c hc_root)
          have harg : 2 ≤ s / (‖c‖ / R) := by
            dsimp [s]
            have hrew : (2 * r' / R) / (‖c‖ / R) = 2 * r' / ‖c‖ := by
              field_simp [ne_of_gt hR_pos, ne_of_gt hc_pos]
            rw [hrew, le_div_iff₀ hc_pos]
            linarith
          exact le_trans (Real.log_le_log (by norm_num) harg) (le_max_right 0 _)
        have h1 := Multiset.sum_map_le_sum_map (fun _ => Real.log 2)
          (fun c => logPos (s / (‖c‖ / R))) hterm
        simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using h1
      linarith
    -- Upper bound the two RHS terms
    have hlog_le : Real.log (X / ((d : ℝ) * s)) ≤
        max 0 (Real.log (X * c₂ / 2)) * Real.sqrt ((d : ℝ) * r') := by
      have hds_ge : 2 / c₂ ≤ (d : ℝ) * s := by
        dsimp [s]
        have hrew : (d : ℝ) * (2 * r' / R) = (2 * r' * (d : ℝ)) / R := by ring
        rw [hrew, div_le_div_iff₀ hc₂_pos hR_pos]
        nlinarith [hR_high, hr', hd_pos]
      have hquot_le : X / ((d : ℝ) * s) ≤ X * c₂ / 2 := by
        have h1 : X / ((d : ℝ) * s) ≤ X / (2 / c₂) :=
          div_le_div_of_nonneg_left (le_of_lt hX) (by positivity) hds_ge
        have h2 : X / (2 / c₂) = X * c₂ / 2 := by field_simp [ne_of_gt hc₂_pos]
        linarith
      have hlog1 : Real.log (X / ((d : ℝ) * s)) ≤ max 0 (Real.log (X * c₂ / 2)) :=
        le_trans (Real.log_le_log (by positivity) hquot_le) (le_max_right 0 _)
      have hsqrt_ge1 : 1 ≤ Real.sqrt ((d : ℝ) * r') := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hmax_nn : 0 ≤ max 0 (Real.log (X * c₂ / 2)) := le_max_left _ _
      nlinarith
    have hsqrt_le : (d : ℝ) * Real.sqrt (8 * s) ≤ (4 / Real.sqrt c₁) * Real.sqrt ((d : ℝ) * r') := by
      have h8s : 8 * s ≤ 16 * r' / (c₁ * (d : ℝ)) := by
        dsimp [s]
        have hrew : 8 * (2 * r' / R) = 16 * r' / R := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hc₁ hd_pos) hR_low
      have hsq1 : Real.sqrt (8 * s) ≤ Real.sqrt (16 * r' / (c₁ * (d : ℝ))) :=
        Real.sqrt_le_sqrt h8s
      have hsq_eq : (d : ℝ) * Real.sqrt (16 * r' / (c₁ * (d : ℝ))) =
          (4 / Real.sqrt c₁) * Real.sqrt ((d : ℝ) * r') := by
        have h16 : (16 * r' / (c₁ * (d : ℝ))) = (4 ^ 2 / c₁) * (r' / (d : ℝ)) := by ring
        rw [h16, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_div (le_of_lt hr'_pos),
          Real.sqrt_mul (le_of_lt hd_pos)]
        have hsd_ne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_pos)
        have hsd_sq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
          Real.mul_self_sqrt (le_of_lt hd_pos)
        have hsc_ne : Real.sqrt c₁ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc₁)
        field_simp [hsd_ne, hsc_ne]
        nlinarith [hsd_sq]
      calc
        (d : ℝ) * Real.sqrt (8 * s) ≤ (d : ℝ) * Real.sqrt (16 * r' / (c₁ * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hsq1 (le_of_lt hd_pos)
        _ = (4 / Real.sqrt c₁) * Real.sqrt ((d : ℝ) * r') := hsq_eq
    have htotal : (Sfilt.card : ℝ) * Real.log 2 ≤
        (max 0 (Real.log (X * c₂ / 2)) + 4 / Real.sqrt c₁) * Real.sqrt ((d : ℝ) * r') := by
      linarith
    have hdiv := (le_div_iff₀ hlog2_pos).mpr htotal
    dsimp [C₀]
    linarith [show ((max 0 (Real.log (X * c₂ / 2)) + 4 / Real.sqrt c₁) * Real.sqrt ((d : ℝ) * r')) / Real.log 2 =
        ((max 0 (Real.log (X * c₂ / 2)) + 4 / Real.sqrt c₁) / Real.log 2) * Real.sqrt ((d : ℝ) * r') by ring]
  -- Split r into r ≥ 1, 1/4 ≤ r < 1, and 0 < r < 1/4
  by_cases hr1 : 1 ≤ r
  · have h1 := hge1 r hr1
    have hsq_nn : 0 ≤ Real.sqrt ((d : ℝ) * r) := Real.sqrt_nonneg _
    nlinarith
  · push Not at hr1
    by_cases hr14 : 1 / 4 ≤ r
    · have hsub : (criticalCopies P).filter (fun c => ‖c‖ ≤ r) ≤
          (criticalCopies P).filter (fun c => ‖c‖ ≤ 1) := by
        rw [Multiset.le_iff_count]
        intro c
        rw [Multiset.count_filter, Multiset.count_filter]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; exact h2 (le_trans h1 (le_of_lt hr1))
        · exact Nat.zero_le _
        · exact le_rfl
      have hcard_le : (((criticalCopies P).filter (fun c => ‖c‖ ≤ r)).card : ℝ) ≤
          (((criticalCopies P).filter (fun c => ‖c‖ ≤ 1)).card : ℝ) :=
        Nat.cast_le.mpr (Multiset.card_le_card hsub)
      have h1 := hge1 1 le_rfl
      have hsqrt_cmp : Real.sqrt ((d : ℝ) * 1) ≤ 2 * Real.sqrt ((d : ℝ) * r) := by
        rw [mul_one, Real.sqrt_mul (le_of_lt hd_pos)]
        have hr_sq : 1 / 2 ≤ Real.sqrt r := by
          rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
            rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt hr14
        have hsd_nn : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
        nlinarith
      nlinarith
    · push Not at hr14
      have hempty : (criticalCopies P).filter (fun c => ‖c‖ ≤ r) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro c hc
        rcases Multiset.mem_filter.mp hc with ⟨hc_root, hc_le⟩
        linarith [hkoebe c hc_root]
      rw [hempty, Multiset.card_zero, Nat.cast_zero]
      positivity

end DualSmale.Proofs
end
end
