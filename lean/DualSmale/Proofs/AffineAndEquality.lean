/-
DualSmale — affine invariance, scale invariance, and extremal equality characterization.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical

/-! ### Helper lemmas on derivatives and critical points -/

lemma natDegree_derivative_eq_sub_one {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d) :
    P.derivative.natDegree = d - 1 := by
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  have hd_pos : 0 < d := by omega
  have hlead : P.coeff d ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hcoeff_top : P.derivative.coeff (d - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hsub : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
    rw [hsub]
    have hdC : (((d - 1 : ℕ) : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by omega : d - 1 + 1 ≠ 0)
    exact mul_ne_zero hlead hdC
  have hcoeff_gt : ∀ k, d - 1 < k → P.derivative.coeff k = 0 := by
    intro k hk
    rw [Polynomial.coeff_derivative]
    have hgt : P.natDegree < k + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  exact le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt)
    (Polynomial.le_natDegree_of_ne_zero hcoeff_top)

lemma derivative_ne_zero_of_natDegree {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d) :
    P.derivative ≠ 0 := by
  intro h0
  have hnd := natDegree_derivative_eq_sub_one hd hdeg
  rw [h0, natDegree_zero] at hnd
  omega

lemma card_criticalCopies {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d) :
    (criticalCopies P).card = d - 1 := by
  unfold criticalCopies
  have hsp : P.derivative.Splits := IsAlgClosed.splits P.derivative
  rw [Polynomial.Splits.natDegree_eq_card_roots hsp |> Eq.symm]
  exact natDegree_derivative_eq_sub_one hd hdeg

lemma criticalPoints_eq_coe_finset {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d) :
    criticalPoints P = (criticalPointFinset P : Set ℂ) := by
  have hne := derivative_ne_zero_of_natDegree hd hdeg
  ext c
  simp only [criticalPoints, criticalPointFinset, Finset.mem_coe, Multiset.mem_toFinset,
    Polynomial.mem_roots hne, Polynomial.IsRoot.def, Set.mem_ofPred_eq]

lemma criticalPointFinset_nonempty {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d) :
    (criticalPointFinset P).Nonempty := by
  have hcard := card_criticalCopies hd hdeg
  have hpos : 0 < (criticalCopies P).card := by omega
  obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  exact ⟨c, Multiset.mem_toFinset.mpr hc⟩

lemma secantRatio_nonneg (P : ℂ[X]) (a c : ℂ) : 0 ≤ secantRatio P a c :=
  norm_nonneg _

/-! ### Affine Invariance, Rescaling, and Extremal Equality Theorems -/

/-- Well-definedness and maximum attainment of `D(P, a)` for `deg P ≥ 2` and `P'(a) ≠ 0`. -/
theorem dualSmaleD_attained (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    (criticalPoints P).Finite ∧
    (criticalPoints P).Nonempty ∧
    (∀ c ∈ criticalPoints P, c ≠ a) ∧
    (∃ c ∈ criticalPoints P, dualSmaleD P a = secantRatio P a c) ∧
    (∀ c ∈ criticalPoints P, secantRatio P a c ≤ dualSmaleD P a) := by
  have hset := criticalPoints_eq_coe_finset hd hdeg
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hdeg
  have hfin : (criticalPoints P).Finite := by
    rw [hset]
    exact (criticalPointFinset P).finite_toSet
  have hneS : (criticalPoints P).Nonempty := by
    rw [hset]
    exact hne.to_set
  have hne_a : ∀ c ∈ criticalPoints P, c ≠ a := by
    intro c hc hca
    subst hca
    exact ha hc
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (secantRatio P a) hne
  have hc₀S : c₀ ∈ criticalPoints P := by
    rw [hset]
    exact hc₀_mem
  have hgreatest : IsGreatest (secantRatios P a) (secantRatio P a c₀) := by
    refine ⟨⟨c₀, hc₀S, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    rw [hset] at hc
    exact hc₀_max c hc
  have hsup : dualSmaleD P a = secantRatio P a c₀ := hgreatest.csSup_eq
  refine ⟨hfin, hneS, hne_a, ⟨c₀, hc₀S, hsup⟩, ?_⟩
  intro c hc
  rw [hsup]
  rw [hset] at hc
  exact hc₀_max c hc

lemma derivative_normalizePoly (P : ℂ[X]) (a : ℂ) :
    (normalizePoly P a).derivative =
      C (P.derivative.eval a)⁻¹ * P.derivative.comp (X + C a) := by
  unfold normalizePoly
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
    Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_C, add_zero, one_mul]

/-- Affine invariance: `Q(z) = (P(a + z) - P(a)) / P'(a)` is normalized and `D(P, a) = D(Q, 0)`. -/
theorem affine_invariance (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    IsNormalized d (normalizePoly P a) ∧
    dualSmaleD P a = dualSmaleD0 (normalizePoly P a) := by
  set Q := normalizePoly P a
  have hinv_ne : (P.derivative.eval a)⁻¹ ≠ 0 := inv_ne_zero ha
  have hcomp_deg : (P.comp (X + C a)).natDegree = d := by
    rw [Polynomial.natDegree_comp, hdeg, Polynomial.natDegree_X_add_C, mul_one]
  have hsub_deg : (P.comp (X + C a) - C (P.eval a)).natDegree = d := by
    have hlt : (C (P.eval a)).natDegree < (P.comp (X + C a)).natDegree := by
      rw [Polynomial.natDegree_C, hcomp_deg]
      omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hcomp_deg]
  have hQdeg : Q.natDegree = d := by
    dsimp [Q, normalizePoly]
    rw [Polynomial.natDegree_C_mul hinv_ne, hsub_deg]
  have hQ0 : Q.eval 0 = 0 := by
    simp [Q, normalizePoly]
  have hQderiv : Q.derivative = C (P.derivative.eval a)⁻¹ * P.derivative.comp (X + C a) :=
    derivative_normalizePoly P a
  have hQ'0 : Q.derivative.eval 0 = 1 := by
    rw [hQderiv]
    simp [inv_mul_cancel₀ ha]
  have hratios : secantRatios P a = secantRatios Q 0 := by
    ext r
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c - a, ?_, ?_⟩
      · show Q.derivative.eval (c - a) = 0
        rw [hQderiv]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, sub_add_cancel]
        rw [show P.derivative.eval c = 0 from hc, mul_zero]
      · unfold secantRatio
        rw [hQ0, hQ'0, sub_zero, sub_zero, mul_one]
        have hQeval : Q.eval (c - a) = (P.derivative.eval a)⁻¹ * (P.eval c - P.eval a) := by
          simp [Q, normalizePoly]
        rw [hQeval]
        congr 1
        field_simp [ha]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w + a, ?_, ?_⟩
      · show P.derivative.eval (w + a) = 0
        have hw' : Q.derivative.eval w = 0 := hw
        rw [hQderiv] at hw'
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X] at hw'
        exact (mul_eq_zero.mp hw').resolve_left hinv_ne
      · unfold secantRatio
        rw [hQ0, hQ'0, sub_zero, sub_zero, mul_one]
        have hQeval : Q.eval w = (P.derivative.eval a)⁻¹ * (P.eval (w + a) - P.eval a) := by
          simp [Q, normalizePoly]
        rw [hQeval, add_sub_cancel_right]
        congr 1
        field_simp [ha]
  refine ⟨⟨hQdeg, hQ0, hQ'0⟩, ?_⟩
  unfold dualSmaleD0 dualSmaleD
  rw [hratios]

lemma derivative_rescalePoly (P : ℂ[X]) (ρ : ℝ) (hρ : ρ ≠ 0) :
    (rescalePoly P ρ).derivative = P.derivative.comp (C (ρ : ℂ) * X) := by
  unfold rescalePoly
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp,
    Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one]
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hρC, map_one, one_mul]

/-- Radial scale invariance (first inverse units): `ρ⁻¹ P(ρ z)` preserves normalization and `D(P)`. -/
theorem scale_invariance (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsNormalized d P)
    (ρ : ℝ) (hρ : 0 < ρ) :
    IsNormalized d (rescalePoly P ρ) ∧
    dualSmaleD0 (rescalePoly P ρ) = dualSmaleD0 P := by
  have _ := hd
  set Q := rescalePoly P ρ
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0
  have hinv_ne : ((ρ : ℂ)⁻¹) ≠ 0 := inv_ne_zero hρC
  have hQdeg : Q.natDegree = d := by
    dsimp [Q, rescalePoly]
    rw [Polynomial.natDegree_C_mul hinv_ne, Polynomial.natDegree_comp, hP.1,
      Polynomial.natDegree_C_mul_X _ hρC, mul_one]
  have hQ0 : Q.eval 0 = 0 := by
    simp [Q, rescalePoly, hP.2.1]
  have hQderiv : Q.derivative = P.derivative.comp (C (ρ : ℂ) * X) :=
    derivative_rescalePoly P ρ hρ0
  have hQ'0 : Q.derivative.eval 0 = 1 := by
    rw [hQderiv]
    simp [hP.2.2]
  have hratios : secantRatios Q 0 = secantRatios P 0 := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨(ρ : ℂ) * w, ?_, ?_⟩
      · show P.derivative.eval ((ρ : ℂ) * w) = 0
        have hw' : Q.derivative.eval w = 0 := hw
        rw [hQderiv] at hw'
        simpa using hw'
      · unfold secantRatio
        rw [hQ0, hQ'0, hP.2.1, hP.2.2]
        simp only [sub_zero, mul_one]
        have hQeval : Q.eval w = (ρ : ℂ)⁻¹ * P.eval ((ρ : ℂ) * w) := by
          simp [Q, rescalePoly]
        rw [hQeval]
        congr 1
        field_simp [hρC]
    · rintro ⟨c, hc, rfl⟩
      refine ⟨(ρ : ℂ)⁻¹ * c, ?_, ?_⟩
      · show Q.derivative.eval ((ρ : ℂ)⁻¹ * c) = 0
        rw [hQderiv]
        simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        rw [← mul_assoc, mul_inv_cancel₀ hρC, one_mul]
        exact hc
      · unfold secantRatio
        rw [hQ0, hQ'0, hP.2.1, hP.2.2]
        simp only [sub_zero, mul_one]
        have hQeval : Q.eval ((ρ : ℂ)⁻¹ * c) = (ρ : ℂ)⁻¹ * P.eval c := by
          simp only [Q, rescalePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
            Polynomial.eval_X]
          rw [← mul_assoc, mul_inv_cancel₀ hρC, one_mul]
        rw [hQeval]
        congr 1
        field_simp [hρC]
  refine ⟨⟨hQdeg, hQ0, hQ'0⟩, ?_⟩
  unfold dualSmaleD0 dualSmaleD
  rw [hratios]

lemma eq_C_of_derivative_eq_zero_complex {R : ℂ[X]} (hR : R.derivative = 0) :
    R = C (R.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ k =>
    rw [Polynomial.coeff_C_succ]
    have h := congr_arg (fun p : ℂ[X] => p.coeff k) hR
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h
    have hk : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact (mul_eq_zero.mp h).resolve_right hk

lemma derivative_extremalForm (d : ℕ) (A B c : ℂ) :
    (C A * (X - C c) ^ d + C B).derivative =
      C (A * (d : ℂ)) * (X - C c) ^ (d - 1) := by
  rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
    Polynomial.derivative_C_mul, Polynomial.derivative_pow,
    Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, mul_one, ← mul_assoc, ← map_mul]

/-- Coincident critical points characterize `P(z) = A (z - c)^d + B` (`A ≠ 0`). -/
theorem extremal_form_iff_coincident_critical (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X])
    (hdeg : P.natDegree = d) :
    IsExtremalForm d P ↔ ∃ c : ℂ, ∀ z ∈ criticalPoints P, z = c := by
  constructor
  · rintro ⟨A, B, c, hA, rfl⟩
    refine ⟨c, ?_⟩
    intro z hz
    have hz' : (C A * (X - C c) ^ d + C B).derivative.eval z = 0 := hz
    rw [derivative_extremalForm] at hz'
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X] at hz'
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hAd : A * (d : ℂ) ≠ 0 := mul_ne_zero hA hdC
    have hpow : (z - c) ^ (d - 1) = 0 := (mul_eq_zero.mp hz').resolve_left hAd
    have hsub : z - c = 0 := eq_zero_of_pow_eq_zero hpow
    exact sub_eq_zero.mp hsub
  · rintro ⟨c, hc⟩
    have hne := derivative_ne_zero_of_natDegree hd hdeg
    have hsp : P.derivative.Splits := IsAlgClosed.splits P.derivative
    have hroots_eq : ∀ r ∈ P.derivative.roots, r = c := by
      intro r hr
      exact hc r ((Polynomial.mem_roots hne).mp hr)
    have hrep : P.derivative.roots = Multiset.replicate (d - 1) c := by
      have hcard : P.derivative.roots.card = d - 1 := card_criticalCopies hd hdeg
      rw [← hcard]
      exact Multiset.eq_replicate_card.mpr hroots_eq
    have hP'_eq : P.derivative = C P.derivative.leadingCoeff * (X - C c) ^ (d - 1) := by
      have hfac := hsp.eq_prod_roots
      rw [hrep, Multiset.map_replicate, Multiset.prod_replicate] at hfac
      exact hfac
    have hlead_ne : P.derivative.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hne
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    set A : ℂ := P.derivative.leadingCoeff / (d : ℂ)
    have hA : A ≠ 0 := div_ne_zero hlead_ne hdC
    set R : ℂ[X] := P - C A * (X - C c) ^ d
    have hRderiv : R.derivative = 0 := by
      dsimp [R]
      rw [Polynomial.derivative_sub, hP'_eq]
      have hsub : (C A * (X - C c) ^ d).derivative =
          C (A * (d : ℂ)) * (X - C c) ^ (d - 1) := by
        simpa using derivative_extremalForm d A 0 c
      rw [hsub]
      have hAd : A * (d : ℂ) = P.derivative.leadingCoeff := div_mul_cancel₀ _ hdC
      rw [hAd, sub_self]
    have hRC := eq_C_of_derivative_eq_zero_complex hRderiv
    refine ⟨A, R.coeff 0, c, hA, ?_⟩
    have hPeq : P = C A * (X - C c) ^ d + R := by
      dsimp [R]
      ring
    rw [hPeq, ← hRC]

/-- Exact equality value: `P(z) = A (z - c)^d + B` (`A ≠ 0`) has `D(P, a) = 1 / d`. -/
theorem extremal_form_dualSmaleD (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hP : IsExtremalForm d P)
    (a : ℂ) (ha : P.derivative.eval a ≠ 0) :
    dualSmaleD P a = 1 / (d : ℝ) := by
  rcases hP with ⟨A, B, c, hA, rfl⟩
  have hderiv := derivative_extremalForm d A B c
  have hd0 : d ≠ 0 := by omega
  have hd1 : d - 1 ≠ 0 := by omega
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hAd : A * (d : ℂ) ≠ 0 := mul_ne_zero hA hdC
  have hcrit : criticalPoints (C A * (X - C c) ^ d + C B) = {c} := by
    ext z
    simp only [criticalPoints, Set.mem_ofPred_eq, Set.mem_singleton_iff, hderiv,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X]
    constructor
    · intro h
      have hpow : (z - c) ^ (d - 1) = 0 := (mul_eq_zero.mp h).resolve_left hAd
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
    · rintro rfl
      rw [sub_self, zero_pow hd1, mul_zero]
  have hca : c ≠ a := by
    intro h
    subst h
    apply ha
    rw [hderiv]
    simp [zero_pow hd1]
  have hac : a - c ≠ 0 := sub_ne_zero.mpr hca.symm
  have hratio : secantRatio (C A * (X - C c) ^ d + C B) a c = 1 / (d : ℝ) := by
    unfold secantRatio
    rw [hderiv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_pow hd0, mul_zero, zero_add]
    have hpow : (a - c) ^ d = (a - c) * (a - c) ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hsimp :
        (B - (A * (a - c) ^ d + B)) / ((c - a) * (A * (d : ℂ) * (a - c) ^ (d - 1))) =
          1 / (d : ℂ) := by
      have hnum : B - (A * (a - c) ^ d + B) = -(A * ((a - c) * (a - c) ^ (d - 1))) := by
        rw [hpow]
        ring
      have hca_eq : c - a = -(a - c) := by ring
      rw [hnum, hca_eq]
      have hpow_ne : (a - c) ^ (d - 1) ≠ 0 := pow_ne_zero _ hac
      field_simp [hA, hdC, hac, hpow_ne]
    rw [hsimp, norm_div, norm_one, Complex.norm_natCast]
  unfold dualSmaleD secantRatios
  rw [hcrit, Set.image_singleton, csSup_singleton, hratio]

/-- Shifted-power witness `P(z) = ((1 + z)^d - 1) / d` gives `d * D_min(d) ≤ 1` for all `d ≥ 2`. -/
theorem shiftedPower_witness_and_Dmin_le (d : ℕ) (hd : 2 ≤ d) :
    IsNormalized d (shiftedPower d) ∧
    dualSmaleD0 (shiftedPower d) = 1 / (d : ℝ) ∧
    (d : ℝ) * Dmin d ≤ 1 := by
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hshift_eq : shiftedPower d = C ((d : ℂ)⁻¹) * (X - C (-1 : ℂ)) ^ d + C (-(d : ℂ)⁻¹) := by
    unfold shiftedPower
    simp only [map_neg, sub_neg_eq_add, map_one]
    ring
  have hext : IsExtremalForm d (shiftedPower d) :=
    ⟨(d : ℂ)⁻¹, -(d : ℂ)⁻¹, -1, inv_ne_zero hdC, hshift_eq⟩
  have hdeg : (shiftedPower d).natDegree = d := by
    rw [hshift_eq]
    have hpow_deg : ((X - C (-1 : ℂ)) ^ d).natDegree = d := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have hmul_deg : (C ((d : ℂ)⁻¹) * (X - C (-1 : ℂ)) ^ d).natDegree = d := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hdC), hpow_deg]
    have hlt : (C (-(d : ℂ)⁻¹)).natDegree < (C ((d : ℂ)⁻¹) * (X - C (-1 : ℂ)) ^ d).natDegree := by
      rw [Polynomial.natDegree_C, hmul_deg]
      omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hmul_deg]
  have h0 : (shiftedPower d).eval 0 = 0 := by
    simp [shiftedPower]
  have h'0 : (shiftedPower d).derivative.eval 0 = 1 := by
    rw [hshift_eq, derivative_extremalForm]
    simp [inv_mul_cancel₀ hdC]
  have hnorm : IsNormalized d (shiftedPower d) := ⟨hdeg, h0, h'0⟩
  have hval : dualSmaleD0 (shiftedPower d) = 1 / (d : ℝ) :=
    extremal_form_dualSmaleD d hd (shiftedPower d) hext 0 (by rw [h'0]; exact one_ne_zero)
  have hDmin_le : Dmin d ≤ 1 / (d : ℝ) := by
    unfold Dmin
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨P, a, hPdeg, ha, rfl⟩
      obtain ⟨_, _, _, ⟨c, _, hc⟩, _⟩ := dualSmaleD_attained d hd P hPdeg a ha
      rw [hc]
      exact secantRatio_nonneg P a c
    · exact ⟨shiftedPower d, 0, hdeg, by rw [h'0]; exact one_ne_zero, hval.symm⟩
  have hmul : (d : ℝ) * Dmin d ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hDmin_le (le_of_lt hd_pos)
    rwa [mul_one_div_cancel (ne_of_gt hd_pos)] at h1
  exact ⟨hnorm, hval, hmul⟩

end DualSmale.Proofs
end
end
