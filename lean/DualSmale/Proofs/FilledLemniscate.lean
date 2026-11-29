/-
DualSmale — Proposition 3.3 (Filled lemniscate and exterior Green limit):
radial Lagrange equicontinuity |g_d(z + h) - g_d(z)| ≤ √(8 ‖h‖) via holomorphic Maximum Modulus
on P_d(w + h) / P_d(w), global Arzelà–Ascoli compactness, Montel derivative convergence via
u_d = exp(-L_d), Cauchy+Jensen upper bound on {g = 0}, and full-sequence convergence g_d → H⁺.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.LemniscateConnected
public import DualSmale.Proofs.Section2And3Deep
public import DualSmale.Proofs.Section3Macro
public import DualSmale.Proofs.RiemannMappingFull
public import DualSmale.Proofs.HomologicalCauchy
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

/-! ### Part 1: Radial Lagrange Bound from Any Continuum Point & Global 1/2-Hölder Bound -/

/-- Exact degree-`d` Chebyshev polynomial `T_d` on `ℝ` (recurrence copy for radial Lagrange). -/
private def chebT_fl : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C (2 : ℝ) * X * chebT_fl (n + 1) - chebT_fl n

private lemma chebT_fl_natDegree_le : ∀ n : ℕ, (chebT_fl n).natDegree ≤ n
  | 0 => by simp [chebT_fl]
  | 1 => by simp [chebT_fl]
  | n + 2 => by
    simp only [chebT_fl]
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (le_trans (chebT_fl_natDegree_le n) (by omega)))
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 : (C (2 : ℝ) * X).natDegree ≤ 1 := le_trans Polynomial.natDegree_mul_le (by simp)
    have h2 := chebT_fl_natDegree_le (n + 1)
    omega

private lemma chebT_fl_eval_cos : ∀ (n : ℕ) (θ : ℝ), (chebT_fl n).eval (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebT_fl]
  | 1, θ => by simp [chebT_fl]
  | n + 2, θ => by
    simp only [chebT_fl, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      chebT_fl_eval_cos (n + 1) θ, chebT_fl_eval_cos n θ]
    have hadd : (((n + 2 : ℕ) : ℝ)) * θ = (((n + 1 : ℕ) : ℝ)) * θ + θ := by push_cast; ring
    have hsub : (n : ℝ) * θ = (((n + 1 : ℕ) : ℝ)) * θ - θ := by push_cast; ring
    rw [hadd, hsub, Real.cos_add, Real.cos_sub]
    ring

private lemma chebT_fl_eval_cosh : ∀ (n : ℕ) (η : ℝ), (chebT_fl n).eval (Real.cosh η) = Real.cosh ((n : ℝ) * η)
  | 0, η => by simp [chebT_fl]
  | 1, η => by simp [chebT_fl]
  | n + 2, η => by
    simp only [chebT_fl, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      chebT_fl_eval_cosh (n + 1) η, chebT_fl_eval_cosh n η]
    have hadd : (((n + 2 : ℕ) : ℝ)) * η = (((n + 1 : ℕ) : ℝ)) * η + η := by push_cast; ring
    have hsub : (n : ℝ) * η = (((n + 1 : ℕ) : ℝ)) * η - η := by push_cast; ring
    rw [hadd, hsub, Real.cosh_add, Real.cosh_sub]
    ring

/-- Lagrange interpolation identity for polynomials of degree `≤ d` over any field. -/
private lemma lagrange_interp_fl {F : Type*} [Field F] {d : ℕ}
    (P : F[X]) (hdeg : P.natDegree ≤ d) (z : Fin (d + 1) → F) (hinj : Function.Injective z) :
    P = ∑ j : Fin (d + 1), C (P.eval (z j)) * ∏ k ∈ Finset.univ.erase j, (C (z j - z k)⁻¹ * (X - C (z k))) := by
  set L : F[X] := ∑ j : Fin (d + 1),
    C (P.eval (z j)) * ∏ k ∈ Finset.univ.erase j, (C (z j - z k)⁻¹ * (X - C (z k)))
  have hL_deg : L.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun j _ => ?_)
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hterm : ∀ k ∈ Finset.univ.erase j, (C (z j - z k)⁻¹ * (X - C (z k))).natDegree ≤ 1 := fun k _ => by
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp)
    calc ∑ k ∈ Finset.univ.erase j, (C (z j - z k)⁻¹ * (X - C (z k))).natDegree
        ≤ ∑ _k ∈ Finset.univ.erase j, 1 :=
          Finset.sum_le_sum (f := fun k => (C (z j - z k)⁻¹ * (X - C (z k))).natDegree) hterm
      _ = (Finset.univ.erase j).card := by simp
      _ = d := by simp [Finset.card_erase_of_mem]
  have hLeval : ∀ i : Fin (d + 1), L.eval (z i) = P.eval (z i) := by
    intro i
    dsimp [L]
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hone : ∀ k ∈ Finset.univ.erase i, (C (z i - z k)⁻¹ * (X - C (z k))).eval (z i) = 1 := by
        intro k hk
        have hki : z i - z k ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hk).1 (hinj h.symm))
        simp [inv_mul_cancel₀ hki]
      rw [Finset.prod_congr rfl hone, Finset.prod_const_one, mul_one]
    · intro j _ hji
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩
      have h0 : (C (z j - z i)⁻¹ * (X - C (z i))).eval (z i) = 0 := by simp
      rw [Finset.prod_eq_zero hi_mem h0, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  by_contra hne
  have hsub_ne : P - L ≠ 0 := sub_ne_zero.mpr hne
  have hsub_deg : (P - L).natDegree ≤ d := le_trans (Polynomial.natDegree_sub_le _ _) (max_le hdeg hL_deg)
  have hcard_le : (Finset.univ.image z).card ≤ (P - L).roots.toFinset.card := by
    apply Finset.card_le_card
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hLeval i, sub_self]
  have himg_card : (Finset.univ.image z).card = d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hroots_le : (P - L).roots.toFinset.card ≤ d :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hsub_deg)
  omega

/-- **Radial Lagrange Bound from Any Continuum Point (`g_d(x + h) ≤ √(8 ‖h‖)` for `x ∈ K_d`):**
    If `P : ℂ[X]` has degree `d ≥ 1`, `K ⊆ ℂ` is connected, `x, y ∈ K` with `1 / 2 ≤ ‖y - x‖`,
    and `‖P.eval w‖ ≤ τ` (`τ > 0`) for all `w ∈ K`, then for EVERY `z ∈ ℂ`:
    `‖P.eval z‖ ≤ τ * Real.exp ((d : ℝ) * Real.sqrt (8 * ‖z - x‖))`! -/
theorem radial_lagrange_from_continuum_point {d : ℕ} (hd : 1 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree ≤ d)
    {K : Set ℂ} (hKconn : IsConnected K) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K)
    (hdist : 1 / 2 ≤ ‖y - x‖) {τ : ℝ} (hτ : 0 < τ) (hbd : ∀ w ∈ K, ‖P.eval w‖ ≤ τ)
    (z : ℂ) :
    ‖P.eval z‖ ≤ τ * Real.exp ((d : ℝ) * Real.sqrt (8 * ‖z - x‖)) := by
  set R : ℝ := ‖y - x‖
  have hR_pos : 0 < R := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set t : Fin (d + 1) → ℝ := fun j => R * (1 - Real.cos ((j : ℝ) * Real.pi / (d : ℝ))) / 2
  have ht_strictMono : StrictMono t := by
    intro i j hij
    dsimp [t]
    have h1 : (i : ℝ) * Real.pi / (d : ℝ) < (j : ℝ) * Real.pi / (d : ℝ) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) Real.pi_pos) hd_pos
    have hi0 : 0 ≤ (i : ℝ) * Real.pi / (d : ℝ) := by positivity
    have hj_le : (j : ℝ) * Real.pi / (d : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hd_pos]
      have hj_le_d : (j : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      nlinarith [Real.pi_pos]
    have hcos_lt := Real.strictAntiOn_cos ⟨hi0, le_trans (le_of_lt h1) hj_le⟩
      ⟨le_trans hi0 (le_of_lt h1), hj_le⟩ h1
    nlinarith
  have ht_range : ∀ j : Fin (d + 1), t j ∈ Set.Icc 0 R := fun j => by
    dsimp [t]
    have h1 := Real.neg_one_le_cos ((j : ℝ) * Real.pi / (d : ℝ))
    have h2 := Real.cos_le_one ((j : ℝ) * Real.pi / (d : ℝ))
    constructor <;> nlinarith
  -- Pick nodes `w j ∈ K` with `‖w j - x‖ = t j` by intermediate value theorem on connected `K`!
  have hnodes : ∀ j : Fin (d + 1), ∃ w ∈ K, ‖w - x‖ = t j := by
    intro j
    have himg_conn : IsPreconnected ((fun w : ℂ => ‖w - x‖) '' K) :=
      hKconn.isPreconnected.image _ (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
    have h0_mem : (0 : ℝ) ∈ (fun w : ℂ => ‖w - x‖) '' K := ⟨x, hx, by simp⟩
    have hR_mem : R ∈ (fun w : ℂ => ‖w - x‖) '' K := ⟨y, hy, rfl⟩
    have hsub := himg_conn.Icc_subset h0_mem hR_mem
    obtain ⟨w, hwK, hweq⟩ := hsub (ht_range j)
    exact ⟨w, hwK, hweq⟩
  choose w hwK hw_norm using hnodes
  have hw_inj : Function.Injective w := fun i j heq => by
    have h1 : t i = t j := by rw [← hw_norm i, ← hw_norm j, heq]
    exact ht_strictMono.injective h1
  -- Evaluate Lagrange interpolation of `Q(u) = P(x + u)` at `u = z - x` with nodes `w j - x`!
  let Q : ℂ[X] := P.comp (X + C x)
  have hQ_deg : Q.natDegree ≤ d := by
    refine le_trans Polynomial.natDegree_comp_le ?_
    have hlin : (X + C x : ℂ[X]).natDegree ≤ 1 := le_trans (Polynomial.natDegree_add_le _ _) (by simp)
    nlinarith
  let nodes : Fin (d + 1) → ℂ := fun j => w j - x
  have hnodes_inj : Function.Injective nodes := fun i j heq => hw_inj (sub_left_inj.mp heq)
  have hlag := congr_arg (fun p : ℂ[X] => p.eval (z - x)) (lagrange_interp_fl Q hQ_deg nodes hnodes_inj)
  have hQ_at_zx : Q.eval (z - x) = P.eval z := by
    simp [Q, Polynomial.eval_comp, sub_add_cancel]
  have hQ_at_node : ∀ j : Fin (d + 1), Q.eval (nodes j) = P.eval (w j) := fun j => by
    simp [Q, nodes, Polynomial.eval_comp, sub_add_cancel]
  rw [hQ_at_zx, Polynomial.eval_finsetSum] at hlag
  set u : ℝ := ‖z - x‖
  have hu0 : 0 ≤ u := norm_nonneg _
  have hcheb_lag : ∑ j : Fin (d + 1), ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k| =
      (chebT_fl d).eval (1 + 2 * u / R) := by
    set F : ℝ[X] := (chebT_fl d).comp (1 - C (2 / R) * X)
    have hF_deg : F.natDegree ≤ d := by
      refine le_trans Polynomial.natDegree_comp_le ?_
      have hlin : (1 - C (2 / R) * X : ℝ[X]).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (le_trans Polynomial.natDegree_mul_le (by simp)))
      have hc := chebT_fl_natDegree_le d
      nlinarith
    have hF_eval : ∀ s : ℝ, F.eval s = (chebT_fl d).eval (1 - 2 * s / R) := fun s => by
      simp [F, Polynomial.eval_comp]; ring_nf
    have hF_node : ∀ j : Fin (d + 1), F.eval (t j) = (-1 : ℝ) ^ (j : ℕ) := fun j => by
      rw [hF_eval (t j)]
      have harg : 1 - 2 * t j / R = Real.cos ((j : ℝ) * Real.pi / (d : ℝ)) := by
        dsimp [t]; field_simp [hR_pos.ne']; ring
      rw [harg, chebT_fl_eval_cos]
      have hmul : (d : ℝ) * ((j : ℝ) * Real.pi / (d : ℝ)) = (j : ℝ) * Real.pi := by
        field_simp [hd_pos.ne']
      rw [hmul, Real.cos_nat_mul_pi]
    have hl2 := congr_arg (fun p : ℝ[X] => p.eval (-u)) (lagrange_interp_fl F hF_deg t ht_strictMono.injective)
    rw [hF_eval (-u), show 1 - 2 * (-u) / R = 1 + 2 * u / R by ring, Polynomial.eval_finsetSum] at hl2
    rw [hl2]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.eval_mul, Polynomial.eval_C, hF_node j, Polynomial.eval_prod]
    have hfac : ∀ k ∈ Finset.univ.erase j,
        (C (t j - t k)⁻¹ * (X - C (t k))).eval (-u) =
          (if k < j then (1 : ℝ) else -1) * (-1 : ℝ) * ((u + t k) / |t j - t k|) := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
      split_ifs with hlt
      · have hpos : 0 < t j - t k := sub_pos.mpr (ht_strictMono hlt)
        rw [abs_of_pos hpos]; field_simp [hpos.ne']; ring
      · have hgt : j < k := lt_of_le_of_ne (not_lt.mp hlt) hkj.symm
        have hneg : t j - t k < 0 := sub_neg.mpr (ht_strictMono hgt)
        rw [abs_of_neg hneg]; field_simp [hneg.ne']; ring
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hcard_erase : (Finset.univ.erase j).card = d := by simp [Finset.card_erase_of_mem]
    have hprod_m1 : ∏ _k ∈ Finset.univ.erase j, (-1 : ℝ) = (-1 : ℝ) ^ d := by
      rw [Finset.prod_const, hcard_erase]
    have hprod_sgn :
        ∏ k ∈ Finset.univ.erase j, (if k < j then (1 : ℝ) else -1) = (-1 : ℝ) ^ (d - (j : ℕ)) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
      congr 1
      have hcard_gt : ((Finset.univ.erase j).filter (fun k : Fin (d + 1) => ¬ k < j)).card = d - (j : ℕ) := by
        have hfilt : (Finset.univ.erase j).filter (fun k : Fin (d + 1) => ¬ k < j) =
            Finset.univ.filter (fun k : Fin (d + 1) => (j : ℕ) < (k : ℕ)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
          constructor
          · rintro ⟨hkj, hnot⟩; exact lt_of_le_of_ne (not_lt.mp hnot) (Fin.val_ne_of_ne hkj).symm
          · intro hlt; exact ⟨fun h => by subst h; exact lt_irrefl _ hlt, not_lt.mpr hlt.le⟩
        rw [hfilt]
        have hbij : (Finset.univ.filter (fun k : Fin (d + 1) => (j : ℕ) < (k : ℕ))).card =
            (Finset.Ioo (j : ℕ) (d + 1)).card := by
          refine Finset.card_bij (fun k _ => (k : ℕ)) ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ioo]; exact ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm; rw [Finset.mem_Ioo] at hm
            exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
        rw [hbij, Nat.card_Ioo]; omega
      exact hcard_gt
    rw [hprod_m1, hprod_sgn]
    have hpow1 : (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (d - (j : ℕ)) * (-1 : ℝ) ^ d) = 1 := by
      rw [← mul_assoc, ← pow_add, ← pow_add,
        show (j : ℕ) + (d - (j : ℕ)) + d = 2 * d by have := j.isLt; omega, pow_mul]
      norm_num
    calc ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k|
        = 1 * ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k| := (one_mul _).symm
      _ = (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (d - (j : ℕ)) * (-1 : ℝ) ^ d) *
            ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k| := by rw [hpow1]
      _ = (-1 : ℝ) ^ (j : ℕ) * (((-1 : ℝ) ^ (d - (j : ℕ)) * (-1 : ℝ) ^ d) *
            ∏ k ∈ Finset.univ.erase j, (u + t k) / |t j - t k|) := by ring
  -- Triangle inequality + reverse triangle inequality on Lagrange sum!
  have hnorm_le : ‖P.eval z‖ ≤ τ * (chebT_fl d).eval (1 + 2 * u / R) := by
    rw [hlag, ← hcheb_lag, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_C, hQ_at_node j, norm_mul, Polynomial.eval_prod, norm_prod]
    refine mul_le_mul (hbd (w j) (hwK j)) ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _) hτ.le
    gcongr with k hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, norm_mul, norm_inv]
    have hnum : ‖(z - x) - nodes k‖ ≤ u + t k := by
      calc ‖(z - x) - nodes k‖ ≤ ‖z - x‖ + ‖nodes k‖ := norm_sub_le _ _
        _ = u + t k := by rw [hw_norm k]
    have hden_pos : 0 < |t j - t k| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hkj (ht_strictMono.injective h.symm)))
    have hden_le : |t j - t k| ≤ ‖nodes j - nodes k‖ := by
      rw [← hw_norm j, ← hw_norm k]; exact abs_norm_sub_norm_le (nodes j) (nodes k)
    rw [← div_eq_inv_mul]
    exact div_le_div₀ (by have := (ht_range k).1; linarith) hnum hden_pos hden_le
  -- Bound `(chebT_fl d).eval (1 + 2 * u / R) ≤ exp(d * arcosh(1 + 4 * u)) ≤ exp(d * √(8 * u))`!
  have harg_le : 1 + 2 * u / R ≤ 1 + 4 * u := by
    have h1 : 2 * u / R ≤ 2 * u / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hdist
    linarith
  have h1le1 : 1 ≤ 1 + 2 * u / R := by linarith [div_nonneg (by positivity : 0 ≤ 2 * u) hR_pos.le]
  have hcosh_eq : (chebT_fl d).eval (1 + 2 * u / R) = Real.cosh ((d : ℝ) * Real.arcosh (1 + 2 * u / R)) := by
    rw [← chebT_fl_eval_cosh d (Real.arcosh (1 + 2 * u / R)), Real.cosh_arcosh h1le1]
  have hcheb_le : (chebT_fl d).eval (1 + 2 * u / R) ≤ Real.exp ((d : ℝ) * Real.sqrt (8 * u)) := by
    rw [hcosh_eq]
    have h1 := prop_3_2_arcosh_and_chebyshev_bounds.2.2 d (1 + 2 * u / R) h1le1
    have h2 : Real.arcosh (1 + 2 * u / R) ≤ Real.arcosh (1 + 4 * u) := by
      have hη1 : 0 ≤ Real.arcosh (1 + 2 * u / R) := Real.arcosh_nonneg h1le1
      have hη2 : 0 ≤ Real.arcosh (1 + 4 * u) := Real.arcosh_nonneg (by linarith)
      have hc1 := Real.cosh_arcosh h1le1
      have hc2 := Real.cosh_arcosh (by linarith : (1 : ℝ) ≤ 1 + 4 * u)
      by_contra hgt
      push Not at hgt
      have hpos_sum : 0 < Real.arcosh (1 + 4 * u) + Real.arcosh (1 + 2 * u / R) := by linarith
      have hexp1 : Real.exp (Real.arcosh (1 + 4 * u)) < Real.exp (Real.arcosh (1 + 2 * u / R)) :=
        Real.exp_lt_exp.mpr hgt
      have hexp2 : Real.exp (-(Real.arcosh (1 + 4 * u) + Real.arcosh (1 + 2 * u / R))) < 1 :=
        Real.exp_lt_one_iff.mpr (by linarith)
      have hdiff : Real.cosh (Real.arcosh (1 + 2 * u / R)) - Real.cosh (Real.arcosh (1 + 4 * u)) =
          (Real.exp (Real.arcosh (1 + 2 * u / R)) - Real.exp (Real.arcosh (1 + 4 * u))) *
            (1 - Real.exp (-(Real.arcosh (1 + 4 * u) + Real.arcosh (1 + 2 * u / R)))) / 2 := by
        rw [Real.cosh_eq, Real.cosh_eq, neg_add, Real.exp_add]
        have he1 : Real.exp (Real.arcosh (1 + 2 * u / R)) * Real.exp (-Real.arcosh (1 + 2 * u / R)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have he2 : Real.exp (Real.arcosh (1 + 4 * u)) * Real.exp (-Real.arcosh (1 + 4 * u)) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linear_combination (Real.exp (-Real.arcosh (1 + 4 * u)) * he1 - Real.exp (-Real.arcosh (1 + 2 * u / R)) * he2) / 2
      have hpos_diff : 0 < Real.cosh (Real.arcosh (1 + 2 * u / R)) - Real.cosh (Real.arcosh (1 + 4 * u)) := by
        rw [hdiff]; positivity
      linarith
    have h3 := prop_3_2_arcosh_and_chebyshev_bounds.1 u hu0
    exact h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h2.trans h3) hd_pos.le))
  exact hnorm_le.trans (mul_le_mul_of_nonneg_left hcheb_le hτ.le)

/-- **Global `1/2`-Hölder Equicontinuity of `g_d(z) = d⁻¹ log⁺(|P_d(z)| / τ_d)`:**
    For any normalized degree-`d` polynomial `P` (`d ≥ 2`) with `maxCritRadius P = 1` and
    `maxCritValue P < τ`, the function `g(z) = d⁻¹ logPos (‖P.eval z‖ / τ)` obeys
    `|g (z + h) - g z| ≤ Real.sqrt (8 * ‖h‖)` for ALL `z, h ∈ ℂ`! -/
private lemma mem_cocompact_complex_iff {s : Set ℂ} :
    s ∈ cocompact ℂ ↔ ∃ R : ℝ, ∀ w : ℂ, R < ‖w‖ → w ∈ s := by
  rw [Metric.mem_cocompact_iff_closedBall_compl_subset (0 : ℂ)]
  constructor
  · rintro ⟨R, hR⟩; exact ⟨R, fun w hw => hR (by simpa [mem_closedBall_zero_iff] using hw)⟩
  · rintro ⟨R, hR⟩; exact ⟨R, fun w hw => hR w (by simpa [mem_closedBall_zero_iff] using hw)⟩

private lemma finite_compl_mem_codiscreteWithin {S T : Set ℂ} (hS : S.Finite) :
    Sᶜ ∈ codiscreteWithin T := by
  rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  intro y _
  have hcl : IsClosed (S \ {y}) := (hS.subset Set.sdiff_subset).isClosed
  have hopen : IsOpen (S \ {y})ᶜ := hcl.isOpen_compl
  have hy : y ∈ (S \ {y})ᶜ := fun h => h.2 rfl
  refine Filter.mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds hy)) ?_
  intro z ⟨hz1, hz2⟩
  exact Or.inl fun hzS => hz2 ⟨hzS, hz1⟩

theorem filledLemniscate_holder_equicontinuous
    {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P) (hR1 : maxCritRadius P = 1)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_gt : maxCritValue P < τ) :
    let g : ℂ → ℝ := fun z => ((d : ℝ)⁻¹) * logPos (‖P.eval z‖ / τ)
    ∀ z h : ℂ, |g (z + h) - g z| ≤ Real.sqrt (8 * ‖h‖) := by
  intro g
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : Set ℂ := {w : ℂ | ‖P.eval w‖ ≤ τ}
  -- `K` is connected (`closure {|P| < τ}` or contains `{|P| < τ}` plus `0` and a critical point of modulus `1`!):
  have hKopen_conn : IsConnected {w : ℂ | ‖P.eval w‖ < τ} := lemniscate_connected d hd P hP.1 τ hτ_gt
  have hK_conn : IsConnected K := by
    -- Every `w ∈ K` lies in `closure {|P| < τ}` because `P` is nonconstant holomorphic (open mapping)!
    have hsub_cl : K ⊆ closure {w : ℂ | ‖P.eval w‖ < τ} := by
      intro w hw
      rcases lt_or_eq_of_le (show ‖P.eval w‖ ≤ τ from hw) with hlt | heq
      · exact subset_closure hlt
      · rw [Metric.mem_closure_iff]
        intro ε hε
        have hP_an : AnalyticOnNhd ℂ P.eval univ := P.differentiable.differentiableOn.analyticOnNhd isOpen_univ
        have hP_open : IsOpen (P.eval '' Metric.ball w ε) := by
          have h1 := (hP_an.mono (subset_univ _)).is_constant_or_isOpen
            (convex_ball w ε).isPreconnected
          have hopen_fn := h1.resolve_left fun ⟨c, hc⟩ => by
            have hconst_all := hP_an.eqOn_of_preconnected_of_eventuallyEq
              analyticOnNhd_const isPreconnected_univ (mem_univ w)
              (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)) hc)
            have hd0 : P.derivative.eval 0 = 0 := by
              have hpeq : (fun z => P.eval z) = fun _ => c := funext (fun z => hconst_all (mem_univ z))
              have h1 := (P.hasDerivAt 0).deriv
              rw [hpeq, deriv_const] at h1; exact h1.symm
            rw [hP.2.2] at hd0; exact one_ne_zero hd0
          exact hopen_fn _ Subset.rfl isOpen_ball
        obtain ⟨δ, hδ, hball_img⟩ := Metric.mem_nhds_iff.mp (hP_open.mem_nhds ⟨w, mem_ball_self hε, rfl⟩)
        let s : ℝ := min (δ / (2 * τ)) (1 / 2)
        have hs0 : 0 < s := lt_min (by positivity) (by norm_num)
        have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        let y : ℂ := ((1 - s : ℝ) : ℂ) * P.eval w
        have hy_in : y ∈ Metric.ball (P.eval w) δ := by
          rw [mem_ball, dist_eq_norm, show y - P.eval w = -((s : ℝ) : ℂ) * P.eval w by dsimp [y]; push_cast; ring,
            norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs0.le, heq]
          have h1 : s * τ ≤ δ / 2 := by
            have := min_le_left (δ / (2 * τ)) (1 / 2)
            have h2 := (le_div_iff₀ (by positivity : 0 < 2 * τ)).mp (by linarith : s ≤ δ / (2 * τ))
            linarith
          linarith
        obtain ⟨u, huB, hPu⟩ := hball_img hy_in
        refine ⟨u, ?_, by rw [dist_comm]; exact Metric.mem_ball.mp huB⟩
        change ‖P.eval u‖ < τ
        rw [show P.eval u = y from hPu, show ‖y‖ = (1 - s) * τ by
          dsimp [y]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), heq]]
        nlinarith
    exact ⟨⟨0, by simp [K, hP.2.1, hτ_pos.le]⟩,
      hKopen_conn.isPreconnected.subset_closure (fun w hw => show ‖P.eval w‖ ≤ τ from hw.le) hsub_cl⟩
  -- `0 ∈ K` and some critical point `cR ∈ K` has `‖cR‖ = 1`!
  have h0K : (0 : ℂ) ∈ K := by simp [K, hP.2.1, hτ_pos.le]
  have hcR_ex : ∃ cR ∈ K, ‖cR‖ = 1 := by
    have hset := criticalPoints_eq_coe_finset hd hP.1
    have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hP.1
    obtain ⟨cR, hcR_mem, hcR_max⟩ :=
      Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖c‖) hne
    have hcR_crit : cR ∈ criticalPoints P := by rw [hset]; exact hcR_mem
    have hnorm1 : ‖cR‖ = 1 := by
      have hgr : IsGreatest ((fun c : ℂ => ‖c‖) '' criticalPoints P) ‖cR‖ :=
        ⟨⟨cR, hcR_crit, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hcR_max c hc⟩
      rw [← hR1, maxCritRadius, hgr.csSup_eq]
    have hPcR : ‖P.eval cR‖ ≤ τ := by
      have hbdd : BddAbove ((fun c : ℂ => ‖P.eval c‖) '' criticalPoints P) :=
        ((criticalPoints_eq_coe_finset hd hP.1 ▸ (criticalPointFinset P).finite_toSet).image _).bddAbove
      have hleM : ‖P.eval cR‖ ≤ maxCritValue P := le_csSup hbdd ⟨cR, hcR_crit, rfl⟩
      linarith
    exact ⟨cR, hPcR, hnorm1⟩
  rcases hcR_ex with ⟨cR, hcRK, hcR1⟩
  -- Step 1: For every `x ∈ K` and `z ∈ ℂ`, `‖P.eval z‖ ≤ τ * exp(d * √(8 ‖z - x‖))`!
  have hK_bound : ∀ x ∈ K, ∀ z : ℂ, ‖P.eval z‖ ≤ τ * Real.exp ((d : ℝ) * Real.sqrt (8 * ‖z - x‖)) := by
    intro x hx z
    by_cases hx12 : 1 / 2 ≤ ‖0 - x‖
    · exact radial_lagrange_from_continuum_point (by omega) hP.1.le hK_conn hx h0K hx12 hτ_pos (fun w hw => hw) z
    · have hcR_dist : 1 / 2 ≤ ‖cR - x‖ := by
        rw [zero_sub, norm_neg] at hx12
        have htri : ‖cR‖ ≤ ‖cR - x‖ + ‖x‖ := by
          calc ‖cR‖ = ‖(cR - x) + x‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        linarith [hcR1]
      exact radial_lagrange_from_continuum_point (by omega) hP.1.le hK_conn hx hcRK hcR_dist hτ_pos (fun w hw => hw) z
  -- Step 2: One-sided bound `g (z + h) - g z ≤ √(8 ‖h‖)` for ALL `z, h ∈ ℂ` via Maximum Modulus on `P(w + h) / P(w)`!
  have honesided : ∀ z h : ℂ, g (z + h) - g z ≤ Real.sqrt (8 * ‖h‖) := by
    intro z h
    by_cases hzK : z ∈ K
    · have hgz0 : g z = 0 := by
        dsimp [g, logPos]
        have hdiv : ‖P.eval z‖ / τ ≤ 1 := (div_le_one hτ_pos).mpr hzK
        have hlog : Real.log (‖P.eval z‖ / τ) ≤ 0 := by
          rcases eq_or_lt_of_le (div_nonneg (norm_nonneg (P.eval z)) hτ_pos.le) with h0 | hpos
          · rw [← h0, Real.log_zero]
          · exact Real.log_nonpos hpos.le hdiv
        rw [max_eq_left hlog, mul_zero]
      rw [hgz0, sub_zero]
      dsimp [g, logPos]
      rw [inv_mul_le_iff₀ hd_pos]
      apply max_le (by positivity)
      have h1 := hK_bound z hzK (z + h)
      rw [add_sub_cancel_left] at h1
      rcases eq_or_lt_of_le (norm_nonneg (P.eval (z + h))) with h0 | hpos
      · rw [← h0, zero_div, Real.log_zero]; positivity
      · exact (Real.log_le_iff_le_exp (div_pos hpos hτ_pos)).mpr ((div_le_iff₀ hτ_pos).mpr (by linarith))
    · -- `z ∉ K` (`τ < ‖P.eval z‖`): apply Maximum Modulus to `q(w) = P(w + h) / P(w)` on `ball 0 R \ K` as `R → ∞`!
      have hPz_gt : τ < ‖P.eval z‖ := lt_of_not_ge hzK
      have hK_closed : IsClosed K := isClosed_le (continuous_norm.comp P.continuous) continuous_const
      -- `P(w + h) / P(w) → 1` as `‖w‖ → ∞`!
      have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
        intro h0; have := hP.1; rw [h0, Polynomial.natDegree_zero] at this; omega)
      have hP_asymp : ∀ ε > 0, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ w : ℂ, R₀ ≤ ‖w‖ →
          ‖P.eval (w + h) / P.eval w‖ ≤ 1 + ε := by
        intro ε hε
        have hlim_P : Tendsto (fun w : ℂ => P.eval w / w ^ d) (cocompact ℂ) (𝓝 P.leadingCoeff) := by
          -- Use exact leading-term decomposition `P.eval w / w ^ d = P.leadingCoeff + ∑_{k < d} coeff k * w^(k - d)`!
          rw [Metric.tendsto_nhds]
          intro δ hδ
          have hsum_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 1 ≤ ‖w‖ →
              ‖P.eval w / w ^ d - P.leadingCoeff‖ ≤ M / ‖w‖ := by
            refine ⟨∑ k ∈ Finset.range d, ‖P.coeff k‖, Finset.sum_nonneg (fun _ _ => norm_nonneg _), fun w hw1 => ?_⟩
            have hwnz : w ≠ 0 := norm_pos_iff.mp (by linarith)
            have hexp : P.eval w = P.leadingCoeff * w ^ d + ∑ k ∈ Finset.range d, P.coeff k * w ^ k := by
              rw [Polynomial.eval_eq_sum_range, hP.1, Finset.sum_range_succ, Polynomial.leadingCoeff, hP.1]
              ring
            have hdiff : P.eval w / w ^ d - P.leadingCoeff =
                ∑ k ∈ Finset.range d, P.coeff k * (w ^ k / w ^ d) := by
              rw [hexp, add_div, mul_div_cancel_right₀ _ (pow_ne_zero d hwnz), add_sub_cancel_left,
                Finset.sum_div]
              exact Finset.sum_congr rfl (fun k _ => by ring)
            rw [hdiff, Finset.sum_div]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
            rw [norm_mul, norm_div, norm_pow, norm_pow]
            have hkd : k + 1 ≤ d := Finset.mem_range.mp hk
            have hpow_le : ‖w‖ ^ k * ‖w‖ ≤ ‖w‖ ^ d := by
              rw [← pow_succ]; exact pow_le_pow_right₀ hw1 hkd
            have hdiv_le : ‖w‖ ^ k / ‖w‖ ^ d ≤ 1 / ‖w‖ := by
              rw [div_le_div_iff₀ (pow_pos (by linarith) d) (by linarith)]
              linarith
            calc ‖P.coeff k‖ * (‖w‖ ^ k / ‖w‖ ^ d) ≤ ‖P.coeff k‖ * (1 / ‖w‖) :=
                  mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
              _ = ‖P.coeff k‖ / ‖w‖ := by ring
          rcases hsum_bd with ⟨M, hM0, hM⟩
          rw [Filter.Eventually, mem_cocompact_complex_iff]
          refine ⟨max 1 (M / δ + 1), fun w hw => ?_⟩
          have hw1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) hw.le
          have hw2 : M / δ + 1 ≤ ‖w‖ := le_trans (le_max_right _ _) hw.le
          have h1 := hM w hw1
          have h2 : M / ‖w‖ < δ := by
            rw [div_lt_iff₀ (by linarith)]; nlinarith [(div_le_iff₀ hδ).mp (by linarith : M / δ ≤ ‖w‖ - 1)]
          exact lt_of_le_of_lt (by simpa [dist_eq_norm] using h1) h2
        -- Combine `P(w + h) / (w + h)^d → a_d`, `P(w) / w^d → a_d`, and `((w + h)/w)^d → 1`!
        have hadd_cocomp : Tendsto (fun w : ℂ => w + h) (cocompact ℂ) (cocompact ℂ) := by
          rw [Filter.tendsto_def]
          intro s hs
          rw [mem_cocompact_complex_iff] at hs ⊢
          rcases hs with ⟨R, hR⟩
          refine ⟨R + ‖h‖, fun w hw => hR (w + h) ?_⟩
          have htri := norm_sub_norm_le w (-h)
          rw [sub_neg_eq_add, norm_neg] at htri
          linarith
        have hlim_shift : Tendsto (fun w : ℂ => P.eval (w + h) / (w + h) ^ d) (cocompact ℂ) (𝓝 P.leadingCoeff) :=
          hlim_P.comp hadd_cocomp
        have hlim_pow : Tendsto (fun w : ℂ => ((w + h) / w) ^ d) (cocompact ℂ) (𝓝 1) := by
          have h1 : Tendsto (fun w : ℂ => 1 + h / w) (cocompact ℂ) (𝓝 (1 + 0)) := by
            refine tendsto_const_nhds.add ?_
            rw [Metric.tendsto_nhds]
            intro δ hδ
            rw [Filter.Eventually, mem_cocompact_complex_iff]
            refine ⟨‖h‖ / δ + 1, fun w hw => ?_⟩
            have hw_pos : 0 < ‖w‖ := lt_of_le_of_lt (by positivity) hw
            change dist (h / w) 0 < δ
            rw [dist_zero_right, norm_div, div_lt_iff₀ hw_pos]
            have : ‖h‖ / δ < ‖w‖ := by linarith
            linarith [(div_lt_iff₀ hδ).mp this]
          rw [add_zero] at h1
          have h2 : Tendsto (fun w : ℂ => (1 + h / w) ^ d) (cocompact ℂ) (𝓝 (1 ^ d)) := h1.pow d
          rw [one_pow] at h2
          refine h2.congr' ?_
          change {w : ℂ | (1 + h / w) ^ d = ((w + h) / w) ^ d} ∈ cocompact ℂ
          rw [mem_cocompact_complex_iff]
          refine ⟨1, fun w hw => ?_⟩
          have hwnz : w ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hw)
          change (1 + h / w) ^ d = ((w + h) / w) ^ d
          congr 1; field_simp [hwnz]
        have hlim_ratio : Tendsto (fun w : ℂ => P.eval (w + h) / P.eval w) (cocompact ℂ) (𝓝 1) := by
          have hq := ((hlim_shift.div hlim_P hlead_ne).mul hlim_pow)
          rw [div_self hlead_ne, one_mul] at hq
          refine hq.congr' ?_
          have hne_ev : ∀ᶠ w : ℂ in cocompact ℂ, w ≠ 0 ∧ w + h ≠ 0 ∧ P.eval w ≠ 0 := by
            have h1 : ∀ᶠ w : ℂ in cocompact ℂ, w ≠ 0 := by
              rw [Filter.Eventually, mem_cocompact_complex_iff]; exact ⟨1, fun w hw => norm_pos_iff.mp (by linarith)⟩
            have h2 : ∀ᶠ w : ℂ in cocompact ℂ, w + h ≠ 0 := by
              rw [Filter.Eventually, mem_cocompact_complex_iff]
              exact ⟨‖h‖ + 1, fun w hw h0 => by
                have : w = -h := eq_neg_of_add_eq_zero_left h0
                rw [this, norm_neg] at hw; linarith⟩
            have h3 : ∀ᶠ w : ℂ in cocompact ℂ, P.eval w / w ^ d ≠ 0 :=
              hlim_P.eventually_ne hlead_ne
            filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
            refine ⟨hw1, hw2, fun h0 => hw3 (by rw [h0, zero_div])⟩
          filter_upwards [hne_ev] with w ⟨hw1, hw2, hw3⟩
          dsimp only [Pi.div_apply]
          rw [div_pow]; field_simp [hw1, hw2, hw3]
        have hev := ((continuous_norm.tendsto (1 : ℂ)).comp hlim_ratio).eventually
          (gt_mem_nhds (by rw [norm_one]; linarith : ‖(1 : ℂ)‖ < 1 + ε))
        rw [Filter.Eventually, mem_cocompact_complex_iff] at hev
        rcases hev with ⟨R₀, hR₀⟩
        exact ⟨max (R₀ + 1) 1, by positivity, fun w hw => (hR₀ w (lt_of_lt_of_le (by linarith [le_max_left (R₀ + 1) 1]) hw)).le⟩
      -- Apply Maximum Modulus on `U_R := ball 0 R \ K` for every `ε > 0`!
      have hratio_le : ‖P.eval (z + h) / P.eval z‖ ≤ Real.exp ((d : ℝ) * Real.sqrt (8 * ‖h‖)) := by
        by_contra hgt
        push_neg at hgt
        let B : ℝ := Real.exp ((d : ℝ) * Real.sqrt (8 * ‖h‖))
        have hB_ge1 : 1 ≤ B := Real.one_le_exp (by positivity)
        let ε : ℝ := (‖P.eval (z + h) / P.eval z‖ - B) / 2
        have hε : 0 < ε := half_pos (sub_pos.mpr hgt)
        obtain ⟨R₀, hR₀_pos, hR₀⟩ := hP_asymp ε hε
        let R : ℝ := max (max R₀ (‖z‖ + 1)) 1
        have hR_pos : 0 < R := by positivity
        let U : Set ℂ := Metric.ball (0 : ℂ) R \ K
        have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset diff_subset
        have hU_diff : DiffContOnCl ℂ (fun w => P.eval (w + h) / P.eval w) U := by
          have hPnz : ∀ w ∈ closure U, P.eval w ≠ 0 := by
            intro w hw h0
            have hnot_in : w ∉ {u : ℂ | ‖P.eval u‖ < τ} := by
              intro hlt
              have hopen_lt : IsOpen {u : ℂ | ‖P.eval u‖ < τ} :=
                isOpen_lt (continuous_norm.comp P.continuous) continuous_const
              obtain ⟨u, hult, huU⟩ := mem_closure_iff_nhds.mp hw _ (hopen_lt.mem_nhds hlt)
              exact huU.2 (show ‖P.eval u‖ ≤ τ from hult.le)
            exact hnot_in (by simp [h0, hτ_pos])
          have hdiff_cl : DifferentiableOn ℂ (fun w => P.eval (w + h) / P.eval w) (closure U) :=
            ((P.differentiable.comp (differentiable_id.add (differentiable_const h))).differentiableOn).div
              P.differentiable.differentiableOn hPnz
          exact ⟨hdiff_cl.mono subset_closure, hdiff_cl.continuousOn⟩
        have hfront_le : ∀ w ∈ frontier U, ‖P.eval (w + h) / P.eval w‖ ≤ B + ε := by
          intro w hw
          have hU_open : IsOpen U := isOpen_ball.sdiff hK_closed
          have hw_not_U : w ∉ U := by rw [frontier, hU_open.interior_eq] at hw; exact hw.2
          have hw_clB : w ∈ Metric.closedBall (0 : ℂ) R :=
            closure_mono diff_subset hw.1 |> closure_ball_subset_closedBall
          by_cases hwK : w ∈ K
          · -- On `frontier U ∩ K`, `‖P.eval w‖ = τ`!
            have hPw_eq : ‖P.eval w‖ = τ := by
              refine le_antisymm hwK ?_
              by_contra hlt
              push_neg at hlt
              have hopen_lt : IsOpen {u : ℂ | ‖P.eval u‖ < τ} :=
                isOpen_lt (continuous_norm.comp P.continuous) continuous_const
              obtain ⟨u, hult, huU⟩ := mem_closure_iff_nhds.mp hw.1 _ (hopen_lt.mem_nhds hlt)
              exact huU.2 (show ‖P.eval u‖ ≤ τ from hult.le)
            have hnum := hK_bound w hwK (w + h)
            rw [add_sub_cancel_left] at hnum
            rw [norm_div, hPw_eq, div_le_iff₀ hτ_pos]
            nlinarith [hτ_pos]
          · -- `w ∉ K` and `w ∉ U`, so `w ∉ ball 0 R`, hence `‖w‖ = R ≥ R₀`!
            have hw_geR : R ≤ ‖w‖ := by
              by_contra hlt; push_neg at hlt; exact hw_not_U ⟨mem_ball_zero_iff.mpr hlt, hwK⟩
            have hR0_le : R₀ ≤ ‖w‖ := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hw_geR
            have h1 := hR₀ w hR0_le
            linarith
        have hzU : z ∈ U := ⟨mem_ball_zero_iff.mpr (by
          have : ‖z‖ + 1 ≤ R := (le_max_right _ _).trans (le_max_left _ _); linarith), hzK⟩
        have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hU_diff hfront_le (subset_closure hzU)
        dsimp [ε] at hmax; linarith
      -- Take `d⁻¹ log` of `‖P(z + h) / P(z)‖ ≤ exp(d √(8 ‖h‖))`!
      have hgz_eq : g z = ((d : ℝ)⁻¹) * Real.log (‖P.eval z‖ / τ) := by
        dsimp [g, logPos]
        rw [max_eq_right (Real.log_nonneg ((one_le_div hτ_pos).mpr hPz_gt.le))]
      rw [hgz_eq]
      dsimp [g, logPos]
      rcases le_or_gt (Real.log (‖P.eval (z + h)‖ / τ)) 0 with hle0 | hpos_log
      · rw [max_eq_left hle0, mul_zero, zero_sub]
        have hnn : 0 ≤ ((d : ℝ)⁻¹) * Real.log (‖P.eval z‖ / τ) :=
          mul_nonneg (inv_nonneg.mpr hd_pos.le) (Real.log_nonneg ((one_le_div hτ_pos).mpr hPz_gt.le))
        linarith [Real.sqrt_nonneg (8 * ‖h‖)]
      · rw [max_eq_right hpos_log.le, ← mul_sub, inv_mul_le_iff₀ hd_pos]
        have hPzh_pos : 0 < ‖P.eval (z + h)‖ := by
          by_contra h0; push_neg at h0
          have : ‖P.eval (z + h)‖ = 0 := le_antisymm h0 (norm_nonneg _)
          rw [this, zero_div, Real.log_zero] at hpos_log; exact lt_irrefl 0 hpos_log
        have hPz_pos : 0 < ‖P.eval z‖ := lt_trans hτ_pos hPz_gt
        have hlog_sub : Real.log (‖P.eval (z + h)‖ / τ) - Real.log (‖P.eval z‖ / τ) =
            Real.log (‖P.eval (z + h) / P.eval z‖) := by
          rw [norm_div, Real.log_div hPzh_pos.ne' hτ_pos.ne', Real.log_div hPz_pos.ne' hτ_pos.ne',
            Real.log_div hPzh_pos.ne' hPz_pos.ne']
          ring
        rw [hlog_sub]
        exact (Real.log_le_iff_le_exp (by rw [norm_div]; exact div_pos hPzh_pos hPz_pos)).mpr hratio_le
  -- Combine `honesided z h` and `honesided (z + h) (-h)`!
  intro z h
  rw [abs_le]
  refine ⟨?_, honesided z h⟩
  have hrev := honesided (z + h) (-h)
  rw [add_neg_cancel_right, norm_neg] at hrev
  linarith

/-! ### Part 2: Exact Shifted Jensen Identity for `P'` & Cauchy Upper Bound -/

/-- **Exact Shifted Jensen Identity for `P'`:**
    For any normalized degree-`d` polynomial `P` (`d ≥ 2`), any `z ∈ ℂ`, and any `s > 0`:
    `Real.circleAverage (fun y => ((d - 1 : ℕ) : ℝ)⁻¹ * Real.log ‖P.derivative.eval y‖) z s =`
    `  ((d - 1 : ℕ) : ℝ)⁻¹ * ((criticalCopies P).map (fun c => Real.log (max s ‖z - c‖) - Real.log ‖c‖)).sum`. -/
theorem deriv_shifted_jensen_eq {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    (z : ℂ) {s : ℝ} (hs : 0 < s) :
    Real.circleAverage (fun y => (((d - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖P.derivative.eval y‖) z s =
      (((d - 1 : ℕ) : ℝ)⁻¹) *
        ((criticalCopies P).map (fun c => Real.log (max s ‖z - c‖) - Real.log ‖c‖)).sum := by
  let Q : ℂ[X] := P.derivative
  have hQ0 : Q.eval 0 = 1 := hP.2.2
  have hQ_ne : Q ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hQ0; exact zero_ne_one hQ0
  have hroots_ne0 : ∀ c ∈ Q.roots, c ≠ 0 := fun c hc hc0 => by
    subst hc0; have := (Polynomial.mem_roots hQ_ne).mp hc; rw [Polynomial.IsRoot.def, hQ0] at this; exact one_ne_zero this
  set L : List ℂ := Q.roots.toList
  have hL_coe : (L : Multiset ℂ) = Q.roots := Multiset.coe_toList Q.roots
  set m : ℕ := L.length
  set cs : Fin m → ℂ := fun i => L.get i
  have hcs_eq : ((List.ofFn cs : List ℂ) : Multiset ℂ) = Q.roots := by
    rw [List.ofFn_get, hL_coe]
  have hcs_ne0 : ∀ i : Fin m, cs i ≠ 0 := fun i =>
    hroots_ne0 _ (by rw [← hcs_eq]; exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
  have hQ_fac : ∀ y : ℂ, Q.eval y = ∏ i : Fin m, ((y - cs i) / (-cs i)) := by
    have hsp : Q.Splits := IsAlgClosed.splits Q
    have hprod_eval : ∀ y : ℂ, Q.eval y = Q.leadingCoeff * ∏ i : Fin m, (y - cs i) := by
      intro y
      have hf := congr_arg (fun p : ℂ[X] => p.eval y) hsp.eq_prod_roots
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, ← hcs_eq] at hf
      have hmap : (((List.ofFn cs : List ℂ) : Multiset ℂ).map (fun r => X - C r)).map (fun p => p.eval y) =
          ((List.ofFn (fun i : Fin m => y - cs i) : List ℂ) : Multiset ℂ) := by
        rw [Multiset.map_map, Multiset.map_coe, List.map_ofFn]; congr 1; ext i; simp
      rw [hmap, Multiset.prod_coe, List.prod_ofFn] at hf
      exact hf
    have h0 := hprod_eval 0
    rw [hQ0] at h0
    simp only [zero_sub] at h0
    have hprod0_ne : ∏ i : Fin m, (-cs i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => neg_ne_zero.mpr (hcs_ne0 i)
    have hlc : Q.leadingCoeff = (∏ i : Fin m, (-cs i))⁻¹ := by
      apply mul_right_cancel₀ hprod0_ne; rw [inv_mul_cancel₀ hprod0_ne]; exact h0.symm
    intro y
    rw [hprod_eval y, hlc, ← div_eq_inv_mul, Finset.prod_div_distrib]
  -- Pointwise equality off the finite root set `S_bad := Finset.univ.image cs`!
  let F : ℂ → ℝ := fun y => ∑ i : Fin m, (Real.log ‖y - cs i‖ - Real.log ‖cs i‖)
  have hcodisc : (fun y => Real.log ‖Q.eval y‖) =ᶠ[codiscreteWithin (Metric.sphere z |s|)] F := by
    have hfin : (Set.range cs).Finite := Set.finite_range cs
    have hmem : (Set.range cs)ᶜ ∈ codiscreteWithin (Metric.sphere z |s|) :=
      finite_compl_mem_codiscreteWithin hfin
    filter_upwards [hmem] with y hy
    have hne_all : ∀ i : Fin m, y - cs i ≠ 0 := fun i h0 => hy ⟨i, (sub_eq_zero.mp h0).symm⟩
    rw [hQ_fac y, norm_prod, Real.log_prod (fun i _ => norm_ne_zero_iff.mpr
      (div_ne_zero (hne_all i) (neg_ne_zero.mpr (hcs_ne0 i))))]
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_div, norm_neg, Real.log_div (norm_ne_zero_iff.mpr (hne_all i)) (norm_ne_zero_iff.mpr (hcs_ne0 i))]
  have hint_term : ∀ i : Fin m, CircleIntegrable (fun y => Real.log ‖y - cs i‖ - Real.log ‖cs i‖) z s := fun i =>
    ((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm).sub
      (circleIntegrable_const _ _ _)
  have havg_F : Real.circleAverage F z s =
      (Q.roots.map (fun c => Real.log (max s ‖z - c‖) - Real.log ‖c‖)).sum := by
    dsimp [F]
    rw [Real.circleAverage_fun_sum (fun i _ => hint_term i)]
    have hterm_eq : ∀ i : Fin m,
        Real.circleAverage (fun y => Real.log ‖y - cs i‖ - Real.log ‖cs i‖) z s =
          Real.log (max s ‖z - cs i‖) - Real.log ‖cs i‖ := by
      intro i
      have h1 : CircleIntegrable (fun y => Real.log ‖y - cs i‖) z s :=
        (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
      have hsub_eq : (fun y => Real.log ‖y - cs i‖ - Real.log ‖cs i‖) =
          (fun y => Real.log ‖y - cs i‖) - (fun _ => Real.log ‖cs i‖) := rfl
      rw [hsub_eq, Real.circleAverage_sub h1 (circleIntegrable_const _ _ _), Real.circleAverage_const,
        circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hs.ne']
      congr 1
      simp only [Real.posLog_def, Pi.sup_apply, Pi.zero_apply]
      change Real.log s + max 0 (Real.log (s⁻¹ * ‖z - cs i‖)) = Real.log (max s ‖z - cs i‖)
      rcases le_or_gt ‖z - cs i‖ s with hle | hgt
      · rw [max_eq_left hle]
        have h1' : Real.log (s⁻¹ * ‖z - cs i‖) ≤ 0 := by
          rcases eq_or_lt_of_le (norm_nonneg (z - cs i)) with h0 | hpos
          · rw [← h0, mul_zero, Real.log_zero]
          · exact Real.log_nonpos (mul_nonneg (inv_nonneg.mpr hs.le) hpos.le)
              (by rw [inv_mul_le_iff₀ hs]; linarith)
        rw [max_eq_left h1', add_zero]
      · rw [max_eq_right hgt.le]
        have hpos : 0 < ‖z - cs i‖ := lt_trans hs hgt
        have h1' : 0 ≤ Real.log (s⁻¹ * ‖z - cs i‖) :=
          Real.log_nonneg (by rw [one_le_inv_mul₀ hs]; exact hgt.le)
        rw [max_eq_right h1', Real.log_mul (inv_ne_zero hs.ne') hpos.ne', Real.log_inv]
        ring
    simp_rw [hterm_eq]
    rw [← hcs_eq, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]; rfl
  have hsmul : Real.circleAverage (fun y => (((d - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖Q.eval y‖) z s =
      (((d - 1 : ℕ) : ℝ)⁻¹) * Real.circleAverage (fun y => Real.log ‖Q.eval y‖) z s := by
    simpa [smul_eq_mul] using Real.circleAverage_fun_smul (a := (((d - 1 : ℕ) : ℝ)⁻¹))
      (f := fun y => Real.log ‖Q.eval y‖) (c := z) (R := s)
  rw [show (fun y => (((d - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖P.derivative.eval y‖) =
      fun y => (((d - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖Q.eval y‖ from rfl,
    hsmul, Real.circleAverage_congr_codiscreteWithin hcodisc hs.ne', havg_F]
  rfl

/-- **Cauchy + Jensen Upper Bound for `P_d'` (Proposition 3.3 Step 2):**
    For any normalized degree-`d` polynomial `P` (`d ≥ 2`), `τ > 0`, `z ∈ ℂ`, `s > 0`, and
    `M ≥ sup_{‖w - z‖ ≤ 2 s} d⁻¹ logPos (‖P.eval w‖ / τ)`:
    `((d - 1 : ℕ) : ℝ)⁻¹ * ((criticalCopies P).map (fun c => Real.log (max s ‖z - c‖) - Real.log ‖c‖)).sum`
    `≤ ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) * M + ((d - 1 : ℕ) : ℝ)⁻¹ * Real.log (τ / s)`. -/
theorem prop_3_3_cauchy_jensen_upper {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {τ : ℝ} (hτ : 0 < τ) (z : ℂ) {s M : ℝ} (hs : 0 < s) (hM0 : 0 ≤ M)
    (hM : ∀ w ∈ Metric.closedBall z (2 * s), ((d : ℝ)⁻¹) * logPos (‖P.eval w‖ / τ) ≤ M) :
    (((d - 1 : ℕ) : ℝ)⁻¹) *
        ((criticalCopies P).map (fun c => Real.log (max s ‖z - c‖) - Real.log ‖c‖)).sum ≤
      ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) * M + (((d - 1 : ℕ) : ℝ)⁻¹) * Real.log (τ / s) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← deriv_shifted_jensen_eq hd hP z hs]
  -- On every `y` with `‖y - z‖ = s`, Cauchy's estimate on `ball y s ⊆ closedBall z (2 * s)` bounds `‖P'(y)‖`!
  have hP'_bd : ∀ y ∈ Metric.sphere z |s|,
      ‖P.derivative.eval y‖ ≤ (τ / s) * Real.exp ((d : ℝ) * M) := by
    intro y hy
    have hys : ‖y - z‖ = s := by simpa [Metric.mem_sphere, dist_eq_norm, abs_of_pos hs] using hy
    have hball_bd : ∀ w ∈ Metric.sphere y s, ‖P.eval w‖ ≤ τ * Real.exp ((d : ℝ) * M) := by
      intro w hw
      have hws : ‖w - y‖ = s := by simpa [Metric.mem_sphere, dist_eq_norm] using hw
      have hw_cb : w ∈ Metric.closedBall z (2 * s) := by
        rw [mem_closedBall, dist_eq_norm]
        calc ‖w - z‖ = ‖(w - y) + (y - z)‖ := by ring_nf
          _ ≤ ‖w - y‖ + ‖y - z‖ := norm_add_le _ _
          _ = 2 * s := by linarith
      have h1 := hM w hw_cb
      have hlog_le : logPos (‖P.eval w‖ / τ) ≤ (d : ℝ) * M := (inv_mul_le_iff₀ hd_pos).mp h1
      rcases eq_or_lt_of_le (norm_nonneg (P.eval w)) with h0 | hpos
      · rw [← h0]; positivity
      · have hlog : Real.log (‖P.eval w‖ / τ) ≤ (d : ℝ) * M := le_trans (le_max_right _ _) hlog_le
        have h2 := (div_le_iff₀ hτ).mp ((Real.log_le_iff_le_exp (div_pos hpos hτ)).mp hlog)
        linarith
    have hmaps : MapsTo P.eval (Metric.sphere y s) (Metric.closedBall 0 (τ * Real.exp ((d : ℝ) * M))) :=
      fun w hw => mem_closedBall_zero_iff.mpr (hball_bd w hw)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs
      (P.differentiable.diffContOnCl (s := Metric.ball y s)) hball_bd
    rw [(P.hasDerivAt y).deriv] at hcauchy
    have heq : τ * Real.exp ((d : ℝ) * M) / s = (τ / s) * Real.exp ((d : ℝ) * M) := by ring
    linarith
  -- Replace `log ‖P'.eval y‖` at the finitely many roots of `P'` by `d * M + log (τ / s)` via `codiscreteWithin`!
  let Btop : ℝ := (d : ℝ) * M + Real.log (τ / s)
  let G : ℂ → ℝ := fun y =>
    if P.derivative.eval y = 0 then Btop else Real.log ‖P.derivative.eval y‖
  have hQ_ne : P.derivative ≠ 0 := fun h0 => by
    have := congrArg (fun p : ℂ[X] => p.eval 0) h0; simp [hP.2.2] at this
  have hcodisc : (fun y => Real.log ‖P.derivative.eval y‖) =ᶠ[codiscreteWithin (Metric.sphere z |s|)] G := by
    have hfin : {y : ℂ | P.derivative.eval y = 0}.Finite :=
      (P.derivative.roots.toFinset.finite_toSet).subset (fun y hy =>
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hy))
    filter_upwards [finite_compl_mem_codiscreteWithin hfin] with y hy
    have hynz : P.derivative.eval y ≠ 0 := hy
    simp [G, hynz]
  have hint_log : CircleIntegrable (fun y => Real.log ‖P.derivative.eval y‖) z s :=
    ((P.derivative.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono
      (subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  have hint_G : CircleIntegrable G z s := by
    unfold CircleIntegrable at hint_log ⊢
    exact hint_log.congr_ae (ae_restrict_le_codiscreteWithin measurableSet_uIoc
      (codiscreteWithin_mono (by tauto) (circleMap_preimage_codiscrete hs.ne' hcodisc)))
  have havg_le : Real.circleAverage G z s ≤ Btop := by
    rw [← Real.circleAverage_const Btop z s]
    apply Real.circleAverage_mono hint_G (circleIntegrable_const Btop z s)
    intro y hy
    dsimp [G]
    split_ifs with h0
    · exact le_rfl
    · have hbd := hP'_bd y hy
      have hpos : 0 < ‖P.derivative.eval y‖ := norm_pos_iff.mpr h0
      have h1 := Real.log_le_log hpos hbd
      rw [Real.log_mul (div_pos hτ hs).ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      dsimp [Btop]; linarith
  have hsmul : Real.circleAverage (fun y => (((d - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖P.derivative.eval y‖) z s =
      (((d - 1 : ℕ) : ℝ)⁻¹) * Real.circleAverage (fun y => Real.log ‖P.derivative.eval y‖) z s := by
    simpa [smul_eq_mul] using Real.circleAverage_fun_smul (a := (((d - 1 : ℕ) : ℝ)⁻¹))
      (f := fun y => Real.log ‖P.derivative.eval y‖) (c := z) (R := s)
  rw [hsmul, Real.circleAverage_congr_codiscreteWithin hcodisc hs.ne']
  have hmul := mul_le_mul_of_nonneg_left havg_le (inv_nonneg.mpr hn_pos.le)
  have hrew : (((d - 1 : ℕ) : ℝ)⁻¹) * Btop =
      ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) * M + (((d - 1 : ℕ) : ℝ)⁻¹) * Real.log (τ / s) := by
    dsimp [Btop]; field_simp [hn_pos.ne']
  linarith

/-! ### Part 3: Full Proposition 3.3 (`prop:filled-lemniscate`, `g_d → H⁺` Locally Uniformly) -/

/-- **Continuous Arzelà–Ascoli Subsequence Extraction on `ℂ` for `1/2`-Hölder Functions:**
    Any sequence `g : ℕ → ℂ → ℝ` with `g k 0 = 0` and `|g k (z + h) - g k z| ≤ C * √‖h‖`
    has a subsequence converging locally uniformly on `ℂ` to a continuous limit `g_lim` obeying
    `g_lim 0 = 0` and `|g_lim (z + h) - g_lim z| ≤ C * √‖h‖`. -/
theorem holder_half_arzela_ascoli_subseq {C : ℝ} (hC : 0 ≤ C)
    (g : ℕ → ℂ → ℝ) (hg0 : ∀ k, g k 0 = 0)
    (hholder : ∀ k z h, |g k (z + h) - g k z| ≤ C * Real.sqrt ‖h‖) :
    ∃ (φ : ℕ → ℕ) (g_lim : ℂ → ℝ), StrictMono φ ∧
      Continuous g_lim ∧ g_lim 0 = 0 ∧
      (∀ z h, |g_lim (z + h) - g_lim z| ≤ C * Real.sqrt ‖h‖) ∧
      TendstoLocallyUniformly (fun k => g (φ k)) g_lim atTop := by
  -- Extract uniformly convergent subsequence on each closed ball `closedBall 0 (m + 1)` via `arzela_ascoli₁`!
  have hon_ball : ∀ (R : ℝ), 0 < R → ∀ (seq : ℕ → ℕ),
      ∃ (τ : ℕ → ℕ) (gR : ℂ → ℝ), StrictMono τ ∧
        TendstoUniformlyOn (fun k => g (seq (τ k))) gR atTop (Metric.closedBall 0 R) := by
    intro R hR seq
    have hK_comp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
    have : CompactSpace (Metric.closedBall (0 : ℂ) R) := isCompact_iff_compactSpace.mp hK_comp
    let G : ℕ → BoundedContinuousFunction (Metric.closedBall (0 : ℂ) R) ℝ := fun k =>
      BoundedContinuousFunction.mkOfCompact
        ⟨fun z => g (seq k) z.1, by
          rw [Metric.continuous_iff]
          intro z ε hε
          refine ⟨(ε / (C + 1)) ^ 2, by positivity, fun w hw => ?_⟩
          have h1 := hholder (seq k) z.1 (w.1 - z.1)
          rw [add_sub_cancel] at h1
          rw [Real.dist_eq]
          have hdw : ‖w.1 - z.1‖ < (ε / (C + 1)) ^ 2 := by simpa [Subtype.dist_eq, dist_eq_norm] using hw
          have hsq : Real.sqrt ‖w.1 - z.1‖ < ε / (C + 1) := by
            rw [Real.sqrt_lt' (by positivity)]; exact hdw
          have hmul : C * Real.sqrt ‖w.1 - z.1‖ ≤ C * (ε / (C + 1)) :=
            mul_le_mul_of_nonneg_left hsq.le hC
          have hle2 : C * (ε / (C + 1)) < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
          linarith⟩
    let A : Set (BoundedContinuousFunction (Metric.closedBall (0 : ℂ) R) ℝ) := Set.range G
    have hEqui : Equicontinuous (fun f : A => (f.1 : Metric.closedBall (0 : ℂ) R → ℝ)) := by
      simp_rw [Equicontinuous, Metric.equicontinuousAt_iff_pair]
      intro z ε hε
      refine ⟨Metric.ball z ((ε / (C + 1)) ^ 2 / 2), Metric.ball_mem_nhds z (by positivity), ?_⟩
      rintro x hx y hy ⟨f, hf⟩
      rcases hf with ⟨k, rfl⟩
      have h1 := hholder (seq k) y.1 (x.1 - y.1)
      rw [add_sub_cancel] at h1
      have hdx : ‖x.1 - z.1‖ < (ε / (C + 1)) ^ 2 / 2 := by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hx
      have hdy : ‖y.1 - z.1‖ < (ε / (C + 1)) ^ 2 / 2 := by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hy
      have hdxy : ‖x.1 - y.1‖ < (ε / (C + 1)) ^ 2 := by
        have htri : ‖x.1 - y.1‖ ≤ ‖x.1 - z.1‖ + ‖y.1 - z.1‖ := by
          calc ‖x.1 - y.1‖ = ‖(x.1 - z.1) - (y.1 - z.1)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith
      have hsq : Real.sqrt ‖x.1 - y.1‖ < ε / (C + 1) := by
        rw [Real.sqrt_lt' (by positivity)]; exact hdxy
      change |g (seq k) x.1 - g (seq k) y.1| < ε
      have : C * Real.sqrt ‖x.1 - y.1‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hsq.le hC
      have : C * (ε / (C + 1)) < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    have hInS : ∀ f ∈ A, ∀ z : Metric.closedBall (0 : ℂ) R,
        f z ∈ Set.Icc (-(C * Real.sqrt R)) (C * Real.sqrt R) := by
      rintro _ ⟨k, rfl⟩ z
      have h1 := hholder (seq k) 0 z.1
      rw [zero_add, hg0 (seq k), sub_zero] at h1
      have hzR : Real.sqrt ‖z.1‖ ≤ Real.sqrt R := Real.sqrt_le_sqrt (mem_closedBall_zero_iff.mp z.2)
      have hbd : |g (seq k) z.1| ≤ C * Real.sqrt R := h1.trans (mul_le_mul_of_nonneg_left hzR hC)
      exact abs_le.mp hbd
    have hComp : IsCompact (closure A) :=
      BoundedContinuousFunction.arzela_ascoli (Set.Icc (-(C * Real.sqrt R)) (C * Real.sqrt R)) isCompact_Icc A
        (fun f z hf => hInS f hf z) hEqui
    obtain ⟨g0, _, τ, hτ, hlim⟩ := hComp.tendsto_subseq (fun k => subset_closure (mem_range_self k))
    let gR : ℂ → ℝ := fun z => if hz : z ∈ Metric.closedBall (0 : ℂ) R then g0 ⟨z, hz⟩ else 0
    refine ⟨τ, gR, hτ, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    filter_upwards [Filter.eventually_ge_atTop N] with k hk z hz
    have hle := BoundedContinuousFunction.dist_coe_le_dist (f := G (τ k)) (g := g0) ⟨z, hz⟩
    rw [show gR z = g0 ⟨z, hz⟩ by dsimp [gR]; rw [dif_pos hz], dist_comm]
    exact lt_of_le_of_lt hle (hN k hk)
  -- Cantor diagonal over `closedBall 0 (m + 1)`!
  let tower : (m : ℕ) → {p : (ℕ → ℕ) × (ℂ → ℝ) // StrictMono p.1 ∧
      TendstoUniformlyOn (fun k => g (p.1 k)) p.2 atTop (Metric.closedBall 0 ((m : ℝ) + 1))} :=
    Nat.rec
      (let h := hon_ball 1 zero_lt_one id
       ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1, by simpa using h.choose_spec.choose_spec.2⟩)
      (fun m prev =>
        let h := hon_ball (((m + 1 : ℕ) : ℝ) + 1) (by positivity) prev.1.1
        ⟨(prev.1.1 ∘ h.choose, h.choose_spec.choose),
          prev.2.1.comp h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2⟩)
  have htower_sub : ∀ a b, a ≤ b → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ k, (tower b).1.1 k = (tower a).1.1 (τ k) := by
    intro a b hab
    induction hab with
    | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | @step m _ ih =>
      rcases ih with ⟨τ, hτ, heq⟩
      let h := hon_ball (((m + 1 : ℕ) : ℝ) + 1) (by positivity) (tower m).1.1
      refine ⟨τ ∘ h.choose, hτ.comp h.choose_spec.choose_spec.1, fun k => heq (h.choose k)⟩
  let φ : ℕ → ℕ := fun k => (tower k).1.1 k
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨τ, hτ, heq⟩ := htower_sub k (k + 1) (Nat.le_succ k)
    change (tower k).1.1 k < (tower (k + 1)).1.1 (k + 1)
    rw [heq (k + 1)]
    exact (tower k).2.1 (lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1)))
  have hdiag : ∀ m, TendstoUniformlyOn (fun k => g (φ k)) (tower m).1.2 atTop (Metric.closedBall 0 ((m : ℝ) + 1)) := by
    intro m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (tower m).2.2 ε hε)
    filter_upwards [Filter.eventually_ge_atTop (max m N)] with k hk z hz
    obtain ⟨τ, hτ, heq⟩ := htower_sub m k (le_trans (le_max_left m N) hk)
    change dist ((tower m).1.2 z) (g ((tower k).1.1 k) z) < ε
    rw [heq k]
    exact hN (τ k) (le_trans (le_trans (le_max_right m N) hk) (hτ.id_le k)) z hz
  let g_lim : ℂ → ℝ := fun z => (tower (Nat.ceil ‖z‖)).1.2 z
  have hg_lim_eq : ∀ (m : ℕ), ∀ z ∈ Metric.closedBall (0 : ℂ) ((m : ℝ) + 1), g_lim z = (tower m).1.2 z := by
    intro m z hz
    have hzm : z ∈ Metric.closedBall (0 : ℂ) ((Nat.ceil ‖z‖ : ℝ) + 1) := by
      rw [mem_closedBall_zero_iff]; linarith [Nat.le_ceil ‖z‖]
    exact tendsto_nhds_unique ((hdiag (Nat.ceil ‖z‖)).tendsto_at hzm) ((hdiag m).tendsto_at hz)
  have hloc : TendstoLocallyUniformly (fun k => g (φ k)) g_lim atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hKcomp
    obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
    let m : ℕ := Nat.ceil (max R 0)
    have hKm : K ⊆ Metric.closedBall (0 : ℂ) ((m : ℝ) + 1) :=
      hR.trans (closedBall_subset_closedBall (by
        have : max R 0 ≤ (m : ℝ) := Nat.le_ceil _; linarith [le_max_left R 0]))
    exact ((hdiag m).mono hKm).congr_right fun z hz => (hg_lim_eq m z (hKm hz)).symm
  have hg_lim_0 : g_lim 0 = 0 := by
    have ht := (tendstoLocallyUniformly_iff_forall_isCompact.mp hloc {(0 : ℂ)} isCompact_singleton).tendsto_at (mem_singleton (0 : ℂ))
    simp_rw [hg0] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hg_lim_holder : ∀ z h, |g_lim (z + h) - g_lim z| ≤ C * Real.sqrt ‖h‖ := fun z h => by
    have ht1 := (tendstoLocallyUniformly_iff_forall_isCompact.mp hloc {z + h} isCompact_singleton).tendsto_at (mem_singleton (z + h))
    have ht2 := (tendstoLocallyUniformly_iff_forall_isCompact.mp hloc {z} isCompact_singleton).tendsto_at (mem_singleton z)
    have htd : Tendsto (fun k => |g (φ k) (z + h) - g (φ k) z|) atTop (𝓝 |g_lim (z + h) - g_lim z|) :=
      (continuous_abs.tendsto _).comp (ht1.sub ht2)
    exact le_of_tendsto htd (Eventually.of_forall fun k => hholder (φ k) z h)
  have hg_lim_cont : Continuous g_lim := by
    rw [Metric.continuous_iff]
    intro z ε hε
    refine ⟨(ε / (C + 1)) ^ 2, by positivity, fun w hw => ?_⟩
    have h1 := hg_lim_holder z (w - z)
    rw [add_sub_cancel] at h1
    rw [Real.dist_eq]
    have hdw : ‖w - z‖ < (ε / (C + 1)) ^ 2 := by simpa [dist_eq_norm] using hw
    have hsq : Real.sqrt ‖w - z‖ < ε / (C + 1) := by rw [Real.sqrt_lt' (by positivity)]; exact hdw
    have : C * Real.sqrt ‖w - z‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hsq.le hC
    have : C * (ε / (C + 1)) < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  exact ⟨φ, g_lim, hφ_strict, hg_lim_cont, hg_lim_0, hg_lim_holder, hloc⟩

/-- **Proposition 3.3 Core (Montel Identification `g_lim = H` on `{g_lim > 0}`):**
    If `P_k` has degree `d_k → ∞`, `g_k(z) = d_k⁻¹ logPos (‖P_k(z)‖ / τ_k)` with `maxCritValue (P_k) < τ_k`,
    `g_k → g_lim` locally uniformly on `ℂ` with `g_lim(z) → ∞` as `‖z‖ → ∞`, `d_k τ_k = B > 0`, and on
    `U₊ := {z : 0 < g_lim z}` the log-derivatives `(d_k - 1)⁻¹ log ‖P_k'(z)‖` converge to a continuous
    function `H : ℂ → ℝ` (uniformly or pointwise on `U₊`), then `∀ z ∈ U₊, g_lim z = H z`! -/
theorem prop_3_3_eq_on_pos_set
    (d : ℕ → ℕ) (P : ℕ → ℂ[X]) (B : ℝ) (hB : 0 < B)
    (hd : ∀ k, 2 ≤ d k) (hd_inf : Tendsto (fun k => (d k : ℝ)) atTop atTop)
    (hP : ∀ k, IsNormalized (d k) (P k))
    (hcrit_lt : ∀ k, maxCritValue (P k) < B / (d k : ℝ))
    (g_lim H : ℂ → ℝ) (hg_lim_cont : Continuous g_lim) (hH_cont : ContinuousOn H {z : ℂ | 0 < g_lim z})
    (hglim : TendstoLocallyUniformly
      (fun k z => ((d k : ℝ)⁻¹) * logPos (‖(P k).eval z‖ / (B / (d k : ℝ)))) g_lim atTop)
    (hg_lim_inf : Tendsto g_lim (cocompact ℂ) atTop)
    (hH_lim : ∀ z : ℂ, 0 < g_lim z →
      Tendsto (fun k => (((d k - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖(P k).derivative.eval z‖) atTop (𝓝 (H z))) :
    ∀ z : ℂ, 0 < g_lim z → g_lim z = H z := by
  let U : Set ℂ := {z : ℂ | 0 < g_lim z}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg_lim_cont
  -- Helper: on any closed ball `closedBall z₀ r ⊆ U`, Montel extracts `u_lim` holomorphic on `ball z₀ r`
  -- with `‖u_lim z‖ = exp(-g_lim z)` and `-deriv u_seq / u_seq = P' / (d P) → -deriv u_lim / u_lim`!
  have hex_montel_ball : ∀ z₀ ∈ U, ∀ r > 0, Metric.closedBall z₀ r ⊆ U →
      ∃ (N : ℕ) (φ : ℕ → ℕ) (u_seq : ℕ → ℂ → ℂ) (u_lim : ℂ → ℂ),
        StrictMono φ ∧
        (∀ m, DifferentiableOn ℂ (u_seq m) (Metric.ball z₀ r)) ∧
        DifferentiableOn ℂ u_lim (Metric.ball z₀ r) ∧
        (∀ m, ∀ z ∈ Metric.ball z₀ r, (P (N + m)).eval z ≠ 0 ∧
          0 < ((d (N + m) : ℝ)⁻¹) * logPos (‖(P (N + m)).eval z‖ / (B / (d (N + m) : ℝ))) ∧
          -deriv (u_seq m) z / u_seq m z = (P (N + m)).derivative.eval z / ((d (N + m) : ℂ) * (P (N + m)).eval z)) ∧
        (∀ z ∈ Metric.ball z₀ r, ‖u_lim z‖ = Real.exp (-g_lim z)) ∧
        TendstoLocallyUniformlyOn (fun m => u_seq (φ m)) u_lim atTop (Metric.ball z₀ r) := by
    intro z₀ hz₀ r hr hcbU
    obtain ⟨w_min, hw_min, hmin⟩ := (isCompact_closedBall z₀ r).exists_isMinOn
      (nonempty_closedBall.mpr hr.le) hg_lim_cont.continuousOn
    have hmin_pos : 0 < g_lim w_min := hcbU hw_min
    have hunif := tendstoLocallyUniformly_iff_forall_isCompact.mp hglim (Metric.closedBall z₀ r)
      (isCompact_closedBall z₀ r)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hunif (g_lim w_min / 2) (half_pos hmin_pos))
    have hgk_pos : ∀ k ≥ N, ∀ z ∈ Metric.closedBall z₀ r,
        g_lim w_min / 2 < ((d k : ℝ)⁻¹) * logPos (‖(P k).eval z‖ / (B / (d k : ℝ))) := fun k hk z hz => by
      have h1 : |g_lim z - ((d k : ℝ)⁻¹) * logPos (‖(P k).eval z‖ / (B / (d k : ℝ)))| < g_lim w_min / 2 := by
        simpa [Real.dist_eq] using hN k hk z hz
      have h2 : g_lim w_min ≤ g_lim z := hmin hz
      linarith [(abs_lt.mp h1).2]
    have hPk_nz : ∀ k ≥ N, ∀ z ∈ Metric.closedBall z₀ r, (P k).eval z ≠ 0 := fun k hk z hz h0 => by
      have h1 := hgk_pos k hk z hz
      simp [h0, logPos] at h1; linarith
    have hex_u : ∀ k ≥ N, ∃ u : ℂ → ℂ,
        DifferentiableOn ℂ u (Metric.ball z₀ r) ∧
        (∀ z ∈ Metric.ball z₀ r, ‖u z‖ = Real.exp (-(((d k : ℝ)⁻¹) * logPos (‖(P k).eval z‖ / (B / (d k : ℝ)))))) ∧
        (∀ z ∈ Metric.ball z₀ r, -deriv u z / u z = (P k).derivative.eval z / ((d k : ℂ) * (P k).eval z)) := by
      intro k hk
      have hball_nh : HasNoHoles (Metric.ball z₀ r) := by
        refine ⟨isOpen_ball, ⟨⟨z₀, mem_ball_self hr⟩, (convex_ball z₀ r).isPreconnected⟩,
          fun W hWopen hWconn hWbdd hWfront => ?_⟩
        intro w hwW
        have hsub_r : ∀ y ∈ frontier W, ‖y - z₀‖ < r := fun y hy => by
          simpa [mem_ball, dist_eq_norm] using hWfront hy
        have hfront_comp : IsCompact (frontier W) :=
          (Metric.isCompact_of_isClosed_isBounded isClosed_closure hWbdd.closure).of_isClosed_subset
            isClosed_frontier frontier_subset_closure
        have hfront_ne : (frontier W).Nonempty := by
          by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
          have hWclosed : IsClosed W := closure_subset_iff_isClosed.mp fun x hx => by
            by_contra hxW
            have hfr : x ∈ frontier W := ⟨hx, fun hxint => hxW (interior_subset hxint)⟩
            rw [hempty] at hfr; exact hfr
          have hWuniv : W = univ :=
            (isClopen_iff.mp ⟨hWclosed, hWopen⟩).resolve_left hWconn.nonempty.ne_empty
          obtain ⟨R, hR⟩ := hWbdd.subset_closedBall (0 : ℂ)
          have hRnn : 0 ≤ R := by rcases hWconn.nonempty with ⟨y, hy⟩; exact le_trans (norm_nonneg y) (mem_closedBall_zero_iff.mp (hR hy))
          have := mem_closedBall_zero_iff.mp (hR (by rw [hWuniv]; exact mem_univ ((R + 1 : ℝ) : ℂ)))
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this; linarith
        obtain ⟨yM, hyM, hyM_max⟩ := hfront_comp.exists_isMaxOn hfront_ne
          (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
        have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hWbdd
          ((differentiable_id.sub (differentiable_const z₀)).diffContOnCl (s := W))
          (C := ‖yM - z₀‖) (fun y hy => hyM_max hy) (subset_closure hwW)
        exact mem_ball.mpr (lt_of_le_of_lt (by simpa [dist_eq_norm] using hmax) (hsub_r yM hyM))
      have hd_cne : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hd k; omega)
      have hd_rpos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd k; omega)
      have hlogd_diff : DifferentiableOn ℂ (fun z => (P k).derivative.eval z / ((d k : ℂ) * (P k).eval z))
          (Metric.ball z₀ r) :=
        (P k).derivative.differentiable.differentiableOn.div
          ((differentiableOn_const _).mul (P k).differentiable.differentiableOn)
          (fun z hz => mul_ne_zero hd_cne (hPk_nz k hk z (ball_subset_closedBall hz)))
      obtain ⟨L₀, hL₀_deriv⟩ := exists_primitive_of_hasNoHoles hball_nh hlogd_diff
      have hL₀_diff : DifferentiableOn ℂ L₀ (Metric.ball z₀ r) :=
        fun z hz => (hL₀_deriv z hz).differentiableAt.differentiableWithinAt
      let c₀ : ℂ := ((Real.log (‖(P k).eval z₀‖ / (B / (d k : ℝ))) / (d k : ℝ) : ℝ) : ℂ) - L₀ z₀
      let L : ℂ → ℂ := fun z => L₀ z + c₀
      let u : ℂ → ℂ := fun z => Complex.exp (-L z)
      have hL_diff : DifferentiableOn ℂ L (Metric.ball z₀ r) := hL₀_diff.add (differentiableOn_const c₀)
      have hL_deriv : ∀ z ∈ Metric.ball z₀ r, deriv L z = (P k).derivative.eval z / ((d k : ℂ) * (P k).eval z) :=
        fun z hz => by
          have h1 := ((hL₀_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.add_const c₀).deriv
          change deriv L z = _
          rw [show deriv L z = deriv L₀ z from h1, (hL₀_deriv z hz).deriv]
      have hconst_prod : ∀ z ∈ Metric.ball z₀ r,
          (P k).eval z * Complex.exp (-(d k : ℂ) * L z) = (P k).eval z₀ * Complex.exp (-(d k : ℂ) * L z₀) := by
        let q : ℂ → ℂ := fun z => (P k).eval z * Complex.exp (-(d k : ℂ) * L z)
        have hq_diff : DifferentiableOn ℂ q (Metric.ball z₀ r) :=
          (P k).differentiable.differentiableOn.mul
            (Complex.differentiable_exp.differentiableOn.comp
              ((differentiableOn_const _).mul hL_diff) (mapsTo_univ _ _))
        have hq'_zero : ∀ z ∈ Metric.ball z₀ r, deriv q z = 0 := fun z hz => by
          have hPd := (P k).hasDerivAt z
          have hLd := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
          have hexp_d : HasDerivAt (fun w => Complex.exp (-(d k : ℂ) * L w))
              (Complex.exp (-(d k : ℂ) * L z) * (-(d k : ℂ) * deriv L z)) z :=
            (Complex.hasDerivAt_exp _).comp z (hLd.const_mul (-(d k : ℂ)))
          have hm : HasDerivAt q
              ((P k).derivative.eval z * Complex.exp (-(d k : ℂ) * L z) +
                (P k).eval z * (Complex.exp (-(d k : ℂ) * L z) * (-(d k : ℂ) * deriv L z))) z :=
            hPd.mul hexp_d
          rw [hm.deriv, hL_deriv z hz]
          have hPnz := hPk_nz k hk z (ball_subset_closedBall hz)
          field_simp [hd_cne, hPnz]; ring
        intro z hz
        have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z₀ + (t : ℂ) * (z - z₀) ∈ Metric.ball z₀ r := fun t ht => by
          rw [Set.uIcc_of_le zero_le_one] at ht
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1]
          have hz_lt : ‖z - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
          nlinarith [norm_nonneg (z - z₀), ht.2]
        have hline_d : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => q (z₀ + (s : ℂ) * (z - z₀))) 0 t := fun t ht => by
          have h1 := (hq_diff.differentiableAt (isOpen_ball.mem_nhds (hseg t ht))).hasDerivAt
          rw [hq'_zero _ (hseg t ht)] at h1
          have hlin : HasDerivAt (fun x : ℂ => z₀ + x * (z - z₀)) (z - z₀) (t : ℂ) := by
            simpa using ((hasDerivAt_id' (t : ℂ)).mul_const (z - z₀)).const_add z₀
          simpa [Function.comp_def, zero_mul] using (h1.comp (t : ℂ) hlin).comp_ofReal
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hline_d intervalIntegrable_const
        simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, add_sub_cancel,
          Complex.ofReal_zero, zero_mul, add_zero] at hftc
        exact sub_eq_zero.mp hftc.symm
      refine ⟨u, Complex.differentiable_exp.differentiableOn.comp hL_diff.neg (mapsTo_univ _ _), ?_, ?_⟩
      · intro z hz
        have h1 := congrArg norm (hconst_prod z hz)
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp] at h1
        have hre_d : ∀ w : ℂ, (-(d k : ℂ) * L w).re = -(d k : ℝ) * (L w).re := fun w => by simp [Complex.mul_re]
        rw [hre_d z, hre_d z₀] at h1
        have hLz0_re : (L z₀).re = Real.log (‖(P k).eval z₀‖ / (B / (d k : ℝ))) / (d k : ℝ) := by simp [L, c₀]
        have hPz0_pos : 0 < ‖(P k).eval z₀‖ := norm_pos_iff.mpr (hPk_nz k hk z₀ (mem_closedBall_self hr.le))
        have hPz_pos : 0 < ‖(P k).eval z‖ := norm_pos_iff.mpr (hPk_nz k hk z (ball_subset_closedBall hz))
        have hBd_pos : 0 < B / (d k : ℝ) := div_pos hB hd_rpos
        have hexp_z0 : Real.exp (-(d k : ℝ) * (L z₀).re) = (B / (d k : ℝ)) / ‖(P k).eval z₀‖ := by
          rw [hLz0_re, neg_mul, mul_div_cancel₀ _ hd_rpos.ne', Real.exp_neg,
            Real.exp_log (div_pos hPz0_pos hBd_pos), inv_div]
        rw [hexp_z0, mul_div_cancel₀ _ hPz0_pos.ne'] at h1
        have hgk_eq : ((d k : ℝ)⁻¹) * logPos (‖(P k).eval z‖ / (B / (d k : ℝ))) = (L z).re := by
          have hpos_lp := hgk_pos k hk z (ball_subset_closedBall hz)
          have hlog_pos : 0 < Real.log (‖(P k).eval z‖ / (B / (d k : ℝ))) := by
            by_contra hle; push_neg at hle
            rw [show logPos _ = 0 from max_eq_left hle, mul_zero] at hpos_lp; linarith
          rw [show logPos _ = Real.log (‖(P k).eval z‖ / (B / (d k : ℝ))) from max_eq_right hlog_pos.le]
          have hlog_h1 := congrArg Real.log h1
          rw [Real.log_mul hPz_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_h1
          rw [Real.log_div hPz_pos.ne' hBd_pos.ne']
          field_simp [hd_rpos.ne']; linarith
        dsimp [u]; rw [Complex.norm_exp, Complex.neg_re, hgk_eq]
      · intro z hz
        have hLd := (hL_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
        have hud : HasDerivAt u (Complex.exp (-L z) * (-deriv L z)) z :=
          (Complex.hasDerivAt_exp (-L z)).comp z hLd.neg
        rw [hud.deriv, hL_deriv z hz]
        dsimp [u]; field_simp [Complex.exp_ne_zero _]
    let u_seq : ℕ → ℂ → ℂ := fun m => (hex_u (N + m) (Nat.le_add_right N m)).choose
    have hu_spec : ∀ m, DifferentiableOn ℂ (u_seq m) (Metric.ball z₀ r) ∧
        (∀ z ∈ Metric.ball z₀ r, ‖u_seq m z‖ = Real.exp (-(((d (N + m) : ℝ)⁻¹) *
          logPos (‖(P (N + m)).eval z‖ / (B / (d (N + m) : ℝ)))))) ∧
        (∀ z ∈ Metric.ball z₀ r, -deriv (u_seq m) z / u_seq m z =
          (P (N + m)).derivative.eval z / ((d (N + m) : ℂ) * (P (N + m)).eval z)) :=
      fun m => (hex_u (N + m) (Nat.le_add_right N m)).choose_spec
    have hu_bd : ∀ m, ∀ z ∈ Metric.ball z₀ r, ‖u_seq m z‖ ≤ 1 := fun m z hz => by
      rw [(hu_spec m).2.1 z hz]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (le_max_left _ _)))
    obtain ⟨φ, u_lim, hφ_mono, hu_lim_diff, _, hu_lim_lim⟩ :=
      montel_subseq isOpen_ball zero_le_one u_seq (fun m => (hu_spec m).1) hu_bd
    have hu_lim_norm : ∀ z ∈ Metric.ball z₀ r, ‖u_lim z‖ = Real.exp (-g_lim z) := fun z hz => by
      have ht1 : Tendsto (fun m => ‖u_seq (φ m) z‖) atTop (𝓝 ‖u_lim z‖) :=
        (continuous_norm.tendsto _).comp (hu_lim_lim.tendsto_at hz)
      have hidx : StrictMono (fun m => N + φ m) := fun a b hab => Nat.add_lt_add_left (hφ_mono hab) N
      have ht2 : Tendsto (fun m => ‖u_seq (φ m) z‖) atTop (𝓝 (Real.exp (-g_lim z))) := by
        have hglim_z := (tendstoLocallyUniformly_iff_forall_isCompact.mp hglim {z} isCompact_singleton).tendsto_at (mem_singleton z)
        have h1 := ((Real.continuous_exp.comp continuous_neg).tendsto (g_lim z)).comp
          (hglim_z.comp hidx.tendsto_atTop)
        exact h1.congr (fun m => ((hu_spec (φ m)).2.1 z hz).symm)
      exact tendsto_nhds_unique ht1 ht2
    exact ⟨N, φ, u_seq, u_lim, hφ_mono, fun m => (hu_spec m).1, hu_lim_diff,
      fun m z hz => ⟨hPk_nz (N + m) (Nat.le_add_right N m) z (ball_subset_closedBall hz),
        lt_trans (half_pos hmin_pos) (hgk_pos (N + m) (Nat.le_add_right N m) z (ball_subset_closedBall hz)),
        (hu_spec m).2.2 z hz⟩,
      hu_lim_norm, hu_lim_lim⟩
  -- Local constancy of `g_lim` propagates across any ball `closedBall w₀ r ⊆ U` (via Open Mapping + Identity Theorem on `u_lim`)!
  have hlocal_const_prop : ∀ {w₀ : ℂ} {r : ℝ}, 0 < r → Metric.closedBall w₀ r ⊆ U →
      ∀ {V : Set ℂ}, IsOpen V → V.Nonempty → V ⊆ Metric.ball w₀ r →
      (∀ w ∈ V, g_lim w = g_lim w₀) → ∀ w ∈ Metric.ball w₀ r, g_lim w = g_lim w₀ := by
    intro w₀ r hr hcbU V hVopen hVne hVB hVeq
    obtain ⟨_, _, _, u_lim, _, _, hu_lim_diff, _, hu_lim_norm, _⟩ :=
      hex_montel_ball w₀ (hcbU (mem_closedBall_self hr.le)) r hr hcbU
    rcases hVne with ⟨v₀, hv₀V⟩
    -- On `ball w₀ r`, if `u_lim` is nonconstant then `u_lim '' V` is open, contradicting `‖u_lim‖` constant on `V`!
    have hu_lim_const : ∀ w ∈ Metric.ball w₀ r, u_lim w = u_lim w₀ := by
      rcases (hu_lim_diff.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball w₀ r).isPreconnected with ⟨c, hc⟩ | hopen_fn
      · intro w hw; exact (hc w hw).trans (hc w₀ (mem_ball_self hr)).symm
      · exfalso
        have hopenV : IsOpen (u_lim '' V) := hopen_fn V hVB hVopen
        obtain ⟨ε, hε, hballV⟩ := Metric.mem_nhds_iff.mp (hopenV.mem_nhds ⟨v₀, hv₀V, rfl⟩)
        have hnorm_v0 : ‖u_lim v₀‖ = Real.exp (-g_lim w₀) := by rw [hu_lim_norm v₀ (hVB hv₀V), hVeq v₀ hv₀V]
        have hu_pos : 0 < ‖u_lim v₀‖ := by rw [hnorm_v0]; exact Real.exp_pos _
        let y : ℂ := ((1 + ε / (2 * ‖u_lim v₀‖) : ℝ) : ℂ) * u_lim v₀
        have hy_in : y ∈ Metric.ball (u_lim v₀) ε := by
          rw [mem_ball, dist_eq_norm, show y - u_lim v₀ = ((ε / (2 * ‖u_lim v₀‖) : ℝ) : ℂ) * u_lim v₀ by dsimp [y]; push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have : ε / (2 * ‖u_lim v₀‖) * ‖u_lim v₀‖ = ε / 2 := by field_simp [hu_pos.ne']
          linarith
        obtain ⟨v₁, hv₁V, huv₁⟩ := hballV hy_in
        have hnorm_v1 : ‖u_lim v₁‖ = ‖u_lim v₀‖ := by
          rw [hu_lim_norm v₁ (hVB hv₁V), hVeq v₁ hv₁V, ← hnorm_v0]
        have hnorm_y : ‖y‖ = ‖u_lim v₀‖ + ε / 2 := by
          dsimp [y]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          field_simp [hu_pos.ne']
        linarith [huv₁.symm ▸ hnorm_y]
    intro w hw
    have h1 := congrArg norm (hu_lim_const w hw)
    rw [hu_lim_norm w hw, hu_lim_norm w₀ (mem_ball_self hr)] at h1
    exact neg_inj.mp (Real.exp_injective h1)
  -- Therefore `g_lim` is NOT locally constant at ANY point `z₀ ∈ U`!
  have hnot_loc_const : ∀ z₀ ∈ U, ∀ r > 0, Metric.closedBall z₀ r ⊆ U →
      ∃ z₁ ∈ Metric.ball z₀ r, g_lim z₁ ≠ g_lim z₀ := by
    intro z₀ hz₀ r hr hcbU
    by_contra hall
    push Not at hall
    let C : Set ℂ := connectedComponentIn U z₀
    have hC_open : IsOpen C := hU_open.connectedComponentIn
    have hC_sub : C ⊆ U := connectedComponentIn_subset U z₀
    have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
    let A_const : Set ℂ := {w ∈ C | ∃ ε > 0, Metric.ball w ε ⊆ C ∧ ∀ u ∈ Metric.ball w ε, g_lim u = g_lim z₀}
    have hA_open : IsOpen A_const := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨_, ε, hε, hballC, hgeq⟩
      filter_upwards [Metric.ball_mem_nhds w hε] with u hu
      have hdu : dist u w < ε := Metric.mem_ball.mp hu
      refine ⟨hballC hu, ε - dist u w, sub_pos.mpr hdu,
        fun v hv => hballC (by rw [mem_ball] at hv ⊢; linarith [dist_triangle v u w]),
        fun v hv => hgeq v (by
          rw [mem_ball] at hv ⊢; linarith [dist_triangle v u w])⟩
    have hA_closed_in : IsOpen (C \ A_const) := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hwC, hw_notA⟩
      obtain ⟨δ, hδ, hballC⟩ := Metric.mem_nhds_iff.mp (hC_open.mem_nhds hwC)
      filter_upwards [Metric.ball_mem_nhds w (half_pos hδ)] with u hu
      refine ⟨hballC (Metric.ball_subset_ball (half_lt_self hδ).le hu), fun huA => hw_notA ?_⟩
      rcases huA with ⟨_, ε, hε, _, hgeq⟩
      have hcb_w : Metric.closedBall w (δ / 2) ⊆ U :=
        ((closedBall_subset_ball (half_lt_self hδ)).trans hballC).trans hC_sub
      -- `V := ball w (δ / 2) ∩ ball u ε` is open, nonempty (contains `u`), contained in `ball w (δ / 2)`,
      -- and `g_lim` equals `g_lim z₀` on `V`!
      have hgu : g_lim u = g_lim z₀ := hgeq u (mem_ball_self hε)
      -- First show `g_lim w = g_lim z₀` using `hlocal_const_prop` on `ball w (δ / 2)` (Wait: `hlocal_const_prop` uses `g_lim w`,
      -- so we instead apply `hlocal_const_prop` to `g_lim u`? Even better: `g_lim` is constant on `V` → `u_lim` is constant on `ball w (δ / 2)`
      -- → `g_lim w = g_lim u = g_lim z₀`!).
      obtain ⟨_, _, _, u_lim, _, _, hu_lim_diff, _, hu_lim_norm, _⟩ :=
        hex_montel_ball w (hC_sub hwC) (δ / 2) (half_pos hδ) hcb_w
      have hu_lim_const : ∀ v ∈ Metric.ball w (δ / 2), u_lim v = u_lim u := by
        rcases (hu_lim_diff.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball w (δ / 2)).isPreconnected with ⟨c, hc⟩ | hopen_fn
        · intro v hv; exact (hc v hv).trans (hc u hu).symm
        · exfalso
          let V := Metric.ball w (δ / 2) ∩ Metric.ball u ε
          have hopenV : IsOpen (u_lim '' V) := hopen_fn V inter_subset_left (isOpen_ball.inter isOpen_ball)
          have huV : u ∈ V := ⟨hu, mem_ball_self hε⟩
          obtain ⟨η, hη, hballV⟩ := Metric.mem_nhds_iff.mp (hopenV.mem_nhds ⟨u, huV, rfl⟩)
          have hnu : ‖u_lim u‖ = Real.exp (-g_lim z₀) := by rw [hu_lim_norm u hu, hgu]
          have hnu_pos : 0 < ‖u_lim u‖ := by rw [hnu]; exact Real.exp_pos _
          let y : ℂ := ((1 + η / (2 * ‖u_lim u‖) : ℝ) : ℂ) * u_lim u
          have hy_in : y ∈ Metric.ball (u_lim u) η := by
            rw [mem_ball, dist_eq_norm, show y - u_lim u = ((η / (2 * ‖u_lim u‖) : ℝ) : ℂ) * u_lim u by dsimp [y]; push_cast; ring,
              norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            have : η / (2 * ‖u_lim u‖) * ‖u_lim u‖ = η / 2 := by field_simp [hnu_pos.ne']
            linarith
          obtain ⟨v₁, hv₁V, huv₁⟩ := hballV hy_in
          have hnv1 : ‖u_lim v₁‖ = ‖u_lim u‖ := by rw [hu_lim_norm v₁ hv₁V.1, hgeq v₁ hv₁V.2, ← hnu]
          have hny : ‖y‖ = ‖u_lim u‖ + η / 2 := by
            dsimp [y]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            field_simp [hnu_pos.ne']
          linarith [huv₁.symm ▸ hny]
      refine ⟨hwC, δ / 2, half_pos hδ, (Metric.ball_subset_ball (half_lt_self hδ).le).trans hballC, fun v hv => ?_⟩
      have h1 := congrArg norm (hu_lim_const v hv)
      rw [hu_lim_norm v hv, hu_lim_norm u hu, hgu] at h1
      exact neg_inj.mp (Real.exp_injective h1)
    -- Since `z₀ ∈ A_const` and `C` is connected, `C ⊆ A_const`, so `g_lim ≡ g_lim z₀ > 0` on ALL of `C`!
    have hz₀A : z₀ ∈ A_const := by
      have hballC : Metric.ball z₀ r ⊆ C :=
        (convex_ball z₀ r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr)
          (ball_subset_closedBall.trans hcbU)
      exact ⟨mem_connectedComponentIn hz₀, r, hr, hballC, hall⟩
    have hC_const : ∀ w ∈ C, g_lim w = g_lim z₀ := by
      intro w hwC
      by_contra hne
      have hw_notA : w ∉ A_const := fun ⟨_, ε, hε, _, hgeq⟩ => hne (hgeq w (mem_ball_self hε))
      have hcov : C ⊆ A_const ∪ (C \ A_const) := fun v hv => by
        by_cases h : v ∈ A_const <;> simp [hv, h]
      obtain ⟨v, _, hvA, _, hvnotA⟩ := hC_conn A_const (C \ A_const) hA_open hA_closed_in hcov
        ⟨z₀, mem_connectedComponentIn hz₀, hz₀A⟩ ⟨w, hwC, hwC, hw_notA⟩
      exact hvnotA hvA
    -- Contradiction: `C` is either unbounded (contradicting `g_lim → ∞` at `∞`) or bounded (contradicting `g_lim = 0` on `frontier C`)!
    by_cases hCbdd : Bornology.IsBounded C
    · have hfront_ne : (frontier C).Nonempty := by
        by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hCclosed : IsClosed C := closure_subset_iff_isClosed.mp fun x hx => by
          by_contra hxC
          have hfr : x ∈ frontier C := ⟨hx, fun hxint => hxC (interior_subset hxint)⟩
          rw [hempty] at hfr; exact hfr
        have hCuniv : C = univ :=
          (isClopen_iff.mp ⟨hCclosed, hC_open⟩).resolve_left (Set.Nonempty.ne_empty ⟨z₀, mem_connectedComponentIn hz₀⟩)
        obtain ⟨R, hR⟩ := hCbdd.subset_closedBall (0 : ℂ)
        have hRnn : 0 ≤ R := le_trans (norm_nonneg z₀) (mem_closedBall_zero_iff.mp (hR (mem_connectedComponentIn hz₀)))
        have := mem_closedBall_zero_iff.mp (hR (by rw [hCuniv]; exact mem_univ ((R + 1 : ℝ) : ℂ)))
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at this; linarith
      rcases hfront_ne with ⟨w, hw⟩
      have hw_not_C : w ∉ C := by rw [frontier, hC_open.interior_eq] at hw; exact hw.2
      have hgw_eq : g_lim w = g_lim z₀ := by
        by_contra hne
        obtain ⟨δ, hδ, hball_g⟩ := Metric.continuousAt_iff.mp (hg_lim_cont.continuousAt (x := w))
          (|g_lim w - g_lim z₀| / 2) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hne)))
        obtain ⟨u, huC, hudist⟩ := Metric.mem_closure_iff.mp hw.1 δ hδ
        have h1 : |g_lim u - g_lim w| < |g_lim w - g_lim z₀| / 2 := by
          simpa [Real.dist_eq] using hball_g (by rw [dist_comm]; exact hudist)
        rw [hC_const u huC, abs_sub_comm] at h1
        linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]
      have hwU : w ∈ U := by change 0 < g_lim w; rw [hgw_eq]; exact hz₀
      have hins_conn : IsPreconnected (insert w C) :=
        hC_conn.subset_closure (subset_insert w C) (fun u hu => by
          rcases hu with rfl | huC; exact hw.1; exact subset_closure huC)
      have hins_sub : insert w C ⊆ U := insert_subset hwU hC_sub
      exact hw_not_C (hins_conn.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hz₀)) hins_sub (mem_insert w C))
    · -- Unbounded `C` contradicts `hg_lim_inf`!
      have hev := hg_lim_inf.eventually (Filter.eventually_gt_atTop (g_lim z₀))
      rw [Filter.Eventually, mem_cocompact_complex_iff] at hev
      rcases hev with ⟨R, hR⟩
      have hex_out : ∃ w ∈ C, R < ‖w‖ := by
        by_contra hall_le; push Not at hall_le
        exact hCbdd ((isBounded_closedBall (x := (0 : ℂ)) (r := max R 0)).subset fun w hw =>
          mem_closedBall_zero_iff.mpr ((hall_le w hw).trans (le_max_left R 0)))
      rcases hex_out with ⟨w, hwC, hwR⟩
      have hgt : g_lim z₀ < g_lim w := hR w hwR
      rw [hC_const w hwC] at hgt
      exact lt_irrefl _ hgt
  -- Finish: for EVERY `z ∈ U`, pick `closedBall z r ⊆ U`, get `z₁` with `g_lim z₁ ≠ g_lim z`, and apply `hex_montel_ball`!
  intro z hzU
  obtain ⟨r₀, hr₀, hballU⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hzU)
  let r : ℝ := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hcbU : Metric.closedBall z r ⊆ U := (closedBall_subset_ball (half_lt_self hr₀)).trans hballU
  have hnc_g := hnot_loc_const z hzU r hr hcbU
  obtain ⟨N, φ, u_seq, u_lim, hφ_mono, hu_diff, hu_lim_diff, hu_spec, hu_lim_norm, hu_lim_lim⟩ :=
    hex_montel_ball z hzU r hr hcbU
  have hdu_lim_not_zero : ¬ ∀ w ∈ Metric.ball z r, deriv u_lim w = 0 := by
    intro hall
    rcases hnc_g with ⟨z₁, hz₁, hne_g⟩
    have hseg : ∀ t ∈ Set.uIcc (0 : ℝ) 1, z + (t : ℂ) * (z₁ - z) ∈ Metric.ball z r := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hlt : ‖z₁ - z‖ < r := by simpa [mem_ball, dist_eq_norm] using hz₁
      nlinarith [norm_nonneg (z₁ - z), ht.2]
    have hline : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => u_lim (z + (s : ℂ) * (z₁ - z))) 0 t := fun t ht => by
      have h1 := (hu_lim_diff.differentiableAt (isOpen_ball.mem_nhds (hseg t ht))).hasDerivAt
      rw [hall _ (hseg t ht)] at h1
      have hlin : HasDerivAt (fun x : ℂ => z + x * (z₁ - z)) (z₁ - z) (t : ℂ) := by
        simpa using ((hasDerivAt_id' (t : ℂ)).mul_const (z₁ - z)).const_add z
      simpa [Function.comp_def, zero_mul] using (h1.comp (t : ℂ) hlin).comp_ofReal
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hline intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, add_sub_cancel,
      Complex.ofReal_zero, zero_mul, add_zero] at hftc
    have heq_norm := congrArg norm (sub_eq_zero.mp hftc.symm)
    rw [hu_lim_norm z₁ hz₁, hu_lim_norm z (mem_ball_self hr)] at heq_norm
    exact hne_g (neg_inj.mp (Real.exp_injective heq_norm))
  have heq_on_nz : ∀ w ∈ Metric.ball z r, deriv u_lim w ≠ 0 → g_lim w = H w := by
    intro w hw hdu_ne
    have hu_ne : u_lim w ≠ 0 := norm_pos_iff.mp (by rw [hu_lim_norm w hw]; exact Real.exp_pos _)
    have hidx : StrictMono (fun m => N + φ m) := fun a b hab => Nat.add_lt_add_left (hφ_mono hab) N
    have hderiv_lim : Tendsto (fun m => -deriv (u_seq (φ m)) w / u_seq (φ m) w) atTop
        (𝓝 (-deriv u_lim w / u_lim w)) :=
      ((hu_lim_lim.deriv (Eventually.of_forall fun m => hu_diff (φ m)) isOpen_ball).tendsto_at hw).neg.div
        (hu_lim_lim.tendsto_at hw) hu_ne
    have hratio_ne : -deriv u_lim w / u_lim w ≠ 0 := div_ne_zero (neg_ne_zero.mpr hdu_ne) hu_ne
    have hd1 : Tendsto (fun m => ((d (N + φ m) - 1 : ℕ) : ℝ)) atTop atTop := by
      have hsub : Tendsto (fun m => (d (N + φ m) : ℝ) - 1) atTop atTop :=
        (hd_inf.comp hidx.tendsto_atTop).atTop_add tendsto_const_nhds
      refine hsub.congr (fun m => ?_)
      have hge2 := hd (N + φ m); rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hlog_ratio : Tendsto (fun m => (((d (N + φ m) - 1 : ℕ) : ℝ)⁻¹) *
        Real.log ‖-deriv (u_seq (φ m)) w / u_seq (φ m) w‖) atTop (𝓝 0) := by
      have h1 := (Real.continuousAt_log (norm_ne_zero_iff.mpr hratio_ne)).tendsto.comp
        ((continuous_norm.tendsto _).comp hderiv_lim)
      simpa [zero_mul] using (tendsto_inv_atTop_zero.comp hd1).mul h1
    have hlog_B : Tendsto (fun m => (((d (N + φ m) - 1 : ℕ) : ℝ)⁻¹) * Real.log B) atTop (𝓝 0) := by
      simpa [zero_mul] using (tendsto_inv_atTop_zero.comp hd1).mul tendsto_const_nhds
    have hscale : Tendsto (fun m => ((d (N + φ m) : ℝ) / ((d (N + φ m) - 1 : ℕ) : ℝ)) *
        (((d (N + φ m) : ℝ)⁻¹) * logPos (‖(P (N + φ m)).eval w‖ / (B / (d (N + φ m) : ℝ))))) atTop (𝓝 (g_lim w)) := by
      have hratio_d : Tendsto (fun m => (d (N + φ m) : ℝ) / ((d (N + φ m) - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun m => (1 - (d (N + φ m) : ℝ)⁻¹)⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
          (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (hd_inf.comp hidx.tendsto_atTop))).inv₀ (by norm_num)
        rw [sub_zero, inv_one] at h1
        refine h1.congr (fun m => ?_)
        have hge2 := hd (N + φ m)
        have hdp : (0 : ℝ) < (d (N + φ m) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnp : (0 : ℝ) < ((d (N + φ m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [Nat.cast_sub (by omega), Nat.cast_one] at hnp ⊢
        field_simp [hdp.ne', hnp.ne']
      have hglim_w := (tendstoLocallyUniformly_iff_forall_isCompact.mp hglim {w} isCompact_singleton).tendsto_at (mem_singleton w)
      simpa [one_mul] using hratio_d.mul (hglim_w.comp hidx.tendsto_atTop)
    have htot := (hscale.add hlog_B).add hlog_ratio
    rw [add_zero, add_zero] at htot
    have hH_sub := (hH_lim w (hcbU (ball_subset_closedBall hw))).comp hidx.tendsto_atTop
    have hev_eq : ∀ᶠ m in atTop,
        (((d (N + φ m) : ℝ) / ((d (N + φ m) - 1 : ℕ) : ℝ)) *
          (((d (N + φ m) : ℝ)⁻¹) * logPos (‖(P (N + φ m)).eval w‖ / (B / (d (N + φ m) : ℝ)))) +
        (((d (N + φ m) - 1 : ℕ) : ℝ)⁻¹) * Real.log B) +
        (((d (N + φ m) - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖-deriv (u_seq (φ m)) w / u_seq (φ m) w‖ =
        (((d (N + φ m) - 1 : ℕ) : ℝ)⁻¹) * Real.log ‖(P (N + φ m)).derivative.eval w‖ := by
      filter_upwards [hderiv_lim.eventually_ne hratio_ne] with m hm_ne
      have hge2 := hd (N + φ m)
      have hdp : (0 : ℝ) < (d (N + φ m) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnp : (0 : ℝ) < ((d (N + φ m) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hspec := hu_spec (φ m) w hw
      have hPz_pos : 0 < ‖(P (N + φ m)).eval w‖ := norm_pos_iff.mpr hspec.1
      have hP'nz : (P (N + φ m)).derivative.eval w ≠ 0 := fun h0 => by
        rw [hspec.2.2, h0, zero_div] at hm_ne; exact hm_ne rfl
      have hP'pos : 0 < ‖(P (N + φ m)).derivative.eval w‖ := norm_pos_iff.mpr hP'nz
      have hlp_pos : 0 < Real.log (‖(P (N + φ m)).eval w‖ / (B / (d (N + φ m) : ℝ))) := by
        by_contra hle; push_neg at hle
        have h1 := hspec.2.1
        rw [show logPos _ = 0 from max_eq_left hle, mul_zero] at h1; exact lt_irrefl 0 h1
      rw [show logPos _ = Real.log (‖(P (N + φ m)).eval w‖ / (B / (d (N + φ m) : ℝ))) from max_eq_right hlp_pos.le,
        hspec.2.2, norm_div, norm_mul, Complex.norm_natCast,
        Real.log_div hPz_pos.ne' (div_pos hB hdp).ne', Real.log_div hB.ne' hdp.ne',
        Real.log_div hP'pos.ne' (mul_pos hdp hPz_pos).ne', Real.log_mul hdp.ne' hPz_pos.ne']
      field_simp [hdp.ne', hnp.ne']; ring
    exact tendsto_nhds_unique (htot.congr' hev_eq) hH_sub
  have hdu_an : AnalyticOnNhd ℂ (deriv u_lim) (Metric.ball z r) := (hu_lim_diff.analyticOnNhd isOpen_ball).deriv
  have hfreq : ∃ᶠ w in 𝓝 z, deriv u_lim w ≠ 0 := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    exact hdu_lim_not_zero (hdu_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball z r).isPreconnected (mem_ball_self hr) (hnot.mono fun _ hw => not_not.mp hw))
  have hdiff_cont : ContinuousAt (fun w => g_lim w - H w) z :=
    hg_lim_cont.continuousAt.sub (hH_cont.continuousAt (hU_open.mem_nhds hzU))
  have hfreq_zero : ∃ᶠ w in 𝓝 z, g_lim w - H w = 0 :=
    (hfreq.and_eventually (isOpen_ball.mem_nhds (mem_ball_self hr))).mono fun w ⟨hw1, hw2⟩ =>
      sub_eq_zero.mpr (heq_on_nz w hw2 hw1)
  by_contra hne
  obtain ⟨w, hwn, hw0⟩ := (hfreq_zero.and_eventually (hdiff_cont.eventually_ne (sub_ne_zero.mpr hne))).exists
  exact hw0 hwn

/-- **Subsequence Uniqueness → Full-Sequence Locally Uniform Convergence (Proposition 3.3 finale):**
    If `g_k` is uniformly `1/2`-Hölder equicontinuous with `g_k 0 = 0`, and every locally uniformly
    convergent subsequence `g_{φ m} → g_lim` satisfies `g_lim = target`, then the FULL sequence `g_k`
    converges locally uniformly on `ℂ` to `target`! -/
theorem tendstoLocallyUniformly_of_holder_subseq_unique {C : ℝ} (hC : 0 ≤ C)
    (g : ℕ → ℂ → ℝ) (target : ℂ → ℝ) (hg0 : ∀ k, g k 0 = 0)
    (hholder : ∀ k z h, |g k (z + h) - g k z| ≤ C * Real.sqrt ‖h‖)
    (huniq : ∀ (φ : ℕ → ℕ) (g_lim : ℂ → ℝ), StrictMono φ →
      TendstoLocallyUniformly (fun m => g (φ m)) g_lim atTop → g_lim = target) :
    TendstoLocallyUniformly g target atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hKcomp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hbad : ∀ n : ℕ, ∃ k ≥ n, ∃ z ∈ K, ε ≤ dist (target z) (g k z) := by
    intro n
    have h1 := Filter.frequently_atTop.mp hnot n
    rcases h1 with ⟨k, hkn, hkbad⟩
    push_neg at hkbad
    exact ⟨k, hkn, hkbad⟩
  -- Build a strictly increasing bad subsequence `ψ : ℕ → ℕ`!
  let ψ : ℕ → ℕ := Nat.rec (hbad 0).choose (fun _ prev => (hbad (prev + 1)).choose)
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun n => by
    change ψ n < (hbad (ψ n + 1)).choose
    have hge := (hbad (ψ n + 1)).choose_spec.1
    omega
  have hψ_bad : ∀ n, ∃ z ∈ K, ε ≤ dist (target z) (g (ψ n) z) := by
    intro n
    cases n with
    | zero => exact (hbad 0).choose_spec.2
    | succ m => exact (hbad (ψ m + 1)).choose_spec.2
  -- Extract a locally uniformly convergent sub-subsequence `g (ψ (φ m)) → g_lim = target`!
  obtain ⟨φ, g_lim, hφ_mono, _, _, _, hlim⟩ :=
    holder_half_arzela_ascoli_subseq hC (fun n => g (ψ n)) (fun n => hg0 (ψ n))
      (fun n => hholder (ψ n))
  have hg_lim_eq : g_lim = target := huniq (ψ ∘ φ) g_lim (hψ_strict.comp hφ_mono) hlim
  subst hg_lim_eq
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim K hKcomp) ε hε
  obtain ⟨m, hm⟩ := hunif.exists
  obtain ⟨z, hzK, hge⟩ := hψ_bad (φ m)
  exact not_lt_of_ge hge (hm z hzK)

end DualSmale.Proofs
end
end