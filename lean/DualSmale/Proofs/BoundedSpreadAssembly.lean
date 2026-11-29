/-
DualSmale — Full Proposition 5.1 bounded-spread strictness from Theorem 1.2 rigidity and
finite-degree perturbation strictness, plus Theorem 1.2(b) weak-convergence point-mass deduction
for arbitrary bounded continuous test functions on ℂ × ℂ.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.Section5And6Deep
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set Topology Metric
open scoped Topology BigOperators Classical Pointwise

/-! ### Part 1: Scale Invariance of Extremal Form and Radial Spread -/

lemma criticalCopies_rescalePoly {d : ℕ} (_hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {ρ : ℝ} (hρ : 0 < ρ) :
    criticalCopies (rescalePoly P ρ) = (criticalCopies P).map (fun c : ℂ => c / (ρ : ℂ)) := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hderiv : (rescalePoly P ρ).derivative = P.derivative.comp (C (ρ : ℂ) * X) := by
    simp only [rescalePoly, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp,
      derivative_X, mul_one]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hρc, map_one, one_mul]
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0
    simp [hP.2.2] at this
  have hQ'_ne : (rescalePoly P ρ).derivative ≠ 0 := by
    intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0
    rw [hderiv, eval_comp, eval_mul, eval_C, eval_X, mul_zero, hP.2.2] at this
    simp at this
  dsimp [criticalCopies]
  rw [hderiv]
  ext w
  rw [Polynomial.count_roots, Multiset.count_map]
  have hcard : (Multiset.filter (fun c : ℂ => w = c / (ρ : ℂ)) P.derivative.roots).card =
      P.derivative.roots.count ((ρ : ℂ) * w) := by
    rw [Multiset.count_eq_card_filter_eq]
    congr 1
    ext c
    simp only [eq_div_iff hρc, mul_comm, eq_comm]
  rw [hcard, Polynomial.count_roots]
  have hdvd_iff : ∀ k : ℕ, (X - C w) ^ k ∣ P.derivative.comp (C (ρ : ℂ) * X) ↔
      (X - C ((ρ : ℂ) * w)) ^ k ∣ P.derivative := by
    intro k
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨q.comp (C (ρ : ℂ)⁻¹ * X) * C ((ρ : ℂ)⁻¹ ^ k), ?_⟩
      have h1 := congrArg (fun r : ℂ[X] => r.comp (C (ρ : ℂ)⁻¹ * X)) hq
      simp only [comp_assoc, mul_comp, C_comp, X_comp, pow_comp, sub_comp] at h1
      have hcomp_id : (C (ρ : ℂ) * X).comp (C (ρ : ℂ)⁻¹ * X) = X := by
        simp [mul_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hρc]
      have hleft : P.derivative.comp (C (ρ : ℂ) * (C (ρ : ℂ)⁻¹ * X)) = P.derivative := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hρc, map_one, one_mul, comp_X]
      rw [hleft] at h1
      rw [h1]
      have hfac : C (ρ : ℂ)⁻¹ * X - C w = C (ρ : ℂ)⁻¹ * (X - C ((ρ : ℂ) * w)) := by
        rw [mul_sub, ← C_mul, ← mul_assoc, inv_mul_cancel₀ hρc, one_mul]
      rw [hfac, mul_pow, ← C_pow]
      ring
    · rintro ⟨q, hq⟩
      refine ⟨C ((ρ : ℂ) ^ k) * q.comp (C (ρ : ℂ) * X), ?_⟩
      have h1 := congrArg (fun r : ℂ[X] => r.comp (C (ρ : ℂ) * X)) hq
      simp only [mul_comp, pow_comp, sub_comp, C_comp, X_comp] at h1
      rw [h1]
      have hfac : C (ρ : ℂ) * X - C ((ρ : ℂ) * w) = C (ρ : ℂ) * (X - C w) := by
        rw [mul_sub, C_mul]
      rw [hfac, mul_pow, ← C_pow]
      ring
  have hQ'_ne' : P.derivative.comp (C (ρ : ℂ) * X) ≠ 0 := hderiv ▸ hQ'_ne
  exact le_antisymm
    ((Polynomial.le_rootMultiplicity_iff hP'_ne).mpr
      ((hdvd_iff _).mp (Polynomial.pow_rootMultiplicity_dvd _ _)))
    ((Polynomial.le_rootMultiplicity_iff hQ'_ne').mpr
      ((hdvd_iff _).mpr (Polynomial.pow_rootMultiplicity_dvd _ _)))

lemma not_isExtremalForm_rescalePoly {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {ρ : ℝ} (hρ : 0 < ρ) (hne : ¬ IsExtremalForm d P) :
    ¬ IsExtremalForm d (rescalePoly P ρ) := by
  have hnorm := (scale_invariance d hd P hP ρ hρ).1
  rw [extremal_form_iff_coincident_critical d hd _ hnorm.1]
  rw [extremal_form_iff_coincident_critical d hd P hP.1] at hne
  rintro ⟨c, hc⟩
  apply hne
  refine ⟨(ρ : ℂ) * c, fun z hz => ?_⟩
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
  have hQ'_ne : (rescalePoly P ρ).derivative ≠ 0 := by
    intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hnorm.2.2] at this
  have hz_mem : z ∈ criticalCopies P := (Polynomial.mem_roots hP'_ne).mpr hz
  have hdiv_mem : z / (ρ : ℂ) ∈ criticalCopies (rescalePoly P ρ) := by
    rw [criticalCopies_rescalePoly hd hP hρ]
    exact Multiset.mem_map_of_mem _ hz_mem
  have hdiv_crit : z / (ρ : ℂ) ∈ criticalPoints (rescalePoly P ρ) :=
    (Polynomial.mem_roots hQ'_ne).mp hdiv_mem
  have heq := hc (z / (ρ : ℂ)) hdiv_crit
  rw [div_eq_iff hρc] at heq
  linear_combination heq

lemma spread_rescalePoly {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {ρ : ℝ} (hρ : 0 < ρ) :
    maxCritRadius (rescalePoly P ρ) = maxCritRadius P / ρ ∧
    minCritRadius (rescalePoly P ρ) = minCritRadius P / ρ := by
  have hnorm := (scale_invariance d hd P hP ρ hρ).1
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
  have hQ'_ne : (rescalePoly P ρ).derivative ≠ 0 := by
    intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hnorm.2.2] at this
  have hsets : (fun c : ℂ => ‖c‖) '' criticalPoints (rescalePoly P ρ) =
      ρ⁻¹ • ((fun c : ℂ => ‖c‖) '' criticalPoints P) := by
    ext x
    simp only [mem_image, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw_mem : w ∈ criticalCopies (rescalePoly P ρ) := (Polynomial.mem_roots hQ'_ne).mpr hw
      rw [criticalCopies_rescalePoly hd hP hρ, Multiset.mem_map] at hw_mem
      rcases hw_mem with ⟨c, hc, rfl⟩
      refine ⟨‖c‖, ⟨c, (Polynomial.mem_roots hP'_ne).mp hc, rfl⟩, ?_⟩
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_eq_inv_mul]
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      have hc_mem : c ∈ criticalCopies P := (Polynomial.mem_roots hP'_ne).mpr hc
      have hdiv_mem : c / (ρ : ℂ) ∈ criticalCopies (rescalePoly P ρ) := by
        rw [criticalCopies_rescalePoly hd hP hρ]
        exact Multiset.mem_map_of_mem _ hc_mem
      refine ⟨c / (ρ : ℂ), (Polynomial.mem_roots hQ'_ne).mp hdiv_mem, ?_⟩
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_eq_inv_mul]
  dsimp [maxCritRadius, minCritRadius]
  rw [hsets]
  constructor
  · rw [Real.sSup_smul_of_nonneg (inv_nonneg.mpr hρ.le), smul_eq_mul, inv_mul_eq_div]
  · rw [Real.sInf_smul_of_nonneg (inv_nonneg.mpr hρ.le), smul_eq_mul, inv_mul_eq_div]

/-! ### Part 2: Full Proposition 5.1 Bounded-Spread Strictness from Theorem 1.2 + Finite-Degree Strictness -/

private lemma inv_sub_sq_le_of_lower {u z : ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hu : 3 / (4 * K) ≤ ‖u‖) (hz : 3 / 4 < ‖z‖) :
    ‖u⁻¹ - z⁻¹‖ ^ 2 ≤ (4 * K ^ 2) * ‖u - z‖ ^ 2 := by
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu
  have hz_pos : 0 < ‖z‖ := lt_trans (by norm_num) hz
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hu_pos.ne'
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hsub : u⁻¹ - z⁻¹ = (z - u) / (u * z) := by
    field_simp [hu_ne, hz_ne]
  rw [hsub, norm_div, norm_mul, norm_sub_rev, div_pow]
  have hden_ge : 1 / (2 * K) ≤ ‖u‖ * ‖z‖ := by
    have h4 : 1 / (2 * K) ≤ 9 / (16 * K) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have h5 : (3 / (4 * K)) * (3 / 4) ≤ ‖u‖ * ‖z‖ :=
      mul_le_mul hu hz.le (by norm_num) (norm_nonneg _)
    have h3 : (3 / (4 * K)) * (3 / 4) = 9 / (16 * K) := by ring
    linarith
  have hden_sq : (1 / (2 * K)) ^ 2 ≤ (‖u‖ * ‖z‖) ^ 2 :=
    sq_le_sq' (by linarith [show (0 : ℝ) < 1 / (2 * K) by positivity, mul_nonneg hu_pos.le hz_pos.le]) hden_ge
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden_sq)]
  have h1eq : (4 * K ^ 2) * (1 / (2 * K)) ^ 2 = 1 := by field_simp [hK_pos.ne']; ring
  calc ‖u - z‖ ^ 2
      = (4 * K ^ 2 * ‖u - z‖ ^ 2) * (1 / (2 * K)) ^ 2 := by rw [mul_right_comm, h1eq, one_mul]
    _ ≤ (4 * K ^ 2 * ‖u - z‖ ^ 2) * (‖u‖ * ‖z‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hden_sq (by positivity)

private lemma avg_alpha_var_le {n : ℕ} (hn : (0 : ℝ) < (n : ℝ)) (u : Fin n → ℂ)
    {zbar w : ℂ} {K : ℝ} (hK : 1 ≤ K)
    (hu : ∀ l, 3 / (4 * K) ≤ ‖u l‖) (hz : 3 / 4 < ‖zbar‖) (hw : 1 / 2 < ‖w‖)
    (hw_diff : ‖w - zbar⁻¹‖ ^ 2 ≤ (4 * K ^ 2) * (((n : ℝ)⁻¹) * ∑ l : Fin n, ‖u l - zbar‖ ^ 2)) :
    ((n : ℝ)⁻¹) * ∑ l : Fin n, ‖(u l)⁻¹ / w - 1‖ ^ 2 ≤
      64 * K ^ 2 * (((n : ℝ)⁻¹) * ∑ l : Fin n, ‖u l - zbar‖ ^ 2) := by
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (lt_trans (by norm_num) hw).ne'
  have hden_w : (1 / 4 : ℝ) ≤ ‖w‖ ^ 2 := by
    calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ ‖w‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw.le
  have hsum_α : ∑ l : Fin n, ‖(u l)⁻¹ / w - 1‖ ^ 2 ≤
      4 * ∑ l : Fin n, ‖(u l)⁻¹ - w‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    have heq : (u l)⁻¹ / w - 1 = ((u l)⁻¹ - w) / w := by field_simp [hw_ne]
    rw [heq, norm_div, div_pow, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden_w)]
    calc ‖(u l)⁻¹ - w‖ ^ 2
        = (4 * ‖(u l)⁻¹ - w‖ ^ 2) * (1 / 4) := by ring
      _ ≤ (4 * ‖(u l)⁻¹ - w‖ ^ 2) * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left hden_w (by positivity)
  have hsum_split : ∑ l : Fin n, ‖(u l)⁻¹ - w‖ ^ 2 ≤
      2 * ∑ l : Fin n, ‖(u l)⁻¹ - zbar⁻¹‖ ^ 2 + 2 * (n : ℝ) * ‖w - zbar⁻¹‖ ^ 2 := by
    have h1 : ∀ l : Fin n, ‖(u l)⁻¹ - w‖ ^ 2 ≤
        2 * ‖(u l)⁻¹ - zbar⁻¹‖ ^ 2 + 2 * ‖w - zbar⁻¹‖ ^ 2 := fun l => by
      have htri : ‖(u l)⁻¹ - w‖ ≤ ‖(u l)⁻¹ - zbar⁻¹‖ + ‖w - zbar⁻¹‖ := by
        have : (u l)⁻¹ - w = ((u l)⁻¹ - zbar⁻¹) - (w - zbar⁻¹) := by ring
        rw [this]; exact norm_sub_le _ _
      have hsq1 : ‖(u l)⁻¹ - w‖ ^ 2 ≤ (‖(u l)⁻¹ - zbar⁻¹‖ + ‖w - zbar⁻¹‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg ((u l)⁻¹ - w), norm_nonneg ((u l)⁻¹ - zbar⁻¹), norm_nonneg (w - zbar⁻¹)]) htri
      have hsq2 : (‖(u l)⁻¹ - zbar⁻¹‖ + ‖w - zbar⁻¹‖) ^ 2 ≤
          2 * ‖(u l)⁻¹ - zbar⁻¹‖ ^ 2 + 2 * ‖w - zbar⁻¹‖ ^ 2 := by
        nlinarith [sq_nonneg (‖(u l)⁻¹ - zbar⁻¹‖ - ‖w - zbar⁻¹‖)]
      exact hsq1.trans hsq2
    calc ∑ l : Fin n, ‖(u l)⁻¹ - w‖ ^ 2
        ≤ ∑ l : Fin n, (2 * ‖(u l)⁻¹ - zbar⁻¹‖ ^ 2 + 2 * ‖w - zbar⁻¹‖ ^ 2) :=
          Finset.sum_le_sum fun l _ => h1 l
      _ = 2 * ∑ l : Fin n, ‖(u l)⁻¹ - zbar⁻¹‖ ^ 2 + 2 * (n : ℝ) * ‖w - zbar⁻¹‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have hterm_all : ∑ l : Fin n, ‖(u l)⁻¹ - zbar⁻¹‖ ^ 2 ≤
      (4 * K ^ 2) * ∑ l : Fin n, ‖u l - zbar‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun l _ => inv_sub_sq_le_of_lower hK (hu l) hz
  have hcomb : ∑ l : Fin n, ‖(u l)⁻¹ / w - 1‖ ^ 2 ≤
      4 * (2 * ((4 * K ^ 2) * ∑ l : Fin n, ‖u l - zbar‖ ^ 2) + 2 * (n : ℝ) * ‖w - zbar⁻¹‖ ^ 2) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hn.le)
  have hsimp : ((n : ℝ)⁻¹) *
      (4 * (2 * (4 * K ^ 2 * ∑ l : Fin n, ‖u l - zbar‖ ^ 2) + 2 * (n : ℝ) * ‖w - zbar⁻¹‖ ^ 2)) =
      32 * K ^ 2 * (((n : ℝ)⁻¹) * ∑ l : Fin n, ‖u l - zbar‖ ^ 2) + 8 * ‖w - zbar⁻¹‖ ^ 2 := by
    field_simp [hn.ne']; ring
  linarith

/-- **Full Proposition 5.1 (`prop:bounded-spread`):** deduced completely unconditionally from
    first-inverse-branch existence, Theorem 1.2 Part 1 (`lim d * D_min(d) = 1`), and
    Theorem 1.2 Part 2(b) (`empiricalVariance → 0`, `‖empiricalCentroid‖ → 1`), using our
    already-proved `prop_5_1_finite_degree_strictness`. -/
theorem prop_5_1_bounded_spread_of_rigidity
    (hFirst : ∀ (d : ℕ), 2 ≤ d → ∀ (P : ℂ[X]), IsNormalized d P →
      ∃ (f : ℂ → ℂ) (ρ : ℝ) (v c₁ : ℂ),
        IsFirstInverseBranch P f ρ ∧ IsFirstSingularTarget P f ρ v c₁)
    (hAsymp : Tendsto (fun d : ℕ => (d : ℝ) * Dmin d) atTop (𝓝 1))
    (hRigid : ∀ (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (A c₁ : ℕ → ℂ),
      (∀ d, 2 ≤ d → IsNormalized d (P d)) →
      (∀ d, 2 ≤ d → IsFirstInverseBranch (P d) (f d) 1) →
      (∀ d, 2 ≤ d → IsFirstSingularTarget (P d) (f d) 1 (A d) (c₁ d)) →
      Tendsto (fun d : ℕ => (d : ℝ) * dualSmaleD0 (P d)) atTop (𝓝 1) →
      Tendsto (fun d : ℕ => empiricalVariance (P d)) atTop (𝓝 0) ∧
      Tendsto (fun d : ℕ => ‖empiricalCentroid (P d)‖) atTop (𝓝 1))
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ (d : ℕ), d₀ ≤ d →
      ∀ (P : ℂ[X]), IsNormalized d P → ¬ IsExtremalForm d P →
        maxCritRadius P / minCritRadius P ≤ K →
        1 < (d : ℝ) * dualSmaleD0 P := by
  by_contra hnot
  push_neg at hnot
  have hQ_exists : ∀ d : ℕ, 2 ≤ d →
      ∃ (Q : ℂ[X]) (f : ℂ → ℂ) (A c₁ : ℂ),
        IsNormalized d Q ∧
        IsFirstInverseBranch Q f 1 ∧
        IsFirstSingularTarget Q f 1 A c₁ ∧
        (d : ℝ) * dualSmaleD0 Q ≤ 1 ∧
        ((∃ P : ℂ[X], IsNormalized d P ∧ ¬ IsExtremalForm d P ∧
            maxCritRadius P / minCritRadius P ≤ K ∧ (d : ℝ) * dualSmaleD0 P ≤ 1) →
          ¬ IsExtremalForm d Q ∧ maxCritRadius Q / minCritRadius Q ≤ K) := by
    intro d hd
    have hrescale_branch : ∀ (P : ℂ[X]), IsNormalized d P →
        ∃ (Q : ℂ[X]) (f : ℂ → ℂ) (A c₁ : ℂ) (ρ : ℝ),
          0 < ρ ∧ Q = rescalePoly P ρ ∧ IsNormalized d Q ∧
          IsFirstInverseBranch Q f 1 ∧ IsFirstSingularTarget Q f 1 A c₁ ∧
          dualSmaleD0 Q = dualSmaleD0 P := by
      intro P hP
      obtain ⟨f0, ρ, v0, c0, hinv0, hsing0⟩ := hFirst d hd P hP
      have hρ : 0 < ρ := hinv0.1
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
      let Q : ℂ[X] := rescalePoly P ρ
      let f : ℂ → ℂ := fun w => f0 ((ρ : ℂ) * w) / (ρ : ℂ)
      let A : ℂ := v0 / (ρ : ℂ)
      let c₁ : ℂ := c0 / (ρ : ℂ)
      have hQ := scale_invariance d hd P hP ρ hρ
      have hQeval : ∀ z : ℂ, Q.eval z = P.eval ((ρ : ℂ) * z) / (ρ : ℂ) := by
        intro z; simp [Q, rescalePoly, div_eq_inv_mul]
      have hQderiv : ∀ z : ℂ, Q.derivative.eval z = P.derivative.eval ((ρ : ℂ) * z) := by
        intro z
        have hd_eq : Q.derivative = P.derivative.comp (C (ρ : ℂ) * X) := by
          simp only [Q, rescalePoly, derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_comp, derivative_X, mul_one]
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hρc, map_one, one_mul]
        rw [hd_eq, eval_comp, eval_mul, eval_C, eval_X]
      have hinv : IsFirstInverseBranch Q f 1 := by
        refine ⟨one_pos, ?_, ?_, ?_, ?_⟩
        · intro w hw
          have hρw : (ρ : ℂ) * w ∈ ball (0 : ℂ) ρ := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
            have : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
            nlinarith
          have h1 : DifferentiableWithinAt ℂ (fun u => f0 ((ρ : ℂ) * u)) (ball 0 1) w :=
            (hinv0.2.1 ((ρ : ℂ) * w) hρw).comp w
              ((differentiableWithinAt_const _).mul differentiableWithinAt_id)
              (fun u hu => by
                rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
                have : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
                nlinarith)
          exact h1.div_const (ρ : ℂ)
        · simp [f, hinv0.2.2.1]
        · intro w hw
          have hρw : (ρ : ℂ) * w ∈ ball (0 : ℂ) ρ := by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
            have : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
            nlinarith
          rw [hQeval, show (ρ : ℂ) * f w = f0 ((ρ : ℂ) * w) by simp [f, mul_div_cancel₀ _ hρc],
            hinv0.2.2.2.1 _ hρw, mul_div_cancel_left₀ _ hρc]
        · intro r g hr hg_diff hg0 hgeval
          refine hinv0.2.2.2.2 (ρ * r) (fun u => (ρ : ℂ) * g (u / (ρ : ℂ))) (by nlinarith) ?_ ?_ ?_
          · intro u hu
            have hu' : u / (ρ : ℂ) ∈ ball (0 : ℂ) r := by
              rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
                div_lt_iff₀ hρ]
              have : ‖u‖ < ρ * r := mem_ball_zero_iff.mp hu
              linarith
            exact (differentiableWithinAt_const _).mul
              ((hg_diff _ hu').comp u (differentiableWithinAt_id.div_const _)
                (fun v hv => by
                  rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
                    div_lt_iff₀ hρ]
                  have : ‖v‖ < ρ * r := mem_ball_zero_iff.mp hv
                  linarith))
          · simp [hg0]
          · intro u hu
            have hu' : u / (ρ : ℂ) ∈ ball (0 : ℂ) r := by
              rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le,
                div_lt_iff₀ hρ]
              have : ‖u‖ < ρ * r := mem_ball_zero_iff.mp hu
              linarith
            have h1 := hgeval (u / (ρ : ℂ)) hu'
            rw [hQeval, div_eq_iff hρc] at h1
            rwa [div_mul_cancel₀ _ hρc] at h1
      have hsing : IsFirstSingularTarget Q f 1 A c₁ := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [show A = v0 / (ρ : ℂ) from rfl, norm_div, hsing0.1, Complex.norm_real,
            Real.norm_of_nonneg hρ.le, div_self hρ.ne']
        · rw [hQderiv, show (ρ : ℂ) * c₁ = c0 by simp [c₁, mul_div_cancel₀ _ hρc]]
          exact hsing0.2.1
        · rw [hQeval, show (ρ : ℂ) * c₁ = c0 by simp [c₁, mul_div_cancel₀ _ hρc], hsing0.2.2.1]
        · have hlim := hsing0.2.2.2.div_const (ρ : ℂ)
          refine hlim.congr fun t => ?_
          simp only [f, A]
          congr 1
          field_simp [hρc]
      exact ⟨Q, f, A, c₁, ρ, hρ, rfl, hQ.1, hinv, hsing, hQ.2⟩
    by_cases hex : ∃ P : ℂ[X], IsNormalized d P ∧ ¬ IsExtremalForm d P ∧
        maxCritRadius P / minCritRadius P ≤ K ∧ (d : ℝ) * dualSmaleD0 P ≤ 1
    · rcases hex with ⟨P, hP, hPne, hPsp, hPdD⟩
      obtain ⟨Q, f, A, c₁, ρ, hρ, hQeq, hQnorm, hinv, hsing, hDeq⟩ := hrescale_branch P hP
      have hsp := spread_rescalePoly hd hP hρ
      refine ⟨Q, f, A, c₁, hQnorm, hinv, hsing, hDeq.symm ▸ hPdD, fun _ =>
        ⟨hQeq ▸ not_isExtremalForm_rescalePoly hd hP hρ hPne, ?_⟩⟩
      rw [hQeq, hsp.1, hsp.2, div_div_div_cancel_right₀ hρ.ne']
      exact hPsp
    · have hsw := shiftedPower_witness_and_Dmin_le d hd
      obtain ⟨Q, f, A, c₁, ρ, hρ, _hQeq, hQnorm, hinv, hsing, hDeq⟩ := hrescale_branch (shiftedPower d) hsw.1
      have hdD1 : (d : ℝ) * dualSmaleD0 Q ≤ 1 := by
        rw [hDeq, hsw.2.1]
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hd0]; exact le_rfl
      exact ⟨Q, f, A, c₁, hQnorm, hinv, hsing, hdD1, fun h => (hex h).elim⟩
  let Q : ℕ → ℂ[X] := fun d => if hd : 2 ≤ d then (hQ_exists d hd).choose else shiftedPower 2
  let f : ℕ → ℂ → ℂ := fun d => if hd : 2 ≤ d then (hQ_exists d hd).choose_spec.choose else id
  let A : ℕ → ℂ := fun d => if hd : 2 ≤ d then (hQ_exists d hd).choose_spec.choose_spec.choose else 1
  let c₁ : ℕ → ℂ := fun d => if hd : 2 ≤ d then (hQ_exists d hd).choose_spec.choose_spec.choose_spec.choose else -1
  have hQnorm : ∀ d, 2 ≤ d → IsNormalized d (Q d) := fun d hd => by
    simp only [Q, hd, ↓reduceDIte]; exact (hQ_exists d hd).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hQinv : ∀ d, 2 ≤ d → IsFirstInverseBranch (Q d) (f d) 1 := fun d hd => by
    simp only [Q, f, hd, ↓reduceDIte]; exact (hQ_exists d hd).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hQsing : ∀ d, 2 ≤ d → IsFirstSingularTarget (Q d) (f d) 1 (A d) (c₁ d) := fun d hd => by
    simp only [Q, f, A, c₁, hd, ↓reduceDIte]; exact (hQ_exists d hd).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hQdD_le : ∀ (d : ℕ), 2 ≤ d → (d : ℝ) * dualSmaleD0 (Q d) ≤ 1 := fun d hd => by
    simp only [Q, hd, ↓reduceDIte]; exact (hQ_exists d hd).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hQlim : Tendsto (fun m : ℕ => (m : ℝ) * dualSmaleD0 (Q m)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hAsymp tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with m hm
      have hDmin_le : Dmin m ≤ dualSmaleD0 (Q m) := by
        apply csInf_le
        · refine ⟨0, ?_⟩
          rintro x ⟨P, a, hdeg, ha, rfl⟩
          have h1 := dualSmaleD_attained m hm P hdeg a ha
          rcases h1.2.2.2.1 with ⟨c, _, heq⟩
          rw [heq]; exact norm_nonneg _
        · exact ⟨Q m, 0, (hQnorm m hm).1, by simp [(hQnorm m hm).2.2], rfl⟩
      exact mul_le_mul_of_nonneg_left hDmin_le (Nat.cast_nonneg m)
    · filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with m hm using hQdD_le m hm
  obtain ⟨hvar, hcent⟩ := hRigid Q f A c₁ hQnorm hQinv hQsing hQlim
  obtain ⟨v₀, d₁, hv₀, hd₁, hstrict⟩ := prop_5_1_finite_degree_strictness (8 * K) (by linarith)
  let ε : ℝ := min (1 / (64 * K ^ 2)) (v₀ / (64 * K ^ 2))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le16 : ε ≤ 1 / 16 := le_trans (min_le_left _ _) (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)
  have hvar_ev : ∀ᶠ d : ℕ in atTop, empiricalVariance (Q d) < ε := by
    have := Metric.tendsto_nhds.mp hvar ε hε
    filter_upwards [this] with d hd
    have hnn : 0 ≤ empiricalVariance (Q d) := by
      dsimp [empiricalVariance]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Multiset.sum_nonneg ?_)
      intro r hr; rcases Multiset.mem_map.mp hr with ⟨c, _, rfl⟩; positivity
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hd
  have hcent_ev : ∀ᶠ d : ℕ in atTop, 3 / 4 < ‖empiricalCentroid (Q d)‖ ∧ ‖empiricalCentroid (Q d)‖ < 5 / 4 := by
    have := Metric.tendsto_nhds.mp hcent (1 / 4) (by norm_num)
    filter_upwards [this] with d hd
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨by linarith, by linarith⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hvar_ev.and hcent_ev)
  obtain ⟨d, hd_ge, P₀, hP₀_norm, hP₀_ne, hP₀_sp, hP₀_dD⟩ :=
    hnot (max (max d₁ 2) N₀) (le_trans (le_max_right d₁ 2) (le_max_left _ _))
  have hd2 : 2 ≤ d := le_trans (le_trans (le_max_right d₁ 2) (le_max_left _ _)) hd_ge
  have hd_d1 : d₁ ≤ d := le_trans (le_trans (le_max_left d₁ 2) (le_max_left _ _)) hd_ge
  have hd_N0 : N₀ ≤ d := le_trans (le_max_right _ _) hd_ge
  have hQd_ne : ¬ IsExtremalForm d (Q d) := by
    have hspec := (hQ_exists d hd2).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
    simp only [Q, hd2, ↓reduceDIte]
    exact (hspec ⟨P₀, hP₀_norm, hP₀_ne, hP₀_sp, hP₀_dD⟩).1
  have hQd_sp : maxCritRadius (Q d) / minCritRadius (Q d) ≤ K := by
    have hspec := (hQ_exists d hd2).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
    simp only [Q, hd2, ↓reduceDIte]
    exact (hspec ⟨P₀, hP₀_norm, hP₀_ne, hP₀_sp, hP₀_dD⟩).2
  have hvar_lt : empiricalVariance (Q d) < ε := (hN₀ d hd_N0).1
  have hcent_lo : 3 / 4 < ‖empiricalCentroid (Q d)‖ := (hN₀ d hd_N0).2.1
  have hcent_hi : ‖empiricalCentroid (Q d)‖ < 5 / 4 := (hN₀ d hd_N0).2.2
  have hQ'_ne : (Q d).derivative ≠ 0 := by
    intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [(hQnorm d hd2).2.2] at this
  have hcard_crit : (criticalCopies (Q d)).card = d - 1 := by
    dsimp [criticalCopies]
    have hdeg' : (Q d).derivative.natDegree = d - 1 := by
      rw [Polynomial.natDegree_derivative, (hQnorm d hd2).1]
    rw [← hdeg']
    exact (IsAlgClosed.splits (Q d).derivative).natDegree_eq_card_roots.symm
  obtain ⟨L, hL_eq⟩ := Quotient.exists_rep (criticalCopies (Q d))
  have hL_len : L.length = d - 1 := by
    have hcoe : (L : Multiset ℂ) = criticalCopies (Q d) := hL_eq
    rw [← Multiset.coe_card, hcoe, hcard_crit]
  let c : Fin (d - 1) → ℂ := fun l => L.get (l.cast hL_len.symm)
  have hc_multiset : ((List.ofFn c : List ℂ) : Multiset ℂ) = criticalCopies (Q d) := by
    have hcoe : (L : Multiset ℂ) = criticalCopies (Q d) := hL_eq
    rw [← hcoe]
    congr 1
    apply List.ext_getElem (by simp [hL_len])
    intro i hi1 hi2
    simp [c]
  have hn_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcrit_mem : ∀ l : Fin (d - 1), c l ∈ criticalPoints (Q d) := by
    intro l
    have hmem : c l ∈ criticalCopies (Q d) := by rw [← hc_multiset]; simp [List.mem_ofFn]
    exact (Polynomial.mem_roots hQ'_ne).mp hmem
  have hcrit_nz : ∀ l : Fin (d - 1), c l ≠ 0 := fun l h0 => by
    have h1 := hcrit_mem l; rw [h0] at h1
    have h2 : (Q d).derivative.eval 0 = 1 := (hQnorm d hd2).2.2
    rw [h1] at h2; norm_num at h2
  have hatt := dualSmaleD_attained d hd2 (Q d) (hQnorm d hd2).1 0 (by simp [(hQnorm d hd2).2.2])
  have hmax_ge : ∀ l : Fin (d - 1), ‖c l‖ ≤ maxCritRadius (Q d) := fun l =>
    le_csSup (hatt.1.image _).bddAbove ⟨c l, hcrit_mem l, rfl⟩
  have hmin_le : ∀ l : Fin (d - 1), minCritRadius (Q d) ≤ ‖c l‖ := fun l =>
    csInf_le ⟨0, by rintro _ ⟨w, _, rfl⟩; exact norm_nonneg w⟩ ⟨c l, hcrit_mem l, rfl⟩
  have hmin_pos : 0 < minCritRadius (Q d) := by
    obtain ⟨w, hw, hmin⟩ := (hatt.1.image (fun z : ℂ => ‖z‖)).isCompact.exists_isMinOn
      (hatt.2.1.image _) continuousOn_id
    rcases hw with ⟨z, hz, rfl⟩
    have hinf_eq : minCritRadius (Q d) = ‖z‖ :=
      le_antisymm (csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact norm_nonneg x⟩ ⟨z, hz, rfl⟩)
        (le_csInf (hatt.2.1.image _) (fun r hr => hmin hr))
    rw [hinf_eq]
    exact norm_pos_iff.mpr (hatt.2.2.1 z hz)
  have hu_centroid_eq : empiricalCentroid (Q d) =
      (((d - 1 : ℕ) : ℂ)⁻¹) * ∑ l : Fin (d - 1), (c l / (d : ℂ)) := by
    dsimp [empiricalCentroid]
    rw [← hc_multiset, (hQnorm d hd2).1, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  have hu_var_eq : empiricalVariance (Q d) =
      (((d - 1 : ℕ) : ℝ)⁻¹) * ∑ l : Fin (d - 1), ‖c l / (d : ℂ) - empiricalCentroid (Q d)‖ ^ 2 := by
    dsimp [empiricalVariance]
    rw [← hc_multiset, (hQnorm d hd2).1, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
    rfl
  have hR_lo : 3 / 4 < maxCritRadius (Q d) / (d : ℝ) := by
    have hle : ‖empiricalCentroid (Q d)‖ ≤ maxCritRadius (Q d) / (d : ℝ) := by
      rw [hu_centroid_eq, norm_mul, norm_inv, Complex.norm_natCast]
      have hsum : ‖∑ l : Fin (d - 1), (c l / (d : ℂ))‖ ≤
          ∑ l : Fin (d - 1), (maxCritRadius (Q d) / (d : ℝ)) := by
        calc ‖∑ l : Fin (d - 1), (c l / (d : ℂ))‖
            ≤ ∑ l : Fin (d - 1), ‖c l / (d : ℂ)‖ := norm_sum_le _ _
          _ ≤ ∑ l : Fin (d - 1), (maxCritRadius (Q d) / (d : ℝ)) :=
            Finset.sum_le_sum fun l _ => by
              rw [norm_div, Complex.norm_natCast]
              exact div_le_div_of_nonneg_right (hmax_ge l) hd_pos.le
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
      calc ((d - 1 : ℕ) : ℝ)⁻¹ * ‖∑ l : Fin (d - 1), (c l / (d : ℂ))‖
          ≤ ((d - 1 : ℕ) : ℝ)⁻¹ * (((d - 1 : ℕ) : ℝ) * (maxCritRadius (Q d) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
        _ = maxCritRadius (Q d) / (d : ℝ) := inv_mul_cancel_left₀ hn_pos.ne' _
    linarith
  have hr_hi : minCritRadius (Q d) / (d : ℝ) < 3 / 2 := by
    have hex_l0 : ∃ l₀ : Fin (d - 1), ‖c l₀ / (d : ℂ) - empiricalCentroid (Q d)‖ ^ 2 < 1 / 16 := by
      by_contra hall; push_neg at hall
      have hge : 1 / 16 ≤ empiricalVariance (Q d) := by
        rw [hu_var_eq]
        have hsum : ∑ _l : Fin (d - 1), (1 / 16 : ℝ) ≤
            ∑ l : Fin (d - 1), ‖c l / (d : ℂ) - empiricalCentroid (Q d)‖ ^ 2 :=
          Finset.sum_le_sum fun l _ => hall l
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
        calc (1 / 16 : ℝ) = ((d - 1 : ℕ) : ℝ)⁻¹ * (((d - 1 : ℕ) : ℝ) * (1 / 16)) :=
              (inv_mul_cancel_left₀ hn_pos.ne' _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      linarith [hε_le16]
    rcases hex_l0 with ⟨l₀, hl₀⟩
    have hdiff : ‖c l₀ / (d : ℂ) - empiricalCentroid (Q d)‖ < 1 / 4 := by
      nlinarith [norm_nonneg (c l₀ / (d : ℂ) - empiricalCentroid (Q d))]
    have hnorm_l0 : ‖c l₀ / (d : ℂ)‖ < 3 / 2 := by
      have htri : ‖c l₀ / (d : ℂ)‖ ≤ ‖c l₀ / (d : ℂ) - empiricalCentroid (Q d)‖ + ‖empiricalCentroid (Q d)‖ := by
        simpa using norm_add_le (c l₀ / (d : ℂ) - empiricalCentroid (Q d)) (empiricalCentroid (Q d))
      linarith
    have hmin_le_l0 : minCritRadius (Q d) / (d : ℝ) ≤ ‖c l₀ / (d : ℂ)‖ := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hmin_le l₀) hd_pos.le
    linarith
  have hu_bounds : ∀ l : Fin (d - 1), 3 / (4 * K) ≤ ‖c l / (d : ℂ)‖ ∧ ‖c l / (d : ℂ)‖ ≤ 3 * K / 2 := by
    intro l
    rw [norm_div, Complex.norm_natCast]
    have hRK : maxCritRadius (Q d) ≤ K * minCritRadius (Q d) := by
      have := (div_le_iff₀ hmin_pos).mp hQd_sp; linarith
    constructor
    · have h1 : 3 / 4 ≤ maxCritRadius (Q d) / (d : ℝ) := hR_lo.le
      have h2 : (3 / 4) / K ≤ (maxCritRadius (Q d) / (d : ℝ)) / K :=
        div_le_div_of_nonneg_right h1 (by linarith)
      have h3 : (maxCritRadius (Q d) / (d : ℝ)) / K ≤ minCritRadius (Q d) / (d : ℝ) := by
        rw [div_div, div_le_div_iff₀ (by positivity) hd_pos]
        nlinarith
      have h4 : minCritRadius (Q d) / (d : ℝ) ≤ ‖c l‖ / (d : ℝ) :=
        div_le_div_of_nonneg_right (hmin_le l) hd_pos.le
      have h5 : (3 / 4) / K = 3 / (4 * K) := by ring
      linarith
    · have h2 : maxCritRadius (Q d) / (d : ℝ) ≤ K * (minCritRadius (Q d) / (d : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hRK hd_pos.le
      have h3 : ‖c l‖ / (d : ℝ) ≤ maxCritRadius (Q d) / (d : ℝ) :=
        div_le_div_of_nonneg_right (hmax_ge l) hd_pos.le
      nlinarith
  set μ₁ : ℂ := (((d - 1 : ℕ) : ℂ)⁻¹) * ∑ l : Fin (d - 1), (c l)⁻¹
  set zbar : ℂ := empiricalCentroid (Q d)
  have hzbar_ne : zbar ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdμ_diff : ‖(d : ℂ) * μ₁ - zbar⁻¹‖ ^ 2 ≤ (4 * K ^ 2) * empiricalVariance (Q d) := by
    have heq : (d : ℂ) * μ₁ - zbar⁻¹ =
        (((d - 1 : ℕ) : ℂ)⁻¹) * ∑ l : Fin (d - 1), ((c l / (d : ℂ))⁻¹ - zbar⁻¹) := by
      have hn_ne : ((d - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_sub, inv_mul_cancel_left₀ hn_ne]
      congr 1
      dsimp [μ₁]
      rw [← mul_assoc, mul_comm (d : ℂ), mul_assoc, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [inv_div, div_eq_mul_inv]
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    have hcs : ‖∑ l : Fin (d - 1), ((c l / (d : ℂ))⁻¹ - zbar⁻¹)‖ ^ 2 ≤
        ((d - 1 : ℕ) : ℝ) * ∑ l : Fin (d - 1), ‖(c l / (d : ℂ))⁻¹ - zbar⁻¹‖ ^ 2 := by
      have h1 : ‖∑ l : Fin (d - 1), ((c l / (d : ℂ))⁻¹ - zbar⁻¹)‖ ≤
          ∑ l : Fin (d - 1), ‖(c l / (d : ℂ))⁻¹ - zbar⁻¹‖ := norm_sum_le _ _
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (d - 1)))
        (fun _ => (1 : ℝ)) (fun l => ‖(c l / (d : ℂ))⁻¹ - zbar⁻¹‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h2
      have hsum_nn : 0 ≤ ∑ l : Fin (d - 1), ‖(c l / (d : ℂ))⁻¹ - zbar⁻¹‖ :=
        Finset.sum_nonneg fun l _ => norm_nonneg _
      exact (sq_le_sq' (by linarith [norm_nonneg (∑ l : Fin (d - 1), ((c l / (d : ℂ))⁻¹ - zbar⁻¹)), hsum_nn]) h1).trans h2
    have hterm : ∀ l : Fin (d - 1),
        ‖(c l / (d : ℂ))⁻¹ - zbar⁻¹‖ ^ 2 ≤ (4 * K ^ 2) * ‖c l / (d : ℂ) - zbar‖ ^ 2 :=
      fun l => inv_sub_sq_le_of_lower hK (hu_bounds l).1 hcent_lo
    have hsum_le : ∑ l : Fin (d - 1), ‖(c l / (d : ℂ))⁻¹ - zbar⁻¹‖ ^ 2 ≤
        (4 * K ^ 2) * ∑ l : Fin (d - 1), ‖c l / (d : ℂ) - zbar‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun l _ => hterm l
    rw [hu_var_eq]
    have h1 : (((d - 1 : ℕ) : ℝ)⁻¹) ^ 2 * ‖∑ l : Fin (d - 1), ((c l / (d : ℂ))⁻¹ - zbar⁻¹)‖ ^ 2 ≤
        (((d - 1 : ℕ) : ℝ)⁻¹) ^ 2 * (((d - 1 : ℕ) : ℝ) * ((4 * K ^ 2) * ∑ l : Fin (d - 1), ‖c l / (d : ℂ) - zbar‖ ^ 2)) := by
      gcongr
      exact hcs.trans (mul_le_mul_of_nonneg_left hsum_le hn_pos.le)
    have hsimp : (((d - 1 : ℕ) : ℝ)⁻¹) ^ 2 * (((d - 1 : ℕ) : ℝ) * ((4 * K ^ 2) * ∑ l : Fin (d - 1), ‖c l / (d : ℂ) - zbar‖ ^ 2)) =
        (4 * K ^ 2) * ((((d - 1 : ℕ) : ℝ)⁻¹) * ∑ l : Fin (d - 1), ‖c l / (d : ℂ) - zbar‖ ^ 2) := by
      field_simp [hn_pos.ne']
    linarith
  have hdμ_err : ‖(d : ℂ) * μ₁ - zbar⁻¹‖ < 1 / 4 := by
    have h1 : 4 * K ^ 2 * empiricalVariance (Q d) < 1 / 16 := by
      have h2 : ε ≤ 1 / (64 * K ^ 2) := min_le_left _ _
      have h3 : (4 * K ^ 2) * (1 / (64 * K ^ 2)) = 1 / 16 := by
        field_simp [show K ≠ 0 by linarith]; ring
      nlinarith [show (0 : ℝ) < 4 * K ^ 2 by positivity]
    nlinarith [norm_nonneg ((d : ℂ) * μ₁ - zbar⁻¹)]
  have hzbarinv_lo : 4 / 5 < ‖zbar⁻¹‖ := by
    rw [norm_inv, show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by linarith) hcent_hi
  have hdμ_lo : 1 / 2 < ‖(d : ℂ) * μ₁‖ := by
    have htri : ‖zbar⁻¹‖ - ‖(d : ℂ) * μ₁ - zbar⁻¹‖ ≤ ‖(d : ℂ) * μ₁‖ := by
      have := norm_sub_norm_le zbar⁻¹ ((d : ℂ) * μ₁)
      rw [norm_sub_rev] at this; linarith
    linarith
  have hμ₁_ne : μ₁ ≠ 0 := by
    intro h0; rw [h0, mul_zero, norm_zero] at hdμ_lo; linarith
  let α : Fin (d - 1) → ℂ := fun l => (c l)⁻¹ / μ₁
  let v : ℝ := (((d - 1 : ℕ) : ℝ)⁻¹) * ∑ l : Fin (d - 1), ‖α l - 1‖ ^ 2
  have hα_bound : ∀ l : Fin (d - 1), ‖α l‖ ≤ 8 * K := by
    intro l
    have heq : α l = (c l / (d : ℂ))⁻¹ / ((d : ℂ) * μ₁) := by
      dsimp [α]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd_ne, hμ₁_ne, hcrit_nz l]
    rw [heq, norm_div, norm_inv]
    have h1 : 3 / (4 * K) ≤ ‖c l / (d : ℂ)‖ := (hu_bounds l).1
    have hinv_le : ‖c l / (d : ℂ)‖⁻¹ ≤ 4 * K / 3 := by
      have h34 : (3 / (4 * K))⁻¹ = 4 * K / 3 := by rw [inv_div]
      rw [← h34]
      exact inv_anti₀ (by positivity) h1
    have hdiv_le : ‖c l / (d : ℂ)‖⁻¹ / ‖(d : ℂ) * μ₁‖ ≤ (4 * K / 3) / (1 / 2) :=
      div_le_div₀ (by positivity) hinv_le (by norm_num) hdμ_lo.le
    linarith
  have hv_le : v ≤ v₀ := by
    have hα_eq : ∀ l : Fin (d - 1), α l = (c l / (d : ℂ))⁻¹ / ((d : ℂ) * μ₁) := fun l => by
      dsimp [α]
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd_ne, hμ₁_ne, hcrit_nz l]
    have hv_bound : v ≤ 64 * K ^ 2 * empiricalVariance (Q d) := by
      dsimp [v]
      simp_rw [hα_eq]
      rw [hu_var_eq]
      exact avg_alpha_var_le hn_pos (fun l => c l / (d : ℂ)) hK
        (fun l => (hu_bounds l).1) hcent_lo hdμ_lo (by rwa [← hu_var_eq])
    have hε_v0 : ε ≤ v₀ / (64 * K ^ 2) := min_le_right _ _
    have h64 : (64 * K ^ 2) * (v₀ / (64 * K ^ 2)) = v₀ := by
      field_simp [show K ≠ 0 by linarith]
    nlinarith [show (0 : ℝ) < 64 * K ^ 2 by positivity]
  have hv_pos : 0 < v := by
    have hv_nn : 0 ≤ v := mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine lt_of_le_of_ne hv_nn fun h0 => ?_
    have hsum0 : ∑ l : Fin (d - 1), ‖α l - 1‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h0.symm).resolve_left (inv_ne_zero hn_pos.ne')
    have hall1 : ∀ l : Fin (d - 1), α l = 1 := fun l => by
      have hsq0 : ‖α l - 1‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 l (Finset.mem_univ l)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    apply hQd_ne
    rw [extremal_form_iff_coincident_critical d hd2 (Q d) (hQnorm d hd2).1]
    refine ⟨μ₁⁻¹, fun z hz => ?_⟩
    have hz_mem : z ∈ criticalCopies (Q d) := (Polynomial.mem_roots hQ'_ne).mpr hz
    rw [← hc_multiset, Multiset.mem_coe, List.mem_ofFn] at hz_mem
    rcases hz_mem with ⟨l, rfl⟩
    have h1 : (c l)⁻¹ = μ₁ := by
      have := hall1 l; dsimp [α] at this; rwa [div_eq_one_iff_eq hμ₁_ne] at this
    rw [← h1, inv_inv]
  have hgt1 := hstrict d hd_d1 (Q d) (hQnorm d hd2) c hc_multiset hμ₁_ne hα_bound hv_pos hv_le
  linarith [hQdD_le d hd2]

/-! ### Part 3: Theorem 1.2(b) Weak-Convergence Point-Mass Deduction on `ℂ × ℂ` -/

/-- If a positive normalized linear functional `μ` on bounded continuous functions `ℂ × ℂ → ℝ`
    concentrates on `𝕋 × {Alim}` and vanishes on bounded functions bounded by `‖u - u₀‖²` on `𝕋`,
    then `μ = δ_{(u₀, Alim)}`. -/
theorem thm_1_2_weak_subsequence_of_concentration
    (Alim : ℂ) (μ : (ℂ × ℂ → ℝ) → ℝ)
    (hadd : ∀ φ ψ, Continuous φ → (∃ M, ∀ p, |φ p| ≤ M) → Continuous ψ → (∃ M, ∀ p, |ψ p| ≤ M) →
      μ (fun p => φ p + ψ p) = μ φ + μ ψ)
    (hsmul : ∀ (r : ℝ) φ, Continuous φ → (∃ M, ∀ p, |φ p| ≤ M) →
      μ (fun p => r * φ p) = r * μ φ)
    (hmono : ∀ φ, Continuous φ → (∃ M, ∀ p, |φ p| ≤ M) → (∀ p, 0 ≤ φ p) → 0 ≤ μ φ)
    (hone : μ (fun _ => 1) = 1)
    (hsupp : ∀ φ, Continuous φ → (∃ M, ∀ p, |φ p| ≤ M) →
      (∀ u : ℂ, ‖u‖ = 1 → φ (u, Alim) = 0) → μ φ = 0)
    (hge : ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧
      ∀ φ, Continuous φ → (∃ M, ∀ p, |φ p| ≤ M) → φ (u₀, Alim) = 0 →
        (∀ u : ℂ, ‖u‖ = 1 → |φ (u, Alim)| ≤ ‖u - u₀‖ ^ 2) → μ φ = 0) :
    ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧
      ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∃ M : ℝ, ∀ p, |φ p| ≤ M) →
        μ φ = φ (u₀, Alim) := by
  rcases hge with ⟨u₀, hu₀, hvanish⟩
  refine ⟨u₀, hu₀, fun φ hφ hφ_bdd => ?_⟩
  rcases hφ_bdd with ⟨M, hM⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM (u₀, Alim))
  have hconst_eval : ∀ c : ℝ, μ (fun _ => c) = c := fun c => by
    have h1 := hsmul c (fun _ => (1 : ℝ)) continuous_const ⟨1, fun _ => by norm_num⟩
    simp only [mul_one, hone] at h1; exact h1
  have hdiff_le : ∀ ε > 0, |μ φ - φ (u₀, Alim)| ≤ ε := by
    intro ε hε
    have hcont_at : ContinuousAt (fun u : ℂ => φ (u, Alim)) u₀ :=
      (hφ.comp (continuous_id.prodMk continuous_const)).continuousAt
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont_at ε hε
    let C : ℝ := (2 * M + 1) / δ ^ 2
    have hC_pos : 0 < C := by positivity
    let ψ : ℂ × ℂ → ℝ := fun p => min (2 * M + 1) (C * ‖p.1 - u₀‖ ^ 2)
    have hψ_cont : Continuous ψ :=
      continuous_const.min (continuous_const.mul ((continuous_norm.comp (continuous_fst.sub continuous_const)).pow 2))
    have hψ_bdd : ∃ B, ∀ p, |ψ p| ≤ B := ⟨2 * M + 1, fun p => by
      have hnn : 0 ≤ ψ p := le_min (by linarith) (by positivity)
      rw [abs_of_nonneg hnn]; exact min_le_left _ _⟩
    have hψ_zero : ψ (u₀, Alim) = 0 := by
      simp [ψ, min_eq_right (by linarith : (0 : ℝ) ≤ 2 * M + 1)]
    have hψ_bound : ∀ u : ℂ, ‖u‖ = 1 → |ψ (u, Alim)| ≤ C * ‖u - u₀‖ ^ 2 := fun u _ => by
      have hnn : 0 ≤ ψ (u, Alim) := le_min (by linarith) (by positivity)
      rw [abs_of_nonneg hnn]; exact min_le_right _ _
    have hμψ0 : μ ψ = 0 := by
      have h1 := hvanish (fun p => C⁻¹ * ψ p) (continuous_const.mul hψ_cont)
        ⟨C⁻¹ * (2 * M + 1), fun p => by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hC_pos)]
          have hnn : 0 ≤ ψ p := le_min (by linarith) (by positivity)
          rw [abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_nonneg.mpr hC_pos.le)⟩
        (by simp [hψ_zero])
        (fun u hu => by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hC_pos)]
          have hmul := mul_le_mul_of_nonneg_left (hψ_bound u hu) (inv_nonneg.mpr hC_pos.le)
          rwa [inv_mul_cancel_left₀ hC_pos.ne'] at hmul)
      rw [hsmul C⁻¹ ψ hψ_cont hψ_bdd] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hC_pos.ne')
    have hbound_circle : ∀ u : ℂ, ‖u‖ = 1 → |φ (u, Alim) - φ (u₀, Alim)| ≤ ε + ψ (u, Alim) := by
      intro u _
      by_cases hlt : ‖u - u₀‖ < δ
      · have hc := hclose (by simpa [dist_eq_norm] using hlt)
        rw [Real.dist_eq] at hc
        have hnn : 0 ≤ ψ (u, Alim) := le_min (by linarith) (by positivity)
        linarith
      · push_neg at hlt
        have h2M : |φ (u, Alim) - φ (u₀, Alim)| ≤ 2 * M := by
          have h1 := hM (u, Alim); have h2 := hM (u₀, Alim)
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
        have hC_ge : 2 * M + 1 ≤ C * ‖u - u₀‖ ^ 2 := by
          have hsq : δ ^ 2 ≤ ‖u - u₀‖ ^ 2 := by nlinarith
          have : C * δ ^ 2 = 2 * M + 1 := by dsimp [C]; field_simp [hδ.ne']
          nlinarith
        have hψ_eq : ψ (u, Alim) = 2 * M + 1 := min_eq_left hC_ge
        linarith
    have hneg_pos_part : ∀ (r : ℝ), r + max 0 (-r) = max 0 r := fun r => by
      rcases le_total r 0 with hr | hr
      · rw [max_eq_right (by linarith), max_eq_left hr]; ring
      · rw [max_eq_left (by linarith), max_eq_right hr]; ring
    have hup : μ φ - φ (u₀, Alim) ≤ ε := by
      let f₁ : ℂ × ℂ → ℝ := fun p => φ p + (-(φ (u₀, Alim) + ε))
      let f₂ : ℂ × ℂ → ℝ := fun p => (-1 : ℝ) * ψ p
      let rem : ℂ × ℂ → ℝ := fun p => f₁ p + f₂ p
      have hf₁_cont : Continuous f₁ := hφ.add continuous_const
      have hf₁_bdd : ∃ B, ∀ p, |f₁ p| ≤ B := ⟨M + |φ (u₀, Alim) + ε|, fun p => by
        have h1 := hM p; rw [abs_le] at h1 ⊢; dsimp [f₁]
        constructor <;> linarith [le_abs_self (φ (u₀, Alim) + ε), neg_abs_le (φ (u₀, Alim) + ε)]⟩
      have hf₂_cont : Continuous f₂ := continuous_const.mul hψ_cont
      have hf₂_bdd : ∃ B, ∀ p, |f₂ p| ≤ B := ⟨2 * M + 1, fun p => by
        have hnn : 0 ≤ ψ p := le_min (by linarith) (by positivity)
        dsimp [f₂]; rw [neg_one_mul, abs_neg, abs_of_nonneg hnn]; exact min_le_left _ _⟩
      have hrem_cont : Continuous rem := hf₁_cont.add hf₂_cont
      have hrem_eq : ∀ p, rem p = φ p - φ (u₀, Alim) - ε - ψ p := fun p => by dsimp [rem, f₁, f₂]; ring
      have hrem_bdd : ∃ B, ∀ p, |rem p| ≤ B := ⟨2 * M + ε + (2 * M + 1), fun p => by
        rw [hrem_eq p]
        have h1 := hM p; have h2 := hM (u₀, Alim)
        have h3 : 0 ≤ ψ p ∧ ψ p ≤ 2 * M + 1 := ⟨le_min (by linarith) (by positivity), min_le_left _ _⟩
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith⟩
      rcases hrem_bdd with ⟨B, hB⟩
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (u₀, Alim))
      let posPart : ℂ × ℂ → ℝ := fun p => max 0 (rem p)
      let negPart : ℂ × ℂ → ℝ := fun p => max 0 (-rem p)
      have hpos_cont : Continuous posPart := continuous_const.max hrem_cont
      have hpos_bdd : ∃ B', ∀ p, |posPart p| ≤ B' := ⟨B, fun p => by
        rw [abs_of_nonneg (le_max_left _ _)]; exact max_le hB0 (le_trans (le_abs_self _) (hB p))⟩
      have hneg_cont : Continuous negPart := continuous_const.max hrem_cont.neg
      have hneg_bdd : ∃ B', ∀ p, |negPart p| ≤ B' := ⟨B, fun p => by
        rw [abs_of_nonneg (le_max_left _ _)]; exact max_le hB0 (le_trans (neg_le_abs _) (hB p))⟩
      have hpos_zero : μ posPart = 0 := hsupp posPart hpos_cont hpos_bdd fun u hu => by
        have hb := hbound_circle u hu; rw [abs_le] at hb
        exact max_eq_left (by rw [hrem_eq]; linarith)
      have hneg_nn : 0 ≤ μ negPart := hmono negPart hneg_cont hneg_bdd (fun p => le_max_left _ _)
      have hdecomp : μ (fun p => rem p + negPart p) = μ posPart := by
        congr 1; ext p; exact hneg_pos_part (rem p)
      have hrem_le0 : μ rem ≤ 0 := by
        rw [hadd rem negPart hrem_cont ⟨B, hB⟩ hneg_cont hneg_bdd, hpos_zero] at hdecomp; linarith
      have hμ_rem : μ rem = μ φ - φ (u₀, Alim) - ε - μ ψ := by
        rw [show μ rem = μ (fun p => f₁ p + f₂ p) from rfl, hadd f₁ f₂ hf₁_cont hf₁_bdd hf₂_cont hf₂_bdd,
          show μ f₁ = μ (fun p => φ p + (-(φ (u₀, Alim) + ε))) from rfl,
          hadd φ (fun _ => -(φ (u₀, Alim) + ε)) hφ ⟨M, hM⟩ continuous_const ⟨|-(φ (u₀, Alim) + ε)|, fun _ => le_rfl⟩,
          hconst_eval, show μ f₂ = μ (fun p => (-1 : ℝ) * ψ p) from rfl, hsmul (-1) ψ hψ_cont hψ_bdd]
        ring
      rw [hμ_rem, hμψ0] at hrem_le0; linarith
    have hlo : φ (u₀, Alim) - μ φ ≤ ε := by
      let f₀ : ℂ × ℂ → ℝ := fun p => (-1 : ℝ) * φ p
      let f₁ : ℂ × ℂ → ℝ := fun p => (φ (u₀, Alim) - ε) + f₀ p
      let f₂ : ℂ × ℂ → ℝ := fun p => (-1 : ℝ) * ψ p
      let rem : ℂ × ℂ → ℝ := fun p => f₁ p + f₂ p
      have hf₀_cont : Continuous f₀ := continuous_const.mul hφ
      have hf₀_bdd : ∃ B, ∀ p, |f₀ p| ≤ B := ⟨M, fun p => by
        dsimp [f₀]; rw [neg_one_mul, abs_neg]; exact hM p⟩
      have hf₁_cont : Continuous f₁ := continuous_const.add hf₀_cont
      have hf₁_bdd : ∃ B, ∀ p, |f₁ p| ≤ B := ⟨|φ (u₀, Alim) - ε| + M, fun p => by
        have h1 := hM p; rw [abs_le] at h1 ⊢; dsimp [f₁, f₀]
        constructor <;> linarith [le_abs_self (φ (u₀, Alim) - ε), neg_abs_le (φ (u₀, Alim) - ε)]⟩
      have hf₂_cont : Continuous f₂ := continuous_const.mul hψ_cont
      have hf₂_bdd : ∃ B, ∀ p, |f₂ p| ≤ B := ⟨2 * M + 1, fun p => by
        have hnn : 0 ≤ ψ p := le_min (by linarith) (by positivity)
        dsimp [f₂]; rw [neg_one_mul, abs_neg, abs_of_nonneg hnn]; exact min_le_left _ _⟩
      have hrem_cont : Continuous rem := hf₁_cont.add hf₂_cont
      have hrem_eq : ∀ p, rem p = φ (u₀, Alim) - φ p - ε - ψ p := fun p => by dsimp [rem, f₁, f₀, f₂]; ring
      have hrem_bdd : ∃ B, ∀ p, |rem p| ≤ B := ⟨2 * M + ε + (2 * M + 1), fun p => by
        rw [hrem_eq p]
        have h1 := hM p; have h2 := hM (u₀, Alim)
        have h3 : 0 ≤ ψ p ∧ ψ p ≤ 2 * M + 1 := ⟨le_min (by linarith) (by positivity), min_le_left _ _⟩
        rw [abs_le] at h1 h2 ⊢; constructor <;> linarith⟩
      rcases hrem_bdd with ⟨B, hB⟩
      have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (u₀, Alim))
      let posPart : ℂ × ℂ → ℝ := fun p => max 0 (rem p)
      let negPart : ℂ × ℂ → ℝ := fun p => max 0 (-rem p)
      have hpos_cont : Continuous posPart := continuous_const.max hrem_cont
      have hpos_bdd : ∃ B', ∀ p, |posPart p| ≤ B' := ⟨B, fun p => by
        rw [abs_of_nonneg (le_max_left _ _)]; exact max_le hB0 (le_trans (le_abs_self _) (hB p))⟩
      have hneg_cont : Continuous negPart := continuous_const.max hrem_cont.neg
      have hneg_bdd : ∃ B', ∀ p, |negPart p| ≤ B' := ⟨B, fun p => by
        rw [abs_of_nonneg (le_max_left _ _)]; exact max_le hB0 (le_trans (neg_le_abs _) (hB p))⟩
      have hpos_zero : μ posPart = 0 := hsupp posPart hpos_cont hpos_bdd fun u hu => by
        have hb := hbound_circle u hu; rw [abs_le] at hb
        exact max_eq_left (by rw [hrem_eq]; linarith)
      have hneg_nn : 0 ≤ μ negPart := hmono negPart hneg_cont hneg_bdd (fun p => le_max_left _ _)
      have hdecomp : μ (fun p => rem p + negPart p) = μ posPart := by
        congr 1; ext p; exact hneg_pos_part (rem p)
      have hrem_le0 : μ rem ≤ 0 := by
        rw [hadd rem negPart hrem_cont ⟨B, hB⟩ hneg_cont hneg_bdd, hpos_zero] at hdecomp; linarith
      have hμ_rem : μ rem = φ (u₀, Alim) - μ φ - ε - μ ψ := by
        rw [show μ rem = μ (fun p => f₁ p + f₂ p) from rfl, hadd f₁ f₂ hf₁_cont hf₁_bdd hf₂_cont hf₂_bdd,
          show μ f₁ = μ (fun p => (φ (u₀, Alim) - ε) + f₀ p) from rfl,
          hadd (fun _ => φ (u₀, Alim) - ε) f₀ continuous_const ⟨|φ (u₀, Alim) - ε|, fun _ => le_rfl⟩ hf₀_cont hf₀_bdd,
          hconst_eval, show μ f₀ = μ (fun p => (-1 : ℝ) * φ p) from rfl, hsmul (-1) φ hφ ⟨M, hM⟩,
          show μ f₂ = μ (fun p => (-1 : ℝ) * ψ p) from rfl, hsmul (-1) ψ hψ_cont hψ_bdd]
        ring
      rw [hμ_rem, hμψ0] at hrem_le0; linarith
    exact abs_le.mpr ⟨by linarith, hup⟩
  by_contra hne
  have hpos : 0 < |μ φ - φ (u₀, Alim)| := abs_pos.mpr (sub_ne_zero.mpr hne)
  linarith [hdiff_le (|μ φ - φ (u₀, Alim)| / 2) (half_pos hpos)]

end DualSmale.Proofs
end
end
