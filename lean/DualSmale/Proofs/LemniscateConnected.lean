/-
DualSmale — unconditional proof of connectedness of polynomial sublevel lemniscates above all critical values.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Arg

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set
open scoped Topology BigOperators Classical unitInterval

/-! ### Part 1: Elementary Complex & Polynomial Helpers -/

private lemma abs_sub_one_le_abs_pow_sub_one {r : ℝ} (hr : 0 ≤ r) {d : ℕ} (hd : 1 ≤ d) :
    |r - 1| ≤ |r ^ d - 1| := by
  have hgeom : r ^ d - 1 = (r - 1) * ∑ j ∈ Finset.range d, r ^ j := by
    simpa [mul_comm] using (geom_sum_mul r d).symm
  have hsum_ge1 : 1 ≤ ∑ j ∈ Finset.range d, r ^ j := by
    have h0mem : 0 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
    have hsingle : r ^ 0 ≤ ∑ j ∈ Finset.range d, r ^ j :=
      Finset.single_le_sum (f := fun j : ℕ => r ^ j) (fun j _ => pow_nonneg hr j) h0mem
    simpa using hsingle
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range d, r ^ j := by linarith
  rw [hgeom, abs_mul, abs_of_nonneg hsum_nn]
  nlinarith [abs_nonneg (r - 1)]

private lemma norm_exp_I_sub_one_eq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ)))) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2
    push_cast
    ring
  have hsin : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) -
      Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      2 * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    have h1 : Complex.I * ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
    have h2 : -(((θ / 2 : ℝ) : ℂ) * Complex.I) = ((-(θ / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hexp, hsin, norm_mul, norm_mul, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [hunit, one_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_exp_I_sub_exp_I_le (α β : ℝ) :
    ‖Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ))‖ ≤ |α - β| := by
  have hfac : Complex.exp (Complex.I * (α : ℂ)) - Complex.exp (Complex.I * (β : ℂ)) =
      Complex.exp (Complex.I * (β : ℂ)) * (Complex.exp (Complex.I * ((α - β : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul]
  have hunit : ‖Complex.exp (Complex.I * (β : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [hunit, one_mul, norm_exp_I_sub_one_eq]
  have hsin : |Real.sin ((α - β) / 2)| ≤ |(α - β) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

private lemma norm_exp_I_sub_one_ge_of_abs_le_pi {ψ : ℝ} (hψ : |ψ| ≤ Real.pi) :
    (2 / Real.pi) * |ψ| ≤ ‖Complex.exp (Complex.I * (ψ : ℂ)) - 1‖ := by
  rw [norm_exp_I_sub_one_eq]
  have hhalf : |ψ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin : (2 / Real.pi) * |ψ / 2| ≤ |Real.sin (ψ / 2)| := by
    rcases le_or_gt 0 (ψ / 2) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hhalf ⊢
      have h1 := Real.mul_le_sin hpos hhalf
      have hnn : 0 ≤ Real.sin (ψ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith)
      rwa [abs_of_nonneg hnn]
    · have hpos : 0 ≤ -(ψ / 2) := by linarith
      have hle : -(ψ / 2) ≤ Real.pi / 2 := by rw [abs_of_neg hneg] at hhalf; exact hhalf
      have h1 := Real.mul_le_sin hpos hle
      have hnn : 0 ≤ Real.sin (-(ψ / 2)) := Real.sin_nonneg_of_nonneg_of_le_pi hpos (by linarith)
      rw [abs_of_neg hneg, ← abs_neg, ← Real.sin_neg, abs_of_nonneg hnn]
      exact h1
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

private lemma poly_eval_tail_bound {d : ℕ} (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖P.eval z - P.leadingCoeff * z ^ d‖ ≤ B * ‖z‖ ^ (d - 1) := by
  set B : ℝ := ∑ j ∈ Finset.range d, ‖P.coeff j‖
  refine ⟨B, Finset.sum_nonneg (fun j _ => norm_nonneg _), ?_⟩
  intro z hz1
  have hsum : P.eval z = ∑ j ∈ Finset.range (d + 1), P.coeff j * z ^ j :=
    Polynomial.eval_eq_sum_range' (p := P) (by omega) z
  rw [hsum, Finset.sum_range_succ, ← hdeg, ← Polynomial.leadingCoeff, hdeg, add_sub_cancel_right]
  calc
    ‖∑ j ∈ Finset.range d, P.coeff j * z ^ j‖
        ≤ ∑ j ∈ Finset.range d, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j‖ * ‖z‖ ^ (d - 1) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjd : j ≤ d - 1 := by
            have := Finset.mem_range.mp hj
            omega
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hjd) (norm_nonneg _)
    _ = B * ‖z‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm

private lemma maxCritValue_props {d : ℕ} (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d) :
    0 ≤ maxCritValue P ∧ ∀ c ∈ criticalPoints P, ‖P.eval c‖ ≤ maxCritValue P := by
  have hset := criticalPoints_eq_coe_finset hd hdeg
  have hne : (criticalPointFinset P).Nonempty := criticalPointFinset_nonempty hd hdeg
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
    Finset.exists_max_image (criticalPointFinset P) (fun c : ℂ => ‖P.eval c‖) hne
  have hc₀S : c₀ ∈ criticalPoints P := by rw [hset]; exact hc₀_mem
  have hgr : IsGreatest ((fun c : ℂ => ‖P.eval c‖) '' criticalPoints P) ‖P.eval c₀‖ :=
    ⟨⟨c₀, hc₀S, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; rw [hset] at hc; exact hc₀_max c hc⟩
  have hsup : maxCritValue P = ‖P.eval c₀‖ := hgr.csSup_eq
  exact ⟨by rw [hsup]; exact norm_nonneg _,
    fun c hc => by rw [hsup]; rw [hset] at hc; exact hc₀_max c hc⟩

private lemma card_fiber_eq_deg {d : ℕ} (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (w : ℂ) (hw : maxCritValue P < ‖w‖) :
    (P - C w).roots.toFinset.card = d ∧
    ∀ z : ℂ, z ∈ (P - C w).roots.toFinset ↔ P.eval z = w := by
  have hdeg_sub : (P - C w).natDegree = d := by
    have hlt : (C w).natDegree < P.natDegree := by
      rw [Polynomial.natDegree_C, hdeg]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg]
  have hne : P - C w ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg_sub; omega
  have hmem : ∀ z : ℂ, z ∈ (P - C w).roots.toFinset ↔ P.eval z = w := by
    intro z
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
      Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
  have hsp : (P - C w).Splits := IsAlgClosed.splits (P - C w)
  have hcard_roots : (P - C w).roots.card = d := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsp, hdeg_sub]
  -- Every root of P - C w is simple because P'(z) ≠ 0 whenever ‖P(z)‖ > maxCritValue P
  have hnodup : (P - C w).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [Polynomial.count_roots]
    by_contra hgt
    push Not at hgt
    have hge2 : 2 ≤ (P - C w).rootMultiplicity z := by omega
    have hdvd : (X - C z) ^ 2 ∣ (P - C w) :=
      dvd_trans (pow_dvd_pow (X - C z) hge2) (Polynomial.pow_rootMultiplicity_dvd (P - C w) z)
    rcases hdvd with ⟨Q, hQ⟩
    have hP_eval : P.eval z = w := by
      have h0 := congr_arg (fun p : ℂ[X] => p.eval z) hQ
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_mul] at h0
      exact sub_eq_zero.mp h0
    have hP'_eval : P.derivative.eval z = 0 := by
      have hderiv := congr_arg Polynomial.derivative hQ
      rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_mul,
        Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, mul_one] at hderiv
      have hev := congr_arg (fun p : ℂ[X] => p.eval z) hderiv
      simp at hev
      exact hev
    have hcrit_le := (maxCritValue_props hd P hdeg).2 z hP'_eval
    rw [hP_eval] at hcrit_le
    linarith
  have hcard_fin : (P - C w).roots.toFinset.card = d := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  exact ⟨hcard_fin, hmem⟩

/-! ### Part 2: Component Boundary & Covering-Map Monodromy -/

/-- Every connected component of `U = {|P| < T}` meets `{r₁ < |P| < T}` when `r₁ < T`. -/
private lemma lemniscate_component_meets_annulus {d : ℕ} (hd : 2 ≤ d) (P : ℂ[X])
    (hdeg : P.natDegree = d) {T r₁ : ℝ} (hr₁ : r₁ < T)
    (x : ℂ) (hx : ‖P.eval x‖ < T) :
    ∃ y ∈ connectedComponentIn {z : ℂ | ‖P.eval z‖ < T} x, r₁ < ‖P.eval y‖ := by
  set U : Set ℂ := {z : ℂ | ‖P.eval z‖ < T}
  set C : Set ℂ := connectedComponentIn U x
  have hU_open : IsOpen U := isOpen_lt (continuous_norm.comp P.continuous) continuous_const
  have hC_open : IsOpen C := hU_open.connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  -- U is bounded since ‖P(z)‖ → ∞ as ‖z‖ → ∞
  have hP_proper : ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ z : ℂ, R₀ ≤ ‖z‖ → T ≤ ‖P.eval z‖ := by
    obtain ⟨B, hB, htail⟩ := poly_eval_tail_bound hd P hdeg
    have hP_ne0 : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
    have ha_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne0)
    set R₀ : ℝ := max 1 (max ((2 * B + 1) / ‖P.leadingCoeff‖) ((2 * max T 0 + 1) / ‖P.leadingCoeff‖))
    refine ⟨R₀, by positivity, ?_⟩
    intro z hz
    have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_left _ _) hz
    have hz_B : (2 * B + 1) / ‖P.leadingCoeff‖ ≤ ‖z‖ :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
    have hz_T : (2 * max T 0 + 1) / ‖P.leadingCoeff‖ ≤ ‖z‖ :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
    have htri : ‖P.leadingCoeff‖ * ‖z‖ ^ d - B * ‖z‖ ^ (d - 1) ≤ ‖P.eval z‖ := by
      have h1 : ‖P.leadingCoeff * z ^ d‖ - ‖P.eval z - P.leadingCoeff * z ^ d‖ ≤ ‖P.eval z‖ := by
        have := norm_sub_norm_le (P.leadingCoeff * z ^ d) (P.leadingCoeff * z ^ d - P.eval z)
        rw [sub_sub_cancel, norm_sub_rev] at this
        exact this
      rw [norm_mul, norm_pow] at h1
      linarith [htail z hz1]
    have hpow : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hB_half : B ≤ (‖P.leadingCoeff‖ / 2) * ‖z‖ := by
      have := (div_le_iff₀ ha_pos).mp hz_B
      linarith
    have h1 : (‖P.leadingCoeff‖ / 2) * ‖z‖ ^ d ≤ ‖P.leadingCoeff‖ * ‖z‖ ^ d - B * ‖z‖ ^ (d - 1) := by
      rw [hpow]
      have hnn : 0 ≤ ‖z‖ ^ (d - 1) := by positivity
      have := mul_le_mul_of_nonneg_right hB_half hnn
      linarith
    have hzd_ge : ‖z‖ ≤ ‖z‖ ^ d := by
      simpa using pow_le_pow_right₀ hz1 (by omega : 1 ≤ d)
    have hT_le : T ≤ (‖P.leadingCoeff‖ / 2) * ‖z‖ := by
      have := (div_le_iff₀ ha_pos).mp hz_T
      linarith [le_max_left T 0]
    have h2 : (‖P.leadingCoeff‖ / 2) * ‖z‖ ≤ (‖P.leadingCoeff‖ / 2) * ‖z‖ ^ d :=
      mul_le_mul_of_nonneg_left hzd_ge (by positivity)
    linarith
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := hP_proper
  -- C ≠ univ because points with norm ≥ R₀ are outside U
  have hC_ne_univ : C ≠ Set.univ := by
    intro huniv
    have hmem : (R₀ : ℂ) ∈ C := by rw [huniv]; trivial
    have hU : (R₀ : ℂ) ∈ U := connectedComponentIn_subset U x hmem
    have hge := hR₀ (R₀ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR₀_pos)])
    exact not_le_of_gt hU hge
  -- frontier C is nonempty because ℂ is connected
  have hfr_ne : (frontier C).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hC_closed : IsClosed C := by
      rw [← closure_subset_iff_isClosed]
      intro z hz
      by_contra hzC
      have hmem : z ∈ frontier C := ⟨hz, by rwa [hC_open.interior_eq]⟩
      rw [hempty] at hmem
      exact hmem
    have hclopen : IsClopen C := ⟨hC_closed, hC_open⟩
    rcases isClopen_iff.mp hclopen with h0 | huniv
    · rw [h0] at hxC; exact hxC
    · exact hC_ne_univ huniv
  obtain ⟨b, hb_fr⟩ := hfr_ne
  have hb_cl : b ∈ closure C := hb_fr.1
  have hb_notC : b ∉ C := by have h := hb_fr.2; rwa [hC_open.interior_eq] at h
  have hb_notU : b ∉ U := by
    intro hbU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open b hbU
    obtain ⟨y, hyC, hy_ball⟩ := Metric.mem_closure_iff.mp hb_cl ε hε
    have hy_in_ball : y ∈ Metric.ball b ε := by simpa [Metric.mem_ball, dist_comm] using hy_ball
    have hb_in_ball : b ∈ Metric.ball b ε := Metric.mem_ball_self hε
    have hsub : Metric.ball b ε ⊆ connectedComponentIn U y :=
      (convex_ball b ε).isPreconnected.subset_connectedComponentIn hy_in_ball hball
    have hCy : C = connectedComponentIn U y := connectedComponentIn_eq hyC
    rw [← hCy] at hsub
    exact hb_notC (hsub hb_in_ball)
  have hb_geT : T ≤ ‖P.eval b‖ := not_lt.mp hb_notU
  -- Since r₁ < T ≤ ‖P(b)‖ and b ∈ closure C, open set {r₁ < ‖P‖} meets C
  have hopen_gt : IsOpen {z : ℂ | r₁ < ‖P.eval z‖} :=
    isOpen_lt continuous_const (continuous_norm.comp P.continuous)
  have hb_gt : b ∈ {z : ℂ | r₁ < ‖P.eval z‖} := lt_of_lt_of_le hr₁ hb_geT
  obtain ⟨y, hy_gt, hyC⟩ := mem_closure_iff.mp hb_cl _ hopen_gt hb_gt
  exact ⟨y, hyC, hy_gt⟩

/-- Large-radius localization of `P(z) = R * exp(2π i t)` into `d` pairwise-disjoint open balls
    around the `d` model roots `ζ_k(t)`. -/
private lemma large_radius_model_balls {d : ℕ} (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (T : ℝ) :
    ∃ (Rbig ρ θ₀ : ℝ),
      max T 1 < Rbig ∧ 0 < ρ ∧
      (∀ (k : Fin d) (t : ℝ),
        let ζ : Fin d → ℝ → ℂ := fun k t =>
          (ρ : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi * ((k.1 : ℝ) + t) - θ₀) / (d : ℝ) : ℝ) : ℂ))
        P.leadingCoeff * (ζ k t) ^ d = (Rbig : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) ∧
      (∀ (j k : Fin d) (t : ℝ), j ≠ k →
        let ζ : Fin d → ℝ → ℂ := fun k t =>
          (ρ : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi * ((k.1 : ℝ) + t) - θ₀) / (d : ℝ) : ℝ) : ℂ))
        2 * (ρ / (d : ℝ)) < ‖ζ j t - ζ k t‖) ∧
      (∀ (t : ℝ) (z : ℂ), P.eval z = (Rbig : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) →
        let ζ : Fin d → ℝ → ℂ := fun k t =>
          (ρ : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi * ((k.1 : ℝ) + t) - θ₀) / (d : ℝ) : ℝ) : ℂ))
        ∃ k : Fin d, ‖z - ζ k t‖ < ρ / (d : ℝ)) := by
  have hP_ne0 : P ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have ha_ne0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne0
  have ha_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr ha_ne0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨B, hB_nn, htail⟩ := poly_eval_tail_bound hd P hdeg
  -- Choose Rz ≥ 1 so large that for ‖z‖ ≥ Rz, B * ‖z‖^(d-1) ≤ (‖a‖ / (40 d)) * ‖z‖^d
  set Rz : ℝ := max 1 ((40 * (d : ℝ) * B + 1) / ‖P.leadingCoeff‖)
  have hRz_ge1 : 1 ≤ Rz := le_max_left _ _
  have hRz_pos : 0 < Rz := lt_of_lt_of_le zero_lt_one hRz_ge1
  -- Choose M_inner = max of ‖P(z)‖ on ‖z‖ ≤ Rz (bounded by ∑_{j ≤ d} ‖coeff j‖ * Rz^j)
  set M_in : ℝ := ∑ j ∈ Finset.range (d + 1), ‖P.coeff j‖ * Rz ^ j
  have hM_in_bound : ∀ z : ℂ, ‖z‖ ≤ Rz → ‖P.eval z‖ ≤ M_in := by
    intro z hz
    have hsum : P.eval z = ∑ j ∈ Finset.range (d + 1), P.coeff j * z ^ j :=
      Polynomial.eval_eq_sum_range' (p := P) (by omega) z
    rw [hsum]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
    intro j _
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz j) (norm_nonneg _)
  set Rbig : ℝ := max (max T 1) M_in + 1
  have hRbig_gt : max T 1 < Rbig := by dsimp [Rbig]; linarith [le_max_left (max T 1) M_in]
  have hRbig_gt_Min : M_in < Rbig := by dsimp [Rbig]; linarith [le_max_right (max T 1) M_in]
  have hRbig_pos : 0 < Rbig := lt_of_le_of_lt (le_trans zero_le_one (le_max_right T 1)) hRbig_gt
  set ρ : ℝ := (Rbig / ‖P.leadingCoeff‖) ^ (1 / (d : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (div_pos hRbig_pos ha_pos) _
  have hρ_pow : ρ ^ d = Rbig / ‖P.leadingCoeff‖ := by
    dsimp [ρ]; rw [one_div]
    exact Real.rpow_inv_natCast_pow (le_of_lt (div_pos hRbig_pos ha_pos)) (by omega)
  set θ₀ : ℝ := Complex.arg P.leadingCoeff
  have ha_polar : P.leadingCoeff = (‖P.leadingCoeff‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I P.leadingCoeff
    rw [mul_comm Complex.I (θ₀ : ℂ)]
    exact h.symm
  refine ⟨Rbig, ρ, θ₀, hRbig_gt, hρ_pos, ?_, ?_, ?_⟩
  · -- Model identity a_d * (ζ k t)^d = Rbig * exp(2π i t)
    intro k t
    dsimp only
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hρC : ((ρ : ℂ) ^ d) = ((Rbig / ‖P.leadingCoeff‖ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, hρ_pow]
    rw [hρC]
    conv_lhs => arg 1; rw [ha_polar]
    have hmul_arg :
        Complex.I * (θ₀ : ℂ) + (d : ℂ) * (Complex.I * (((2 * Real.pi * ((k.1 : ℝ) + t) - θ₀) / (d : ℝ) : ℝ) : ℂ)) =
          2 * Real.pi * Complex.I * (t : ℂ) + (k.1 : ℂ) * (2 * Real.pi * Complex.I) := by
      have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hdC]
      ring
    calc
      ((‖P.leadingCoeff‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))) *
          (((Rbig / ‖P.leadingCoeff‖ : ℝ) : ℂ) *
            Complex.exp ((d : ℂ) * (Complex.I * (((2 * Real.pi * ((k.1 : ℝ) + t) - θ₀) / (d : ℝ) : ℝ) : ℂ))))
          = ((‖P.leadingCoeff‖ : ℂ) * ((Rbig / ‖P.leadingCoeff‖ : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (θ₀ : ℂ)) *
                Complex.exp ((d : ℂ) * (Complex.I * (((2 * Real.pi * ((k.1 : ℝ) + t) - θ₀) / (d : ℝ) : ℝ) : ℂ)))) := by
            ring
      _ = (Rbig : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) + (k.1 : ℂ) * (2 * Real.pi * Complex.I)) := by
            rw [← Complex.exp_add, hmul_arg]
            congr 1
            push_cast
            have haC : (‖P.leadingCoeff‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
            field_simp [haC]
      _ = (Rbig : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
            rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  · -- Pairwise separation > 2 * ρ / d
    intro j k t hjk
    dsimp only
    set αj : ℝ := (2 * Real.pi * ((j.1 : ℝ) + t) - θ₀) / (d : ℝ)
    set αk : ℝ := (2 * Real.pi * ((k.1 : ℝ) + t) - θ₀) / (d : ℝ)
    have hdiff_eq : (ρ : ℂ) * Complex.exp (Complex.I * (αj : ℂ)) -
        (ρ : ℂ) * Complex.exp (Complex.I * (αk : ℂ)) =
        (ρ : ℂ) * Complex.exp (Complex.I * (αk : ℂ)) *
          (Complex.exp (Complex.I * ((αj - αk : ℝ) : ℂ)) - 1) := by
      have hexp_eq : Complex.exp (Complex.I * (αj : ℂ)) =
          Complex.exp (Complex.I * (αk : ℂ) + Complex.I * ((αj - αk : ℝ) : ℂ)) := by
        congr 1; push_cast; ring
      rw [mul_sub, mul_one, mul_assoc, ← Complex.exp_add, ← hexp_eq]
    rw [hdiff_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos)]
    have hunit : ‖Complex.exp (Complex.I * (αk : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [hunit, mul_one, norm_exp_I_sub_one_eq]
    have hα_diff : (αj - αk) / 2 = Real.pi * (((j.1 : ℝ) - (k.1 : ℝ)) / (d : ℝ)) := by
      dsimp [αj, αk]; field_simp [ne_of_gt hd_pos]; ring
    rw [hα_diff]
    -- Show 1 / d < |sin(π * (j - k) / d)|
    have hsin_gt : 1 / (d : ℝ) < |Real.sin (Real.pi * (((j.1 : ℝ) - (k.1 : ℝ)) / (d : ℝ)))| := by
      set m : ℕ := if j.1 < k.1 then k.1 - j.1 else j.1 - k.1
      have hm_pos : 1 ≤ m := by
        dsimp [m]
        split_ifs with hlt
        · omega
        · have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
          omega
      have hm_lt : m < d := by
        dsimp [m]
        split_ifs <;> omega
      have habs_sin : |Real.sin (Real.pi * (((j.1 : ℝ) - (k.1 : ℝ)) / (d : ℝ)))| =
          Real.sin (Real.pi * ((m : ℝ) / (d : ℝ))) := by
        have harg_pos : 0 < Real.pi * ((m : ℝ) / (d : ℝ)) := by
          have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        have harg_lt : Real.pi * ((m : ℝ) / (d : ℝ)) < Real.pi := by
          have h1 : (m : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (Nat.cast_lt.mpr hm_lt)
          nlinarith [Real.pi_pos]
        have hsin_pos : 0 < Real.sin (Real.pi * ((m : ℝ) / (d : ℝ))) :=
          Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
        dsimp [m] at hsin_pos ⊢
        split_ifs with hlt
        · simp only [hlt, ↓reduceIte] at hsin_pos
          have hsub : ((j.1 : ℝ) - (k.1 : ℝ)) = -((k.1 - j.1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (le_of_lt hlt)]; ring
          rw [hsub, neg_div, mul_neg, Real.sin_neg, abs_neg, abs_of_pos hsin_pos]
        · simp only [hlt, ↓reduceIte] at hsin_pos
          have hle : k.1 ≤ j.1 := Nat.le_of_not_lt hlt
          have hsub : ((j.1 : ℝ) - (k.1 : ℝ)) = ((j.1 - k.1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hle]
          rw [hsub, abs_of_pos hsin_pos]
      rw [habs_sin]
      set q : ℕ := min m (d - m)
      have hq_pos : 1 ≤ q := by omega
      have hq_le : 2 * q ≤ d := by omega
      have hsin_sym : Real.sin (Real.pi * ((m : ℝ) / (d : ℝ))) =
          Real.sin (Real.pi * ((q : ℝ) / (d : ℝ))) := by
        dsimp [q]
        rcases le_or_gt m (d - m) with hle | hgt
        · rw [min_eq_left hle]
        · rw [min_eq_right (le_of_lt hgt)]
          have hrew : Real.pi * (((d - m : ℕ) : ℝ) / (d : ℝ)) =
              Real.pi - Real.pi * ((m : ℝ) / (d : ℝ)) := by
            rw [Nat.cast_sub (le_of_lt hm_lt)]
            field_simp [ne_of_gt hd_pos]
          rw [hrew, Real.sin_pi_sub]
      rw [hsin_sym]
      have hq_arg_nn : 0 ≤ Real.pi * ((q : ℝ) / (d : ℝ)) := by positivity
      have hq_arg_le : Real.pi * ((q : ℝ) / (d : ℝ)) ≤ Real.pi / 2 := by
        have h1 : (q : ℝ) / (d : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
          have : (2 * q : ℝ) ≤ (d : ℝ) := by exact_mod_cast hq_le
          linarith
        nlinarith [Real.pi_pos]
      have hmul_sin := Real.mul_le_sin hq_arg_nn hq_arg_le
      have hLHS : 2 / Real.pi * (Real.pi * ((q : ℝ) / (d : ℝ))) = 2 * (q : ℝ) / (d : ℝ) := by
        field_simp [ne_of_gt Real.pi_pos]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_pos
      have hgt1 : 1 / (d : ℝ) < 2 * (q : ℝ) / (d : ℝ) := by
        apply div_lt_div_of_pos_right _ hd_pos
        linarith
      linarith
    have hmul := mul_lt_mul_of_pos_left hsin_gt (by positivity : 0 < 2 * ρ)
    have hLHS_eq : 2 * (ρ / (d : ℝ)) = 2 * ρ * (1 / (d : ℝ)) := by ring
    linarith
  · -- Localization: every solution of P(z) = Rbig * exp(2π i t) lies in some ball B(ζ k t, ρ / d)
    intro t z hz
    dsimp only
    have hPz_norm : ‖P.eval z‖ = Rbig := by
      rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRbig_pos)]
      have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
        have hrew : 2 * Real.pi * Complex.I * (t : ℂ) = (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hrew, Complex.norm_exp]
        simp
      rw [hunit, mul_one]
    -- Show Rz < ‖z‖ (so 1 ≤ ‖z‖)
    have hz_gt_Rz : Rz < ‖z‖ := by
      by_contra hle
      have hbound := hM_in_bound z (not_lt.mp hle)
      rw [hPz_norm] at hbound
      linarith
    have hz1 : 1 ≤ ‖z‖ := le_trans hRz_ge1 (le_of_lt hz_gt_Rz)
    -- Show ‖P(z) - a_d * z^d‖ ≤ (1 / (20 d)) * Rbig
    have htail_small : ‖P.eval z - P.leadingCoeff * z ^ d‖ ≤ Rbig / (20 * (d : ℝ)) := by
      have h1 := htail z hz1
      have hB_le : B ≤ (‖P.leadingCoeff‖ / (40 * (d : ℝ))) * ‖z‖ := by
        have hRz_B : (40 * (d : ℝ) * B + 1) / ‖P.leadingCoeff‖ ≤ ‖z‖ :=
          le_trans (le_max_right _ _) (le_of_lt hz_gt_Rz)
        have hmul := (div_le_iff₀ ha_pos).mp hRz_B
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 40 * (d : ℝ))]
        linarith
      have hpow : ‖z‖ ^ d = ‖z‖ * ‖z‖ ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have h2 : B * ‖z‖ ^ (d - 1) ≤ (‖P.leadingCoeff‖ / (40 * (d : ℝ))) * ‖z‖ ^ d := by
        rw [hpow]
        have := mul_le_mul_of_nonneg_right hB_le (pow_nonneg (norm_nonneg z) (d - 1))
        linarith
      have h3 : ‖P.eval z - P.leadingCoeff * z ^ d‖ ≤ (1 / (40 * (d : ℝ))) * (‖P.leadingCoeff‖ * ‖z‖ ^ d) := by
        have hrew : (‖P.leadingCoeff‖ / (40 * (d : ℝ))) * ‖z‖ ^ d =
            (1 / (40 * (d : ℝ))) * (‖P.leadingCoeff‖ * ‖z‖ ^ d) := by ring
        linarith
      have htri : ‖P.leadingCoeff‖ * ‖z‖ ^ d - ‖P.eval z - P.leadingCoeff * z ^ d‖ ≤ Rbig := by
        have hsub := norm_sub_norm_le (P.leadingCoeff * z ^ d) (P.leadingCoeff * z ^ d - P.eval z)
        rw [sub_sub_cancel, norm_sub_rev, hPz_norm, norm_mul, norm_pow] at hsub
        exact hsub
      have h40 : 1 - 1 / (40 * (d : ℝ)) ≥ 1 / 2 := by
        have : (1 / (40 * (d : ℝ)) : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        linarith
      have hlead_le : ‖P.leadingCoeff‖ * ‖z‖ ^ d ≤ 2 * Rbig := by
        nlinarith [h3, htri, h40, mul_nonneg (le_of_lt ha_pos) (pow_nonneg (norm_nonneg z) d)]
      have hfinal : (1 / (40 * (d : ℝ))) * (‖P.leadingCoeff‖ * ‖z‖ ^ d) ≤ (1 / (40 * (d : ℝ))) * (2 * Rbig) :=
        mul_le_mul_of_nonneg_left hlead_le (by positivity)
      have hrew : (1 / (40 * (d : ℝ))) * (2 * Rbig) = Rbig / (20 * (d : ℝ)) := by ring
      linarith
    -- Define w = z / ζ 0 t; then ‖w^d - 1‖ ≤ 1 / (20 d)
    set ζ0 : ℂ := (ρ : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi * t - θ₀) / (d : ℝ) : ℝ) : ℂ))
    have hζ0_norm : ‖ζ0‖ = ρ := by
      dsimp [ζ0]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos), Complex.norm_exp]
      simp
    have hζ0_ne0 : ζ0 ≠ 0 := norm_pos_iff.mp (by rw [hζ0_norm]; exact hρ_pos)
    have hζ0_pow : P.leadingCoeff * ζ0 ^ d = (Rbig : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
      dsimp [ζ0]
      rw [mul_pow, ← Complex.exp_nat_mul]
      have hρC : ((ρ : ℂ) ^ d) = ((Rbig / ‖P.leadingCoeff‖ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, hρ_pow]
      rw [hρC]
      conv_lhs => arg 1; rw [ha_polar]
      have hmul_arg :
          Complex.I * (θ₀ : ℂ) + (d : ℂ) * (Complex.I * (((2 * Real.pi * t - θ₀) / (d : ℝ) : ℝ) : ℂ)) =
            2 * Real.pi * Complex.I * (t : ℂ) := by
        have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hdC]; ring
      calc
        ((‖P.leadingCoeff‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))) *
            (((Rbig / ‖P.leadingCoeff‖ : ℝ) : ℂ) *
              Complex.exp ((d : ℂ) * (Complex.I * (((2 * Real.pi * t - θ₀) / (d : ℝ) : ℝ) : ℂ))))
            = ((‖P.leadingCoeff‖ : ℂ) * ((Rbig / ‖P.leadingCoeff‖ : ℝ) : ℂ)) *
                (Complex.exp (Complex.I * (θ₀ : ℂ)) *
                  Complex.exp ((d : ℂ) * (Complex.I * (((2 * Real.pi * t - θ₀) / (d : ℝ) : ℝ) : ℂ)))) := by
              ring
        _ = (Rbig : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
              rw [← Complex.exp_add, hmul_arg]
              congr 1; push_cast
              have haC : (‖P.leadingCoeff‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha_pos)
              field_simp [haC]
    set w : ℂ := z / ζ0
    have hwd_close : ‖w ^ d - 1‖ ≤ 1 / (20 * (d : ℝ)) := by
      have hwd_sub : w ^ d - 1 = (P.leadingCoeff * z ^ d - P.eval z) / (P.leadingCoeff * ζ0 ^ d) := by
        dsimp [w]
        rw [hz, ← hζ0_pow, div_pow]
        have hden : P.leadingCoeff * ζ0 ^ d ≠ 0 := mul_ne_zero ha_ne0 (pow_ne_zero d hζ0_ne0)
        field_simp [hden, pow_ne_zero d hζ0_ne0, ha_ne0]
      rw [hwd_sub, norm_div, norm_sub_rev, hζ0_pow]
      have hden_norm : ‖(Rbig : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = Rbig := by
        rw [← hz, hPz_norm]
      rw [hden_norm]
      have h1 := div_le_div_of_nonneg_right htail_small (le_of_lt hRbig_pos)
      have h2 : Rbig / (20 * (d : ℝ)) / Rbig = 1 / (20 * (d : ℝ)) := by
        field_simp [ne_of_gt hRbig_pos]
      linarith
    have hwd_norm_close : |‖w‖ ^ d - 1| ≤ 1 / (20 * (d : ℝ)) := by
      have h1 : |‖w ^ d‖ - ‖(1 : ℂ)‖| ≤ ‖w ^ d - 1‖ := abs_norm_sub_norm_le (w ^ d) 1
      rw [norm_pow, norm_one] at h1
      exact le_trans h1 hwd_close
    have hw_norm_close : |‖w‖ - 1| ≤ 1 / (20 * (d : ℝ)) :=
      le_trans (abs_sub_one_le_abs_pow_sub_one (norm_nonneg w) (by omega)) hwd_norm_close
    have hwd_ge_half : (1 / 2 : ℝ) ≤ ‖w‖ ^ d := by
      have h1 := (abs_le.mp hwd_norm_close).1
      have h2 : (1 / (20 * (d : ℝ)) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      linarith
    have hw_pos : 0 < ‖w‖ := by
      by_contra hle
      have hw0 : ‖w‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg w)
      rw [hw0, zero_pow (by omega)] at hwd_ge_half
      norm_num at hwd_ge_half
    -- Angular localization via φ = arg w
    set φ : ℝ := Complex.arg w
    have hw_polar : w = (‖w‖ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
      have h := Complex.norm_mul_exp_arg_mul_I w
      rw [mul_comm Complex.I (φ : ℂ)]
      exact h.symm
    set m : ℤ := ⌊((d : ℝ) * φ + Real.pi) / (2 * Real.pi)⌋
    set ψ : ℝ := (d : ℝ) * φ - 2 * Real.pi * (m : ℝ)
    have hψ_le_pi : |ψ| ≤ Real.pi := by
      have hfl := Int.floor_le (((d : ℝ) * φ + Real.pi) / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (((d : ℝ) * φ + Real.pi) / (2 * Real.pi))
      have h2pi : 0 < 2 * Real.pi := by positivity
      have h1 := (le_div_iff₀ h2pi).mp hfl
      have h2 := (div_lt_iff₀ h2pi).mp hlt
      rw [abs_le]
      dsimp [ψ]
      constructor <;> linarith
    have hexp_ψ_close : ‖Complex.exp (Complex.I * (ψ : ℂ)) - 1‖ ≤ 1 / (5 * (d : ℝ)) := by
      have hexp_eq : Complex.exp (Complex.I * (ψ : ℂ)) = w ^ d / ((‖w‖ ^ d : ℝ) : ℂ) := by
        have hwd_pol : w ^ d = ((‖w‖ ^ d : ℝ) : ℂ) * Complex.exp (Complex.I * (((d : ℝ) * φ : ℝ) : ℂ)) := by
          conv_lhs => rw [hw_polar]
          rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
          congr 2; push_cast; ring
        rw [hwd_pol, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith)))]
        have hdiff : Complex.I * (ψ : ℂ) =
            Complex.I * (((d : ℝ) * φ : ℝ) : ℂ) + ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp [ψ]; push_cast; ring
        rw [hdiff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
      rw [hexp_eq]
      have hsub : w ^ d / ((‖w‖ ^ d : ℝ) : ℂ) - 1 =
          ((w ^ d - 1) + (1 - ((‖w‖ ^ d : ℝ) : ℂ))) / ((‖w‖ ^ d : ℝ) : ℂ) := by
        have hne : ((‖w‖ ^ d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith))
        field_simp [hne]; ring
      rw [hsub, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hnum : ‖(w ^ d - 1) + (1 - ((‖w‖ ^ d : ℝ) : ℂ))‖ ≤ 1 / (10 * (d : ℝ)) := by
        have hnorm1 : ‖1 - ((‖w‖ ^ d : ℝ) : ℂ)‖ = |‖w‖ ^ d - 1| := by
          rw [norm_sub_rev, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs]
        calc
          ‖(w ^ d - 1) + (1 - ((‖w‖ ^ d : ℝ) : ℂ))‖
              ≤ ‖w ^ d - 1‖ + ‖1 - ((‖w‖ ^ d : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖w ^ d - 1‖ + |‖w‖ ^ d - 1| := by rw [hnorm1]
          _ ≤ 1 / (20 * (d : ℝ)) + 1 / (20 * (d : ℝ)) := add_le_add hwd_close hwd_norm_close
          _ = 1 / (10 * (d : ℝ)) := by ring
      calc
        ‖(w ^ d - 1) + (1 - ((‖w‖ ^ d : ℝ) : ℂ))‖ / ‖w‖ ^ d
            ≤ (1 / (10 * (d : ℝ))) / ‖w‖ ^ d := div_le_div_of_nonneg_right hnum (by linarith)
        _ ≤ (1 / (10 * (d : ℝ))) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hwd_ge_half
        _ = 1 / (5 * (d : ℝ)) := by ring
    have hψ_small : |ψ| < 1 / (d : ℝ) := by
      have h1 := norm_exp_I_sub_one_ge_of_abs_le_pi hψ_le_pi
      have h2 : (2 / Real.pi) * |ψ| ≤ 1 / (5 * (d : ℝ)) := le_trans h1 hexp_ψ_close
      have hpi_lt : Real.pi < 4 := Real.pi_lt_four
      have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg (le_of_lt Real.pi_pos) (by norm_num : (0 : ℝ) ≤ 2))
      have hL : (Real.pi / 2) * ((2 / Real.pi) * |ψ|) = |ψ| := by
        field_simp [ne_of_gt Real.pi_pos]
      have hR : (Real.pi / 2) * (1 / (5 * (d : ℝ))) < 1 / (d : ℝ) := by
        have hrew : (Real.pi / 2) * (1 / (5 * (d : ℝ))) = (Real.pi / 10) * (1 / (d : ℝ)) := by ring
        rw [hrew]
        have hlt1 : Real.pi / 10 < 1 := by linarith
        nlinarith [div_pos zero_lt_one hd_pos]
      linarith
    -- Pick k : Fin d with k ≡ m (mod d)
    set k_int : ℤ := m % (d : ℤ)
    have hk_nn : 0 ≤ k_int := Int.emod_nonneg m (Int.natCast_ne_zero.mpr (by omega))
    have hk_lt : k_int < (d : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr (by omega))
    set k : Fin d := ⟨k_int.toNat, by omega⟩
    refine ⟨k, ?_⟩
    have hmk : ∃ q : ℤ, m = (k.1 : ℤ) + q * (d : ℤ) := by
      refine ⟨m / (d : ℤ), ?_⟩
      have hk_eq : (k.1 : ℤ) = k_int := Int.toNat_of_nonneg hk_nn
      rw [hk_eq]
      have hdiv := Int.emod_add_mul_ediv m (d : ℤ)
      linarith
    rcases hmk with ⟨q, hq⟩
    have hζk_eq : (ρ : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi * ((k.1 : ℝ) + t) - θ₀) / (d : ℝ) : ℝ) : ℂ)) =
        ζ0 * Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) : ℂ)) := by
      dsimp [ζ0]
      conv_rhs => rw [mul_assoc, ← Complex.exp_add]
      have harg_diff :
          Complex.I * (((2 * Real.pi * t - θ₀) / (d : ℝ) : ℝ) : ℂ) +
            Complex.I * ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) : ℂ) =
          Complex.I * (((2 * Real.pi * ((k.1 : ℝ) + t) - θ₀) / (d : ℝ) : ℝ) : ℂ) +
            (q : ℂ) * (2 * Real.pi * Complex.I) := by
        have hmR : (m : ℝ) = (k.1 : ℝ) + (q : ℝ) * (d : ℝ) := by exact_mod_cast hq
        have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hmR]
        push_cast
        field_simp [hdC]
        ring
      rw [harg_diff, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]
    rw [hζk_eq]
    have hz_eq : z = ζ0 * w := by dsimp [w]; field_simp [hζ0_ne0]
    rw [hz_eq, ← mul_sub, norm_mul, hζ0_norm]
    have hw_dist : ‖w - Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) : ℂ))‖ < 1 / (d : ℝ) := by
      have htri :
          ‖w - Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) : ℂ))‖ ≤
            |‖w‖ - 1| + ‖Complex.exp (Complex.I * (φ : ℂ)) -
              Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) : ℂ))‖ := by
        have hsplit : w - Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) : ℂ)) =
            (((‖w‖ - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) +
              (Complex.exp (Complex.I * (φ : ℂ)) -
                Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (d : ℝ) : ℝ) : ℂ))) := by
          conv_lhs => rw [hw_polar]
          push_cast; ring
        rw [hsplit]
        refine le_trans (norm_add_le _ _) ?_
        have h1 : ‖((‖w‖ - 1 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))‖ = |‖w‖ - 1| := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
          simp
        rw [h1]
      have h2 := norm_exp_I_sub_exp_I_le φ (2 * Real.pi * (m : ℝ) / (d : ℝ))
      have hφ_diff : |φ - 2 * Real.pi * (m : ℝ) / (d : ℝ)| = |ψ| / (d : ℝ) := by
        have hrew : φ - 2 * Real.pi * (m : ℝ) / (d : ℝ) = ψ / (d : ℝ) := by
          dsimp [ψ]; field_simp [ne_of_gt hd_pos]
        rw [hrew, abs_div, abs_of_pos hd_pos]
      have h3 : |ψ| / (d : ℝ) < 1 / ((d : ℝ) ^ 2) := by
        have h := div_lt_div_of_pos_right hψ_small hd_pos
        have hrew : (1 / (d : ℝ)) / (d : ℝ) = 1 / ((d : ℝ) ^ 2) := by ring
        linarith
      have h4 : 1 / ((d : ℝ) ^ 2) ≤ 1 / (2 * (d : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      have h5 : 1 / (20 * (d : ℝ)) + 1 / (2 * (d : ℝ)) < 1 / (d : ℝ) := by
        have hlt : (1 / 20 + 1 / 2 : ℝ) * (1 / (d : ℝ)) < 1 * (1 / (d : ℝ)) :=
          mul_lt_mul_of_pos_right (by norm_num) (div_pos zero_lt_one hd_pos)
        have hrew : (1 / 20 + 1 / 2 : ℝ) * (1 / (d : ℝ)) = 1 / (20 * (d : ℝ)) + 1 / (2 * (d : ℝ)) := by ring
        linarith
      linarith
    have hmul := mul_lt_mul_of_pos_left hw_dist hρ_pos
    have hrew : ρ * (1 / (d : ℝ)) = ρ / (d : ℝ) := by ring
    linarith

/-- Connectedness of polynomial sublevel lemniscates `{|P| < T}` for `T > max_{P'(c)=0} |P(c)|`,
    proved unconditionally from standard axioms alone. -/
theorem lemniscate_connected (d : ℕ) (hd : 2 ≤ d) (P : ℂ[X]) (hdeg : P.natDegree = d)
    (T : ℝ) (hT : maxCritValue P < T) :
    IsConnected {z : ℂ | ‖P.eval z‖ < T} := by
  set M : ℝ := maxCritValue P
  set U : Set ℂ := {z : ℂ | ‖P.eval z‖ < T}
  set Ω : Set ℂ := {w : ℂ | M < ‖w‖}
  obtain ⟨hM_nn, hM_ge⟩ := maxCritValue_props hd P hdeg
  have hT_pos : 0 < T := lt_of_le_of_lt hM_nn hT
  set r₁ : ℝ := (M + T) / 2
  have hr₁_gtM : M < r₁ := by dsimp [r₁]; linarith
  have hr₁_ltT : r₁ < T := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt hM_nn hr₁_gtM
  -- Nonemptiness of U (any root of P has ‖P(z)‖ = 0 < T)
  have hU_nonempty : U.Nonempty := by
    have hP_deg : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega),
        hdeg]
      exact_mod_cast (by omega : 0 < d)
    obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root P (ne_of_gt hP_deg)
    refine ⟨z₀, ?_⟩
    show ‖P.eval z₀‖ < T
    rw [Polynomial.IsRoot.def.mp hz₀, norm_zero]
    exact hT_pos
  -- Covering map P : P⁻¹(Ω) → Ω from Mathlib's `Polynomial.isCoveringMapOn_eval`
  have hΩ_sub : Ω ⊆ (P.eval '' {k | P.derivative.eval k = 0})ᶜ := by
    intro w hw
    rintro ⟨c, hc, rfl⟩
    exact not_le_of_gt hw (hM_ge c hc)
  have hcov_on : IsCoveringMapOn P.eval Ω := P.isCoveringMapOn_eval.mono hΩ_sub
  have hcov : IsCoveringMap (Ω.restrictPreimage P.eval) := hcov_on.isCoveringMap_restrictPreimage
  -- Helper: a lifted path staying in {|P| < T} connects its endpoints in U
  have hpath_in_U : ∀ (Γ : C(I, P.eval ⁻¹' Ω)),
      (∀ t : I, ‖P.eval (Γ t).1‖ < T) →
      (Γ 1).1 ∈ connectedComponentIn U (Γ 0).1 := by
    intro Γ hΓU
    have hconn : IsPreconnected ((fun t : I => (Γ t).1) '' Set.univ) :=
      isPreconnected_univ.image _ (continuous_subtype_val.comp Γ.continuous).continuousOn
    have hsub : (fun t : I => (Γ t).1) '' Set.univ ⊆ U := by
      rintro _ ⟨t, _, rfl⟩
      exact hΓU t
    exact hconn.subset_connectedComponentIn ⟨0, Set.mem_univ _, rfl⟩ hsub ⟨1, Set.mem_univ _, rfl⟩
  -- Helper: every point in U connects inside U to some preimage of (r₁ : ℂ)
  have hconnect_to_r1 : ∀ x ∈ U, ∃ p : ℂ, P.eval p = (r₁ : ℂ) ∧ p ∈ connectedComponentIn U x := by
    intro x hx
    obtain ⟨y, hyC, hy_gt⟩ := lemniscate_component_meets_annulus hd P hdeg hr₁_ltT x hx
    have hyU : y ∈ U := connectedComponentIn_subset U x hyC
    have hy_ltT : ‖P.eval y‖ < T := hyU
    have hy_pos : 0 < ‖P.eval y‖ := lt_trans hr₁_pos hy_gt
    have hy_Ω : y ∈ P.eval ⁻¹' Ω := lt_trans hr₁_gtM hy_gt
    -- Step A: radial path from P(y) to (r₁ / ‖P(y)‖) * P(y)
    set w0 : ℂ := P.eval y
    have hγrad_mem : ∀ t : I,
        (((1 - (t : ℝ)) + (t : ℝ) * (r₁ / ‖w0‖) : ℝ) : ℂ) * w0 ∈ Ω := by
      intro t
      show M < ‖(((1 - (t : ℝ)) + (t : ℝ) * (r₁ / ‖w0‖) : ℝ) : ℂ) * w0‖
      have hcoef_pos : 0 < (1 - (t : ℝ)) + (t : ℝ) * (r₁ / ‖w0‖) := by
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hrat : 0 < r₁ / ‖w0‖ := div_pos hr₁_pos hy_pos
        by_cases ht_eq : (t : ℝ) = 0
        · rw [ht_eq]; norm_num
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
          have : 0 < (t : ℝ) * (r₁ / ‖w0‖) := mul_pos ht_pos hrat
          linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hcoef_pos)]
      have heq : ((1 - (t : ℝ)) + (t : ℝ) * (r₁ / ‖w0‖)) * ‖w0‖ =
          (1 - (t : ℝ)) * ‖w0‖ + (t : ℝ) * r₁ := by
        field_simp [ne_of_gt hy_pos]
      rw [heq]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      nlinarith
    let γrad : C(I, Ω) :=
      ⟨fun t => ⟨(((1 - (t : ℝ)) + (t : ℝ) * (r₁ / ‖w0‖) : ℝ) : ℂ) * w0, hγrad_mem t⟩,
        Continuous.subtype_mk
          ((Complex.continuous_ofReal.comp
            ((continuous_const.sub continuous_subtype_val).add
              (continuous_subtype_val.mul continuous_const))).mul continuous_const) hγrad_mem⟩
    have hγrad0 : γrad 0 = Ω.restrictPreimage P.eval ⟨y, hy_Ω⟩ := by
      apply Subtype.ext; dsimp [γrad, w0]; simp
    set Γrad := hcov.liftPath γrad ⟨y, hy_Ω⟩ hγrad0
    have hΓrad_U : ∀ t : I, ‖P.eval (Γrad t).1‖ < T := by
      intro t
      have hlift : P.eval (Γrad t).1 = (γrad t).1 :=
        congr_arg Subtype.val (congr_fun (hcov.liftPath_lifts γrad ⟨y, hy_Ω⟩ hγrad0) t)
      rw [hlift]
      dsimp [γrad]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hcoef_pos : 0 < (1 - (t : ℝ)) + (t : ℝ) * (r₁ / ‖w0‖) := by
        have hrat : 0 < r₁ / ‖w0‖ := div_pos hr₁_pos hy_pos
        by_cases ht_eq : (t : ℝ) = 0
        · rw [ht_eq]; norm_num
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
          have : 0 < (t : ℝ) * (r₁ / ‖w0‖) := mul_pos ht_pos hrat
          linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hcoef_pos)]
      have heq : ((1 - (t : ℝ)) + (t : ℝ) * (r₁ / ‖w0‖)) * ‖w0‖ =
          (1 - (t : ℝ)) * ‖w0‖ + (t : ℝ) * r₁ := by field_simp [ne_of_gt hy_pos]
      rw [heq]
      nlinarith
    have hy'_in_Cy : (Γrad 1).1 ∈ connectedComponentIn U y := by
      have h0 : (Γrad 0).1 = y := congr_arg Subtype.val (hcov.liftPath_zero γrad ⟨y, hy_Ω⟩ hγrad0)
      rw [← h0]
      exact hpath_in_U Γrad hΓrad_U
    set y' : P.eval ⁻¹' Ω := Γrad 1
    have hy'_norm : ‖P.eval y'.1‖ = r₁ := by
      have hlift : P.eval y'.1 = (γrad 1).1 :=
        congr_arg Subtype.val (congr_fun (hcov.liftPath_lifts γrad ⟨y, hy_Ω⟩ hγrad0) 1)
      rw [hlift]
      dsimp [γrad]
      simp only [sub_self, zero_add, one_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (div_pos hr₁_pos hy_pos))]
      field_simp [ne_of_gt hy_pos]
    -- Step B: circular arc at radius r₁ from P(y') to (r₁ : ℂ)
    set φ0 : ℝ := Complex.arg (P.eval y'.1)
    have hγarc_mem : ∀ t : I,
        (r₁ : ℂ) * Complex.exp (Complex.I * (((1 - (t : ℝ)) * φ0 : ℝ) : ℂ)) ∈ Ω := by
      intro t
      show M < ‖(r₁ : ℂ) * Complex.exp (Complex.I * (((1 - (t : ℝ)) * φ0 : ℝ) : ℂ))‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos), Complex.norm_exp]
      simpa using hr₁_gtM
    let γarc : C(I, Ω) :=
      ⟨fun t => ⟨(r₁ : ℂ) * Complex.exp (Complex.I * (((1 - (t : ℝ)) * φ0 : ℝ) : ℂ)), hγarc_mem t⟩,
        Continuous.subtype_mk
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp
              ((continuous_const.sub continuous_subtype_val).mul continuous_const))))) hγarc_mem⟩
    have hγarc0 : γarc 0 = Ω.restrictPreimage P.eval y' := by
      apply Subtype.ext
      dsimp [γarc, φ0]
      simp only [sub_zero, one_mul]
      have hpol := Complex.norm_mul_exp_arg_mul_I (P.eval y'.1)
      rw [hy'_norm, mul_comm ((Complex.arg (P.eval y'.1) : ℝ) : ℂ) Complex.I] at hpol
      exact hpol
    set Γarc := hcov.liftPath γarc y' hγarc0
    have hΓarc_U : ∀ t : I, ‖P.eval (Γarc t).1‖ < T := by
      intro t
      have hlift : P.eval (Γarc t).1 = (γarc t).1 :=
        congr_arg Subtype.val (congr_fun (hcov.liftPath_lifts γarc y' hγarc0) t)
      rw [hlift]; dsimp [γarc]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos), Complex.norm_exp]
      simpa using hr₁_ltT
    have hp_in_Cy' : (Γarc 1).1 ∈ connectedComponentIn U y'.1 := by
      have h0 : (Γarc 0).1 = y'.1 := congr_arg Subtype.val (hcov.liftPath_zero γarc y' hγarc0)
      rw [← h0]
      exact hpath_in_U Γarc hΓarc_U
    have hp_eval : P.eval (Γarc 1).1 = (r₁ : ℂ) := by
      have hlift : P.eval (Γarc 1).1 = (γarc 1).1 :=
        congr_arg Subtype.val (congr_fun (hcov.liftPath_lifts γarc y' hγarc0) 1)
      rw [hlift]; dsimp [γarc]; simp
    have hCx_eq_Cy : connectedComponentIn U x = connectedComponentIn U y := connectedComponentIn_eq hyC
    have hCy_eq_Cy' : connectedComponentIn U y = connectedComponentIn U y'.1 := connectedComponentIn_eq hy'_in_Cy
    refine ⟨(Γarc 1).1, hp_eval, ?_⟩
    rw [hCx_eq_Cy, hCy_eq_Cy']
    exact hp_in_Cy'
  -- Helper: circle loop at any radius r > M and its monodromy map
  have hloop_mem : ∀ (r : ℝ), M < r → ∀ t : I,
      (r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) ∈ Ω := by
    intro r hr t
    show M < ‖(r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))‖
    have hr_pos : 0 < r := lt_of_le_of_lt hM_nn hr
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
    have hrew : 2 * Real.pi * Complex.I * ((t : ℝ) : ℂ) = (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hrew, Complex.norm_exp]
    simpa using hr
  let loopOf : ∀ (r : ℝ), M < r → C(I, Ω) := fun r hr =>
    ⟨fun t => ⟨(r : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)), hloop_mem r hr t⟩,
      Continuous.subtype_mk
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))))
        (hloop_mem r hr)⟩
  let mono : ∀ (r : ℝ) (hr : M < r) (z : ℂ), P.eval z = (r : ℂ) → ℂ := fun r hr z hz =>
    (hcov.liftPath (loopOf r hr) ⟨z, by show M < ‖P.eval z‖; rw [hz, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_of_le_of_lt hM_nn hr))]; exact hr⟩
      (by apply Subtype.ext; dsimp [loopOf]; simp [hz]) 1).1
  have hmono_eval : ∀ (r : ℝ) (hr : M < r) (z : ℂ) (hz : P.eval z = (r : ℂ)),
      P.eval (mono r hr z hz) = (r : ℂ) := by
    intro r hr z hz
    set e : P.eval ⁻¹' Ω := ⟨z, by show M < ‖P.eval z‖; rw [hz, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_of_le_of_lt hM_nn hr))]; exact hr⟩
    have he0 : loopOf r hr 0 = Ω.restrictPreimage P.eval e := by
      apply Subtype.ext; dsimp [loopOf, e]; simp [hz]
    have hlift : P.eval (mono r hr z hz) = (loopOf r hr 1).1 :=
      congr_arg Subtype.val (congr_fun (hcov.liftPath_lifts (loopOf r hr) e he0) 1)
    rw [hlift]; dsimp [loopOf]
    simp [Complex.exp_two_pi_mul_I]
  -- Monodromy at r₁ preserves connected component in U
  have hmono_r1_conn : ∀ (z : ℂ) (hz : P.eval z = (r₁ : ℂ)),
      mono r₁ hr₁_gtM z hz ∈ connectedComponentIn U z := by
    intro z hz
    set e : P.eval ⁻¹' Ω := ⟨z, by show M < ‖P.eval z‖; rw [hz, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)]; exact hr₁_gtM⟩
    have he0 : loopOf r₁ hr₁_gtM 0 = Ω.restrictPreimage P.eval e := by
      apply Subtype.ext; dsimp [loopOf, e]; simp [hz]
    set Γ := hcov.liftPath (loopOf r₁ hr₁_gtM) e he0
    have hΓ0 : (Γ 0).1 = z := congr_arg Subtype.val (hcov.liftPath_zero (loopOf r₁ hr₁_gtM) e he0)
    have hΓU : ∀ t : I, ‖P.eval (Γ t).1‖ < T := by
      intro t
      have hlift : P.eval (Γ t).1 = (loopOf r₁ hr₁_gtM t).1 :=
        congr_arg Subtype.val (congr_fun (hcov.liftPath_lifts (loopOf r₁ hr₁_gtM) e he0) t)
      rw [hlift]; dsimp [loopOf]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)]
      have hrew : 2 * Real.pi * Complex.I * ((t : ℝ) : ℂ) = (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hrew, Complex.norm_exp]
      simpa using hr₁_ltT
    have hconn := hpath_in_U Γ hΓU
    rw [hΓ0] at hconn
    exact hconn
  -- Monodromy at any r > M is injective (reverse the lifted path)
  have hmono_inj : ∀ (r : ℝ) (hr : M < r) (z₁ z₂ : ℂ) (hz₁ : P.eval z₁ = (r : ℂ)) (hz₂ : P.eval z₂ = (r : ℂ)),
      mono r hr z₁ hz₁ = mono r hr z₂ hz₂ → z₁ = z₂ := by
    intro r hr z₁ z₂ hz₁ hz₂ heq
    set e₁ : P.eval ⁻¹' Ω := ⟨z₁, by show M < ‖P.eval z₁‖; rw [hz₁, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_of_le_of_lt hM_nn hr))]; exact hr⟩
    set e₂ : P.eval ⁻¹' Ω := ⟨z₂, by show M < ‖P.eval z₂‖; rw [hz₂, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_of_le_of_lt hM_nn hr))]; exact hr⟩
    have h0₁ : loopOf r hr 0 = Ω.restrictPreimage P.eval e₁ := by apply Subtype.ext; dsimp [loopOf, e₁]; simp [hz₁]
    have h0₂ : loopOf r hr 0 = Ω.restrictPreimage P.eval e₂ := by apply Subtype.ext; dsimp [loopOf, e₂]; simp [hz₂]
    set Γ₁ := hcov.liftPath (loopOf r hr) e₁ h0₁
    set Γ₂ := hcov.liftPath (loopOf r hr) e₂ h0₂
    have hcomp : (Ω.restrictPreimage P.eval) ∘ Γ₁ = (Ω.restrictPreimage P.eval) ∘ Γ₂ := by
      rw [hcov.liftPath_lifts, hcov.liftPath_lifts]
    have h1eq : Γ₁ 1 = Γ₂ 1 := Subtype.ext heq
    have hEq := hcov.eq_of_comp_eq Γ₁.continuous Γ₂.continuous hcomp 1 h1eq
    have h0eq := congr_fun hEq 0
    rw [hcov.liftPath_zero, hcov.liftPath_zero] at h0eq
    exact congr_arg Subtype.val h0eq
  -- Step 3: Large radius Rbig with model balls B_k(t) and single-cycle monodromy
  obtain ⟨Rbig, ρ, θ₀, hRbig_gt, hρ_pos, hmodel_eq, hmodel_sep, hmodel_loc⟩ :=
    large_radius_model_balls hd P hdeg T
  have hRbig_gtT : T < Rbig := lt_of_le_of_lt (le_max_left T 1) hRbig_gt
  have hRbig_gtM : M < Rbig := lt_trans hT hRbig_gtT
  have hRbig_pos : 0 < Rbig := lt_of_le_of_lt hM_nn hRbig_gtM
  set ζ : Fin d → ℝ → ℂ := fun k t =>
    (ρ : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi * ((k.1 : ℝ) + t) - θ₀) / (d : ℝ) : ℝ) : ℂ))
  have hζ_cont : ∀ k : Fin d, Continuous (ζ k) := fun k => by
    dsimp [ζ]
    exact continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_const.mul (continuous_const.add continuous_id)).sub continuous_const).div_const _))))
  have hζ_shift : ∀ k : Fin d, ζ k 1 = ζ ⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ 0 := by
    intro k
    dsimp [ζ]
    congr 1
    by_cases hlast : k.1 + 1 < d
    · have hmod : (k.1 + 1) % d = k.1 + 1 := Nat.mod_eq_of_lt hlast
      rw [hmod]; congr 2; push_cast; ring
    · have hk_eq : k.1 + 1 = d := by omega
      have hmod : (k.1 + 1) % d = 0 := by rw [hk_eq, Nat.mod_self]
      rw [hmod]
      have harg : Complex.I * (((2 * Real.pi * ((k.1 : ℝ) + 1) - θ₀) / (d : ℝ) : ℝ) : ℂ) =
          Complex.I * (((2 * Real.pi * ((0 : ℕ) + (0 : ℝ)) - θ₀) / (d : ℝ) : ℝ) : ℂ) +
            2 * Real.pi * Complex.I := by
        have hkR : (k.1 : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hk_eq
        have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [hkR]; push_cast; field_simp [hdC]; ring
      rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- If z ∈ W_{Rbig} lies in B_k(0), then mono(z) lies in B_{(k+1)%d}(0)
  have hmono_shifts_ball : ∀ (z : ℂ) (hz : P.eval z = (Rbig : ℂ)) (k : Fin d),
      ‖z - ζ k 0‖ < ρ / (d : ℝ) →
      ‖mono Rbig hRbig_gtM z hz - ζ ⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ 0‖ < ρ / (d : ℝ) := by
    intro z hz k hk0
    set e : P.eval ⁻¹' Ω := ⟨z, by show M < ‖P.eval z‖; rw [hz, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRbig_pos)]; exact hRbig_gtM⟩
    have he0 : loopOf Rbig hRbig_gtM 0 = Ω.restrictPreimage P.eval e := by
      apply Subtype.ext; dsimp [loopOf, e]; simp [hz]
    set Γ := hcov.liftPath (loopOf Rbig hRbig_gtM) e he0
    set S : Set I := {t : I | ‖(Γ t).1 - ζ k (t : ℝ)‖ < ρ / (d : ℝ)}
    have hS_open : IsOpen S :=
      isOpen_lt (((continuous_subtype_val.comp Γ.continuous).sub
        ((hζ_cont k).comp continuous_subtype_val)).norm) continuous_const
    have hS_closed : IsClosed S := by
      rw [← isOpen_compl_iff]
      have hcompl_eq : Sᶜ = ⋃ j ∈ ({j : Fin d | j ≠ k} : Set (Fin d)),
          {t : I | ‖(Γ t).1 - ζ j (t : ℝ)‖ < ρ / (d : ℝ)} := by
        ext t
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, S]
        constructor
        · intro hnot
          have hlift : P.eval (Γ t).1 = (Rbig : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) :=
            congr_arg Subtype.val (congr_fun (hcov.liftPath_lifts (loopOf Rbig hRbig_gtM) e he0) t)
          obtain ⟨j, hj⟩ := hmodel_loc (t : ℝ) (Γ t).1 hlift
          have hjk : j ≠ k := fun h => hnot (h ▸ hj)
          exact ⟨j, hjk, hj⟩
        · rintro ⟨j, hjk, hj⟩ hk_in
          have hsep := hmodel_sep j k (t : ℝ) hjk
          have htri : ‖ζ j (t : ℝ) - ζ k (t : ℝ)‖ ≤
              ‖(Γ t).1 - ζ j (t : ℝ)‖ + ‖(Γ t).1 - ζ k (t : ℝ)‖ := by
            have : ζ j (t : ℝ) - ζ k (t : ℝ) = ((Γ t).1 - ζ k (t : ℝ)) - ((Γ t).1 - ζ j (t : ℝ)) := by ring
            rw [this]
            linarith [norm_sub_le ((Γ t).1 - ζ k (t : ℝ)) ((Γ t).1 - ζ j (t : ℝ))]
          linarith
      rw [hcompl_eq]
      exact isOpen_biUnion fun j _ =>
        isOpen_lt (((continuous_subtype_val.comp Γ.continuous).sub
          ((hζ_cont j).comp continuous_subtype_val)).norm) continuous_const
    have h0S : (0 : I) ∈ S := by
      show ‖(Γ 0).1 - ζ k ((0 : I) : ℝ)‖ < ρ / (d : ℝ)
      have hΓ0 : (Γ 0).1 = z := congr_arg Subtype.val (hcov.liftPath_zero (loopOf Rbig hRbig_gtM) e he0)
      rw [hΓ0]
      exact hk0
    rcases isClopen_iff.mp ⟨hS_closed, hS_open⟩ with h0 | huniv
    · rw [h0] at h0S; exact False.elim h0S
    · have h1S : (1 : I) ∈ S := by rw [huniv]; trivial
      change ‖(Γ 1).1 - ζ k 1‖ < ρ / (d : ℝ) at h1S
      rw [hζ_shift k] at h1S
      exact h1S
  -- Show each ball B_k(0) contains EXACTLY ONE root of W_{Rbig}, hence mono_{Rbig} is a single d-cycle
  obtain ⟨hWR_card, hWR_mem⟩ := card_fiber_eq_deg hd P hdeg (Rbig : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRbig_pos)]; exact hRbig_gtM)
  set WR : Finset ℂ := (P - C (Rbig : ℂ)).roots.toFinset
  set Bk : Fin d → Finset ℂ := fun k => WR.filter (fun z => ‖z - ζ k 0‖ < ρ / (d : ℝ))
  have hBk_disj : ∀ j k : Fin d, j ≠ k → Disjoint (Bk j) (Bk k) := by
    intro j k hjk
    rw [Finset.disjoint_left]
    intro z hzj hzk
    have hj := (Finset.mem_filter.mp hzj).2
    have hk := (Finset.mem_filter.mp hzk).2
    have hsep := hmodel_sep j k 0 hjk
    have htri : ‖ζ j 0 - ζ k 0‖ ≤ ‖z - ζ j 0‖ + ‖z - ζ k 0‖ := by
      have : ζ j 0 - ζ k 0 = (z - ζ k 0) - (z - ζ j 0) := by ring
      rw [this]; linarith [norm_sub_le (z - ζ k 0) (z - ζ j 0)]
    linarith
  have hBk_cover : ∀ z ∈ WR, ∃ k : Fin d, z ∈ Bk k := by
    intro z hz
    have hPz : P.eval z = (Rbig : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) := by
      simpa using (hWR_mem z).mp hz
    obtain ⟨k, hk⟩ := hmodel_loc 0 z hPz
    exact ⟨k, Finset.mem_filter.mpr ⟨hz, hk⟩⟩
  have hBk_card_sum : ∑ k : Fin d, (Bk k).card = d := by
    have hunion : Finset.univ.biUnion Bk = WR := by
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk⟩; exact (Finset.mem_filter.mp hk).1
      · exact hBk_cover z
    calc
      ∑ k : Fin d, (Bk k).card = (Finset.univ.biUnion Bk).card :=
        (Finset.card_biUnion (fun j _ k _ hjk => hBk_disj j k hjk)).symm
      _ = WR.card := by rw [hunion]
      _ = d := hWR_card
  have hBk_card_le : ∀ k : Fin d, (Bk k).card ≤ (Bk ⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).card := by
    intro k
    set next : Fin d := ⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
    have hmap : ∀ z ∈ Bk k,
        ∃ hz : P.eval z = (Rbig : ℂ), mono Rbig hRbig_gtM z hz ∈ Bk next := by
      intro z hz
      have hWRz : z ∈ WR := (Finset.mem_filter.mp hz).1
      have hPz : P.eval z = (Rbig : ℂ) := (hWR_mem z).mp hWRz
      refine ⟨hPz, Finset.mem_filter.mpr ⟨(hWR_mem _).mpr (hmono_eval Rbig hRbig_gtM z hPz), ?_⟩⟩
      exact hmono_shifts_ball z hPz k (Finset.mem_filter.mp hz).2
    let f : ℂ → ℂ := fun z => if h : P.eval z = (Rbig : ℂ) then mono Rbig hRbig_gtM z h else z
    have hf_maps : Set.MapsTo f (Bk k) (Bk next) := by
      intro z hz
      obtain ⟨hPz, hmem⟩ := hmap z hz
      dsimp [f]
      simp only [hPz, ↓reduceDIte]
      exact hmem
    have hf_inj : Set.InjOn f (Bk k) := by
      intro z₁ hz₁ z₂ hz₂ heq
      have hP1 : P.eval z₁ = (Rbig : ℂ) := (hWR_mem z₁).mp (Finset.mem_filter.mp hz₁).1
      have hP2 : P.eval z₂ = (Rbig : ℂ) := (hWR_mem z₂).mp (Finset.mem_filter.mp hz₂).1
      dsimp [f] at heq
      simp only [hP1, hP2, ↓reduceDIte] at heq
      exact hmono_inj Rbig hRbig_gtM z₁ z₂ hP1 hP2 heq
    exact Finset.card_le_card_of_injOn f hf_maps hf_inj
  have hBk_card_eq1 : ∀ k : Fin d, (Bk k).card = 1 := by
    have hall_eq : ∀ k : Fin d, (Bk k).card = (Bk ⟨0, by omega⟩).card := by
      have hstep : ∀ m : ℕ, (Bk ⟨0, by omega⟩).card ≤ (Bk ⟨m % d, Nat.mod_lt _ (by omega)⟩).card := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 := hBk_card_le ⟨m % d, Nat.mod_lt _ (by omega)⟩
          have hmod : (m % d + 1) % d = (m + 1) % d := by simp [Nat.add_mod]
          simpa [hmod] using le_trans ih h1
      have hstep_from : ∀ (k : Fin d) (m : ℕ),
          (Bk k).card ≤ (Bk ⟨(k.1 + m) % d, Nat.mod_lt _ (by omega)⟩).card := by
        intro k m
        induction m with
        | zero =>
          have hk_eq : (⟨(k.1 + 0) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = k :=
            Fin.ext (by simpa using Nat.mod_eq_of_lt k.isLt)
          rw [hk_eq]
        | succ m ih =>
          have h1 := hBk_card_le ⟨(k.1 + m) % d, Nat.mod_lt _ (by omega)⟩
          have hmod : ((k.1 + m) % d + 1) % d = (k.1 + (m + 1)) % d := by
            rw [← Nat.add_assoc]; simp [Nat.add_mod]
          simpa [hmod] using le_trans ih h1
      intro k
      have hle1 : (Bk ⟨0, by omega⟩).card ≤ (Bk k).card := by
        have := hstep k.1
        have hmod : k.1 % d = k.1 := Nat.mod_eq_of_lt k.isLt
        simpa [hmod] using this
      have hle2 : (Bk k).card ≤ (Bk ⟨0, by omega⟩).card := by
        have := hstep_from k (d - k.1)
        have hadd : k.1 + (d - k.1) = d := Nat.add_sub_of_le (le_of_lt k.isLt)
        have hmod : (k.1 + (d - k.1)) % d = 0 := by rw [hadd, Nat.mod_self]
        simpa [hmod] using this
      omega
    have hsum_const : d * (Bk ⟨0, by omega⟩).card = d := by
      have h := hBk_card_sum
      simp_rw [hall_eq] at h
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h
    have hc0 : (Bk ⟨0, by omega⟩).card = 1 := by
      have : d * (Bk ⟨0, by omega⟩).card = d * 1 := by simpa using hsum_const
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    intro k
    rw [hall_eq k, hc0]
  -- Pick the unique root rk k ∈ Bk k; then mono Rbig (rk k) = rk ((k + 1) % d)
  have hex_rk : ∀ k : Fin d, ∃ z, z ∈ Bk k := fun k => Finset.card_pos.mp (by rw [hBk_card_eq1 k]; omega)
  choose rk hrk_mem using hex_rk
  have hrk_uniq : ∀ (k : Fin d) (z : ℂ), z ∈ Bk k → z = rk k := by
    intro k z hz
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (hBk_card_eq1 k)
    have h1 : z = w := Finset.mem_singleton.mp (hw ▸ hz)
    have h2 : rk k = w := Finset.mem_singleton.mp (hw ▸ hrk_mem k)
    rw [h1, h2]
  have hrk_eval : ∀ k : Fin d, P.eval (rk k) = (Rbig : ℂ) :=
    fun k => (hWR_mem (rk k)).mp (Finset.mem_filter.mp (hrk_mem k)).1
  have hrk_mono : ∀ k : Fin d,
      mono Rbig hRbig_gtM (rk k) (hrk_eval k) = rk ⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
    intro k
    apply hrk_uniq
    refine Finset.mem_filter.mpr ⟨(hWR_mem _).mpr (hmono_eval Rbig hRbig_gtM (rk k) (hrk_eval k)), ?_⟩
    exact hmono_shifts_ball (rk k) (hrk_eval k) k (Finset.mem_filter.mp (hrk_mem k)).2
  -- Step 4: Radial transport Φ : WR → Wr₁ conjugating mono_{Rbig} to mono_{r₁}
  have hseg_mem : ∀ s : I, (((1 - (s : ℝ)) * Rbig + (s : ℝ) * r₁ : ℝ) : ℂ) ∈ Ω := by
    intro s
    show M < ‖(((1 - (s : ℝ)) * Rbig + (s : ℝ) * r₁ : ℝ) : ℂ)‖
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have hval_gt : M < (1 - (s : ℝ)) * Rbig + (s : ℝ) * r₁ := by nlinarith
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_of_le_of_lt hM_nn hval_gt))]
    exact hval_gt
  let seg : C(I, Ω) :=
    ⟨fun s => ⟨(((1 - (s : ℝ)) * Rbig + (s : ℝ) * r₁ : ℝ) : ℂ), hseg_mem s⟩,
      Continuous.subtype_mk
        (Complex.continuous_ofReal.comp
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const))) hseg_mem⟩
  let Φ : ∀ (z : ℂ), P.eval z = (Rbig : ℂ) → ℂ := fun z hz =>
    (hcov.liftPath seg ⟨z, by show M < ‖P.eval z‖; rw [hz, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRbig_pos)]; exact hRbig_gtM⟩
      (by apply Subtype.ext; dsimp [seg]; simp [hz]) 1).1
  have hΦ_eval : ∀ (z : ℂ) (hz : P.eval z = (Rbig : ℂ)), P.eval (Φ z hz) = (r₁ : ℂ) := by
    intro z hz
    set e : P.eval ⁻¹' Ω := ⟨z, by show M < ‖P.eval z‖; rw [hz, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRbig_pos)]; exact hRbig_gtM⟩
    have he0 : seg 0 = Ω.restrictPreimage P.eval e := by
      apply Subtype.ext; dsimp [seg, e]; simp [hz]
    have hlift : P.eval (Φ z hz) = (seg 1).1 :=
      congr_arg Subtype.val (congr_fun (hcov.liftPath_lifts seg e he0) 1)
    rw [hlift]; dsimp [seg]; simp
  have hΦ_inj : ∀ (z₁ z₂ : ℂ) (hz₁ : P.eval z₁ = (Rbig : ℂ)) (hz₂ : P.eval z₂ = (Rbig : ℂ)),
      Φ z₁ hz₁ = Φ z₂ hz₂ → z₁ = z₂ := by
    intro z₁ z₂ hz₁ hz₂ heq
    set e₁ : P.eval ⁻¹' Ω := ⟨z₁, by show M < ‖P.eval z₁‖; rw [hz₁, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRbig_pos)]; exact hRbig_gtM⟩
    set e₂ : P.eval ⁻¹' Ω := ⟨z₂, by show M < ‖P.eval z₂‖; rw [hz₂, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRbig_pos)]; exact hRbig_gtM⟩
    have h0₁ : seg 0 = Ω.restrictPreimage P.eval e₁ := by apply Subtype.ext; dsimp [seg, e₁]; simp [hz₁]
    have h0₂ : seg 0 = Ω.restrictPreimage P.eval e₂ := by apply Subtype.ext; dsimp [seg, e₂]; simp [hz₂]
    set Γ₁ := hcov.liftPath seg e₁ h0₁
    set Γ₂ := hcov.liftPath seg e₂ h0₂
    have hcomp : (Ω.restrictPreimage P.eval) ∘ Γ₁ = (Ω.restrictPreimage P.eval) ∘ Γ₂ := by
      rw [hcov.liftPath_lifts, hcov.liftPath_lifts]
    have hEq := hcov.eq_of_comp_eq Γ₁.continuous Γ₂.continuous hcomp 1 (Subtype.ext heq)
    have h0eq := congr_fun hEq 0
    rw [hcov.liftPath_zero, hcov.liftPath_zero] at h0eq
    exact congr_arg Subtype.val h0eq
  -- Homotopy conjugation: Φ (mono_{Rbig} z) = mono_{r₁} (Φ z)
  have hΦ_conj : ∀ (z : ℂ) (hz : P.eval z = (Rbig : ℂ)),
      Φ (mono Rbig hRbig_gtM z hz) (hmono_eval Rbig hRbig_gtM z hz) =
        mono r₁ hr₁_gtM (Φ z hz) (hΦ_eval z hz) := by
    intro z hz
    set e : P.eval ⁻¹' Ω := ⟨z, by show M < ‖P.eval z‖; rw [hz, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRbig_pos)]; exact hRbig_gtM⟩
    have he0 : seg 0 = Ω.restrictPreimage P.eval e := by apply Subtype.ext; dsimp [seg, e]; simp [hz]
    set β : C(I, P.eval ⁻¹' Ω) := hcov.liftPath seg e he0
    -- Homotopy H(t, s) = ((1 - s) * Rbig + s * r₁) * exp(2π i t)
    have hH_mem : ∀ ts : I × I,
        (seg ts.2).1 * Complex.exp (2 * Real.pi * Complex.I * ((ts.1 : ℝ) : ℂ)) ∈ Ω := by
      intro ts
      show M < ‖(seg ts.2).1 * Complex.exp (2 * Real.pi * Complex.I * ((ts.1 : ℝ) : ℂ))‖
      rw [norm_mul]
      have hrew : 2 * Real.pi * Complex.I * ((ts.1 : ℝ) : ℂ) =
          (((2 * Real.pi * (ts.1 : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      rw [hrew, Complex.norm_exp]
      have hunit : Real.exp ((((2 * Real.pi * (ts.1 : ℝ) : ℝ) : ℂ) * Complex.I).re) = 1 := by simp
      rw [hunit, mul_one]
      exact (seg ts.2).2
    let H : C(I × I, Ω) :=
      ⟨fun ts => ⟨(seg ts.2).1 * Complex.exp (2 * Real.pi * Complex.I * ((ts.1 : ℝ) : ℂ)), hH_mem ts⟩,
        Continuous.subtype_mk
          ((continuous_subtype_val.comp (seg.continuous.comp continuous_snd)).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_subtype_val.comp continuous_fst))))) hH_mem⟩
    have hH0 : ∀ s : I, H (0, s) = Ω.restrictPreimage P.eval (β s) := by
      intro s
      apply Subtype.ext
      have hlift : P.eval (β s).1 = (seg s).1 :=
        congr_arg Subtype.val (congr_fun (hcov.liftPath_lifts seg e he0) s)
      change (H (0, s)).1 = P.eval (β s).1
      rw [hlift]; dsimp [H]; simp
    set Hlift : C(I × I, P.eval ⁻¹' Ω) := hcov.liftHomotopy H β hH0
    -- Slice at t = 1 is a continuous lift of seg starting at Hlift (1, 0) = mono_{Rbig} z
    set g : C(I, P.eval ⁻¹' Ω) := ⟨fun s => Hlift (1, s), Hlift.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hg_lifts : (Ω.restrictPreimage P.eval) ∘ g = seg := by
      ext s
      have h1 : P.eval (Hlift (1, s)).1 = (H (1, s)).1 :=
        congr_arg Subtype.val (congr_fun (hcov.liftHomotopy_lifts H β hH0) (1, s))
      change P.eval (Hlift (1, s)).1 = (seg s).1
      rw [h1]; dsimp [H]; simp [Complex.exp_two_pi_mul_I]
    -- Show Hlift (1, 0) = mono_{Rbig} z and Hlift (1, 1) = mono_{r₁} (Φ z)
    have h0_eq : (g 0).1 = mono Rbig hRbig_gtM z hz := by
      set slice0 : C(I, P.eval ⁻¹' Ω) := ⟨fun t => Hlift (t, 0), Hlift.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hs0_lifts : (Ω.restrictPreimage P.eval) ∘ slice0 = loopOf Rbig hRbig_gtM := by
        ext t
        have h1 : P.eval (Hlift (t, 0)).1 = (H (t, 0)).1 :=
          congr_arg Subtype.val (congr_fun (hcov.liftHomotopy_lifts H β hH0) (t, 0))
        change P.eval (Hlift (t, 0)).1 = (loopOf Rbig hRbig_gtM t).1
        rw [h1]; dsimp [H, seg, loopOf]; simp
      have hs0_zero : slice0 0 = e := by
        change Hlift (0, 0) = e
        rw [hcov.liftHomotopy_zero, hcov.liftPath_zero]
      have huniq := (hcov.eq_liftPath_iff' (γ := loopOf Rbig hRbig_gtM) (e := e)
        (γ_0 := by apply Subtype.ext; dsimp [loopOf, e]; simp [hz])).mpr ⟨hs0_lifts, hs0_zero⟩
      change (slice0 1).1 = _
      exact congr_arg (fun f : C(I, P.eval ⁻¹' Ω) => (f 1).1) huniq
    have h1_eq : (g 1).1 = mono r₁ hr₁_gtM (Φ z hz) (hΦ_eval z hz) := by
      set slice1 : C(I, P.eval ⁻¹' Ω) := ⟨fun t => Hlift (t, 1), Hlift.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hs1_lifts : (Ω.restrictPreimage P.eval) ∘ slice1 = loopOf r₁ hr₁_gtM := by
        ext t
        have h1 : P.eval (Hlift (t, 1)).1 = (H (t, 1)).1 :=
          congr_arg Subtype.val (congr_fun (hcov.liftHomotopy_lifts H β hH0) (t, 1))
        change P.eval (Hlift (t, 1)).1 = (loopOf r₁ hr₁_gtM t).1
        rw [h1]; dsimp [H, seg, loopOf]; simp
      set e1 : P.eval ⁻¹' Ω := ⟨Φ z hz, by show M < ‖P.eval (Φ z hz)‖; rw [hΦ_eval z hz, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)]; exact hr₁_gtM⟩
      have hs1_zero : slice1 0 = e1 := by
        apply Subtype.ext
        change (Hlift (0, 1)).1 = Φ z hz
        rw [hcov.liftHomotopy_zero]
      have huniq := (hcov.eq_liftPath_iff' (γ := loopOf r₁ hr₁_gtM) (e := e1)
        (γ_0 := by apply Subtype.ext; dsimp [loopOf, e1]; simp [hΦ_eval z hz])).mpr ⟨hs1_lifts, hs1_zero⟩
      change (slice1 1).1 = _
      exact congr_arg (fun f : C(I, P.eval ⁻¹' Ω) => (f 1).1) huniq
    -- By uniqueness of lifting seg starting at g 0, (g 1).1 = Φ (mono Rbig z)
    set em : P.eval ⁻¹' Ω := ⟨mono Rbig hRbig_gtM z hz, by
      show M < ‖P.eval (mono Rbig hRbig_gtM z hz)‖
      rw [hmono_eval Rbig hRbig_gtM z hz, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRbig_pos)]
      exact hRbig_gtM⟩
    have hg0 : g 0 = em := Subtype.ext h0_eq
    have hg_uniq := (hcov.eq_liftPath_iff' (γ := seg) (e := em)
      (γ_0 := by apply Subtype.ext; dsimp [seg, em]; simp [hmono_eval Rbig hRbig_gtM z hz])).mpr ⟨hg_lifts, hg0⟩
    have hΦ_eq_g1 : (g 1).1 = Φ (mono Rbig hRbig_gtM z hz) (hmono_eval Rbig hRbig_gtM z hz) :=
      congr_arg (fun f : C(I, P.eval ⁻¹' Ω) => (f 1).1) hg_uniq
    rw [← hΦ_eq_g1, h1_eq]
  -- Step 5: All d points of Wr₁ lie in the same connected component of U
  have hΦ_congr : ∀ (z₁ z₂ : ℂ) (h₁ : P.eval z₁ = (Rbig : ℂ)) (h₂ : P.eval z₂ = (Rbig : ℂ)),
      z₁ = z₂ → Φ z₁ h₁ = Φ z₂ h₂ := by
    rintro z _ h₁ h₂ rfl; rfl
  set pk : Fin d → ℂ := fun k => Φ (rk k) (hrk_eval k)
  have hpk_eval : ∀ k : Fin d, P.eval (pk k) = (r₁ : ℂ) := fun k => hΦ_eval (rk k) (hrk_eval k)
  have hpk_step : ∀ k : Fin d,
      pk ⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ ∈ connectedComponentIn U (pk k) := by
    intro k
    have h1 := hΦ_conj (rk k) (hrk_eval k)
    have h2 : Φ (mono Rbig hRbig_gtM (rk k) (hrk_eval k)) (hmono_eval Rbig hRbig_gtM (rk k) (hrk_eval k)) =
        pk ⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ :=
      hΦ_congr _ _ (hmono_eval Rbig hRbig_gtM (rk k) (hrk_eval k))
        (hrk_eval ⟨(k.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) (hrk_mono k)
    rw [← h2, h1]
    exact hmono_r1_conn (pk k) (hpk_eval k)
  have hpk_all_conn : ∀ k : Fin d, pk k ∈ connectedComponentIn U (pk ⟨0, by omega⟩) := by
    have hind : ∀ m : ℕ, pk ⟨m % d, Nat.mod_lt _ (by omega)⟩ ∈ connectedComponentIn U (pk ⟨0, by omega⟩) := by
      intro m
      induction m with
      | zero =>
        apply mem_connectedComponentIn
        show ‖P.eval (pk ⟨0, by omega⟩)‖ < T
        rw [hpk_eval, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)]
        exact hr₁_ltT
      | succ m ih =>
        have hstep := hpk_step ⟨m % d, Nat.mod_lt _ (by omega)⟩
        have hmod : (m % d + 1) % d = (m + 1) % d := by simp [Nat.add_mod]
        have hEq : connectedComponentIn U (pk ⟨0, by omega⟩) =
            connectedComponentIn U (pk ⟨m % d, Nat.mod_lt _ (by omega)⟩) :=
          connectedComponentIn_eq ih
        rw [← hEq] at hstep
        simpa [hmod] using hstep
    intro k
    have h := hind k.1
    have hmod : k.1 % d = k.1 := Nat.mod_eq_of_lt k.isLt
    simpa [hmod] using h
  -- pk is surjective onto Wr₁ = {p | P(p) = r₁} because both have card d and pk is injective
  obtain ⟨hWr1_card, hWr1_mem⟩ := card_fiber_eq_deg hd P hdeg (r₁ : ℂ) (by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr₁_pos)]; exact hr₁_gtM)
  set Wr1 : Finset ℂ := (P - C (r₁ : ℂ)).roots.toFinset
  have hpk_inj : Function.Injective pk := by
    intro j k heq
    have hrk_eq : rk j = rk k := hΦ_inj (rk j) (rk k) (hrk_eval j) (hrk_eval k) heq
    by_contra hne
    have hdisj := hBk_disj j k hne
    exact Finset.disjoint_left.mp hdisj (hrk_mem j) (hrk_eq ▸ hrk_mem k)
  have hpk_surj : ∀ p : ℂ, P.eval p = (r₁ : ℂ) → ∃ k : Fin d, pk k = p := by
    have hsub : Finset.image pk Finset.univ ⊆ Wr1 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
      exact (hWr1_mem _).mpr (hpk_eval k)
    have hcard_eq : (Finset.image pk Finset.univ).card = Wr1.card := by
      rw [Finset.card_image_of_injective _ hpk_inj, Finset.card_univ, Fintype.card_fin, hWr1_card]
    have himg_eq : Finset.image pk Finset.univ = Wr1 := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    intro p hp
    have hp_mem : p ∈ Finset.image pk Finset.univ := by rw [himg_eq]; exact (hWr1_mem p).mpr hp
    rcases Finset.mem_image.mp hp_mem with ⟨k, _, hkp⟩
    exact ⟨k, hkp⟩
  -- Conclude: every x ∈ U lies in connectedComponentIn U (pk 0), so U is connected!
  refine ⟨hU_nonempty, ?_⟩
  set p₀ : ℂ := pk ⟨0, by omega⟩
  have hU_eq_comp : U = connectedComponentIn U p₀ := by
    apply Set.Subset.antisymm _ (connectedComponentIn_subset U p₀)
    intro x hx
    obtain ⟨p, hp_eval, hp_Cx⟩ := hconnect_to_r1 x hx
    obtain ⟨k, rfl⟩ := hpk_surj p hp_eval
    have h1 : connectedComponentIn U x = connectedComponentIn U (pk k) := connectedComponentIn_eq hp_Cx
    have h2 : connectedComponentIn U p₀ = connectedComponentIn U (pk k) := connectedComponentIn_eq (hpk_all_conn k)
    have hx_in : x ∈ connectedComponentIn U x := mem_connectedComponentIn hx
    rw [h1, ← h2] at hx_in
    exact hx_in
  rw [hU_eq_comp]
  exact isPreconnected_connectedComponentIn

end DualSmale.Proofs
end
end
