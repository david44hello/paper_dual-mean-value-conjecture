/-
DualSmale — Proper holomorphic self-maps of the unit disc are finite Blaschke products,
explicit half-disc biholomorphism U(W) = 1/W - W/T², and no-holes criterion for half-disc
preimage components in Section 2.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.RatPos
public import DualSmale.Proofs.HomologicalCauchy
public import DualSmale.Proofs.RightHalfPlaneTools
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Complex Filter Metric Set Topology
open scoped Topology BigOperators

/-! ### Part 1: Proper Holomorphic Maps `𝔻 → 𝔻` Are Finite Blaschke Products -/

/-- Elementary Blaschke factor `(z - a) / (1 - conj a * z)` has modulus `< 1` on `𝔻` and tends to `1`
    as `‖z‖ → 1⁻`. -/
lemma blaschkeFactor_tendsto_norm_one {a : ℂ} (ha : ‖a‖ < 1) :
    ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖mobiusDisk a z‖ := by
  intro ε hε
  -- Identity `1 - ‖mobiusDisk a z‖² = (1 - ‖a‖²)(1 - ‖z‖²) / ‖1 - star a * z‖²`,
  -- and `‖1 - star a * z‖ ≥ 1 - ‖a‖ > 0` for `‖z‖ < 1`!
  have h1a : 0 < 1 - ‖a‖ := by linarith
  have hbound : ∀ z ∈ ball (0 : ℂ) 1,
      1 - ‖mobiusDisk a z‖ ^ 2 ≤ ((1 + ‖a‖) / (1 - ‖a‖)) * (1 - ‖z‖ ^ 2) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hd : 1 - star a * z ≠ 0 := mobiusDisk_denom_ne_zero ha hz1.le
    have hdiff : ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have h1 : 1 - ‖mobiusDisk a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
      rw [mobiusDisk, norm_div, div_pow, one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr hd)).ne', hdiff]
    have hden_ge : 1 - ‖a‖ ≤ ‖1 - star a * z‖ := by
      have h1' : ‖(1 : ℂ)‖ - ‖star a * z‖ ≤ ‖1 - star a * z‖ := norm_sub_norm_le 1 (star a * z)
      rw [norm_one, norm_mul, norm_star] at h1'
      nlinarith [norm_nonneg a, norm_nonneg z]
    have hden_sq : (1 - ‖a‖) ^ 2 ≤ ‖1 - star a * z‖ ^ 2 := by nlinarith
    have hnum_nn : 0 ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      have : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
      have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    rw [h1]
    have hle := div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos h1a) hden_sq
    have hsimp : (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / (1 - ‖a‖) ^ 2 =
        ((1 + ‖a‖) / (1 - ‖a‖)) * (1 - ‖z‖ ^ 2) := by
      have : 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) := by ring
      rw [this]; field_simp [h1a.ne']
    linarith
  let C : ℝ := (1 + ‖a‖) / (1 - ‖a‖)
  have hC : 0 < C := div_pos (by linarith [norm_nonneg a]) h1a
  let δ : ℝ := min (1 / 2) (min ε 1 / (4 * C))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (lt_min hε one_pos) (by positivity))
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, fun z hz hzr => ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz2 : 1 - ‖z‖ ^ 2 ≤ 2 * δ := by
    have : 1 - ‖z‖ ≤ δ := by linarith
    nlinarith [norm_nonneg z]
  have hmb := hbound z hz
  have hsmall : 1 - ‖mobiusDisk a z‖ ^ 2 ≤ min ε 1 / 2 := by
    have h1 : C * (1 - ‖z‖ ^ 2) ≤ C * (2 * δ) := mul_le_mul_of_nonneg_left h1mz2 hC.le
    have h2 : δ ≤ min ε 1 / (4 * C) := min_le_right _ _
    have h3 : C * (2 * δ) ≤ min ε 1 / 2 := by
      have : C * (2 * (min ε 1 / (4 * C))) = min ε 1 / 2 := by field_simp [hC.ne']; ring
      nlinarith
    linarith
  have hnorm_lt1 : ‖mobiusDisk a z‖ < 1 := mobiusDisk_norm_lt_one ha hz1
  have hdiff1 : 1 - ‖mobiusDisk a z‖ ≤ 1 - ‖mobiusDisk a z‖ ^ 2 := by
    nlinarith [norm_nonneg (mobiusDisk a z)]
  have hmin_le : min ε 1 / 2 < ε := by
    have : min ε 1 ≤ ε := min_le_left _ _
    linarith
  linarith

/-- Dividing a holomorphic function `h` on `𝔻` by one Blaschke factor at a zero `a ∈ 𝔻` preserves
    holomorphy, boundary modulus `→ 1`, and maps `𝔻 → 𝔻`. -/
lemma div_blaschkeFactor_of_zero {h : ℂ → ℂ} {a : ℂ} (ha : ‖a‖ < 1)
    (hh_diff : DifferentiableOn ℂ h (ball 0 1))
    (hh_maps : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ < 1)
    (hh_proper : ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖h z‖)
    (hzero : h a = 0) :
    ∃ h₁ : ℂ → ℂ,
      DifferentiableOn ℂ h₁ (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, h z = mobiusDisk a z * h₁ z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖h₁ z‖ ≤ 1) ∧
      (∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖h₁ z‖) := by
  let h₁ : ℂ → ℂ := fun z => (1 - star a * z) * dslope h a z
  have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha
  have hh₁_diff : DifferentiableOn ℂ h₁ (ball 0 1) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const (star a)).mul differentiableOn_id)).mul
      ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ha_ball)).mpr hh_diff)
  have hfac : ∀ z ∈ ball (0 : ℂ) 1, h z = mobiusDisk a z * h₁ z := by
    intro z hz
    have hd : 1 - star a * z ≠ 0 := mobiusDisk_denom_ne_zero ha (mem_ball_zero_iff.mp hz).le
    have hds : (z - a) * dslope h a z = h z := by
      simpa [hzero, smul_eq_mul] using sub_smul_dslope h a z
    rw [mobiusDisk]; dsimp [h₁]
    simp only [Complex.star_def] at hd ⊢
    rw [div_mul_eq_mul_div, ← mul_assoc, mul_comm (z - a), mul_assoc, mul_div_cancel_left₀ _ hd, hds]
  -- Boundary limit `‖h₁ z‖ → 1` as `‖z‖ → 1⁻` (since `‖h z‖ → 1` and `‖mobiusDisk a z‖ < 1`,
  -- AND `‖h₁ z‖ = ‖h z‖ / ‖mobiusDisk a z‖ → 1`!).
  have hh₁_proper : ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖h₁ z‖ := by
    intro ε hε
    obtain ⟨r, hr, hhr⟩ := hh_proper ε hε
    refine ⟨max r ((‖a‖ + 1) / 2), ⟨lt_of_lt_of_le hr.1 (le_max_left _ _), max_lt hr.2 (by linarith)⟩,
      fun z hz hzr => ?_⟩
    have hzr1 : r ≤ ‖z‖ := le_trans (le_max_left _ _) hzr
    have hza : z ≠ a := by
      intro heq; rw [heq] at hzr
      have : (‖a‖ + 1) / 2 ≤ ‖a‖ := le_trans (le_max_right _ _) hzr
      linarith
    have hmb_lt1 : ‖mobiusDisk a z‖ < 1 := mobiusDisk_norm_lt_one ha (mem_ball_zero_iff.mp hz)
    have hmb_pos : 0 < ‖mobiusDisk a z‖ := by
      rw [mobiusDisk, norm_div]
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hza))
        (norm_pos_iff.mpr (mobiusDisk_denom_ne_zero ha (mem_ball_zero_iff.mp hz).le))
    have h1 := hhr z hz hzr1
    have heq : ‖h z‖ = ‖mobiusDisk a z‖ * ‖h₁ z‖ := by rw [hfac z hz, norm_mul]
    nlinarith [norm_nonneg (h₁ z)]
  -- Maximum modulus principle on `closedBall 0 R` (`R ↑ 1`) gives `‖h₁ z‖ ≤ 1` for ALL `z ∈ 𝔻`!
  have hh₁_le1 : ∀ z ∈ ball (0 : ℂ) 1, ‖h₁ z‖ ≤ 1 := by
    intro z hz
    by_contra hgt
    push_neg at hgt
    set ε : ℝ := (‖h₁ z‖ - 1) / 2
    have hε : 0 < ε := by positivity
    -- Pick `R ∈ (‖z‖, 1)` close enough to `1` so `‖mobiusDisk a w‖ > 1 / (1 + ε)` on `sphere 0 R`!
    obtain ⟨r₀, hr₀, hmb_near⟩ := blaschkeFactor_tendsto_norm_one ha (ε / (1 + ε)) (by positivity)
    let R : ℝ := max (max r₀ ‖z‖) ((max r₀ ‖z‖ + 1) / 2)
    have hR_lt1 : R < 1 := by
      have hm : max r₀ ‖z‖ < 1 := max_lt hr₀.2 (mem_ball_zero_iff.mp hz)
      exact max_lt hm (by linarith)
    have hR_gt_z : ‖z‖ < R := by
      have hm : max r₀ ‖z‖ < 1 := max_lt hr₀.2 (mem_ball_zero_iff.mp hz)
      have h1 : ‖z‖ ≤ max r₀ ‖z‖ := le_max_right _ _
      have h2 : max r₀ ‖z‖ < (max r₀ ‖z‖ + 1) / 2 := by linarith
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (le_max_right _ _))
    have hR_ge_r0 : r₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le hr₀.1 hR_ge_r0
    have hdiff_cl : DiffContOnCl ℂ h₁ (ball 0 R) :=
      ⟨hh₁_diff.mono (ball_subset_ball hR_lt1.le),
        (hh₁_diff.continuousOn.mono (closedBall_subset_ball hR_lt1)).mono closure_ball_subset_closedBall⟩
    have hfront : ∀ w ∈ frontier (ball (0 : ℂ) R), ‖h₁ w‖ ≤ 1 + ε := by
      intro w hw
      rw [frontier_ball (0 : ℂ) hR_pos.ne'] at hw
      have hw_norm : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
      have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_norm ▸ hR_lt1)
      have hmb := hmb_near w hw_ball (hw_norm ▸ hR_ge_r0)
      have h1 : 1 / (1 + ε) < ‖mobiusDisk a w‖ := by
        have : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp [show (1 + ε) ≠ 0 by linarith]; ring
        linarith
      have hmb_pos : 0 < ‖mobiusDisk a w‖ := lt_trans (by positivity) h1
      have hhw : ‖h w‖ < 1 := hh_maps w hw_ball
      have heq : ‖h w‖ = ‖mobiusDisk a w‖ * ‖h₁ w‖ := by rw [hfac w hw_ball, norm_mul]
      have hmul : (1 / (1 + ε)) * ‖h₁ w‖ ≤ ‖mobiusDisk a w‖ * ‖h₁ w‖ :=
        mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
      have hlt1 : (1 / (1 + ε)) * ‖h₁ w‖ < 1 := lt_of_le_of_lt hmul (heq ▸ hhw)
      rw [one_div_mul_eq_div, div_lt_one (by linarith)] at hlt1
      exact hlt1.le
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl hfront
      (subset_closure (mem_ball_zero_iff.mpr hR_gt_z))
    dsimp [ε] at hle; linarith
  exact ⟨h₁, hh₁_diff, hfac, hh₁_le1, hh₁_proper⟩

/-- **Finite Blaschke Product Theorem:** Every proper holomorphic map `h : 𝔻 → 𝔻` is a finite
    Blaschke product `h(z) = λ ∏_{j : Fin m} mobiusDisk (a j) z` with `‖λ‖ = 1` and `‖a j‖ < 1`. -/
theorem proper_holomorphic_disk_is_blaschke {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball 0 1))
    (hh_maps : ∀ z ∈ ball (0 : ℂ) 1, ‖h z‖ < 1)
    (hh_proper : ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖h z‖) :
    ∃ (m : ℕ) (lam : ℂ) (a : Fin m → ℂ),
      ‖lam‖ = 1 ∧ (∀ j, ‖a j‖ < 1) ∧
      ∀ z ∈ ball (0 : ℂ) 1, h z = lam * ∏ j : Fin m, mobiusDisk (a j) z := by
  -- Every zero of `h` lies in compact `closedBall 0 r₀` where `‖h z‖ > 1/2` outside `r₀`.
  -- By strong induction on the sum of analytic orders of `h` on `closedBall 0 r₀` (finite by compactness
  -- + isolated zeros since `h` is nonconstant!):
  -- First prove the base case: a nonvanishing proper holomorphic map `𝔻 → 𝔻̄` is a constant of norm 1!
  have hnonvanish : ∀ q : ℂ → ℂ, DifferentiableOn ℂ q (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ 1) →
      (∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0) →
      (∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖q z‖) →
      ∃ lam : ℂ, ‖lam‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, q z = lam := by
    intro q hq_diff hq_le1 hq_nz hq_prop
    -- `q⁻¹` is holomorphic on `𝔻` and `‖q⁻¹ z‖ → 1` as `‖z‖ → 1⁻`, so by Maximum Modulus Principle
    -- `‖q⁻¹ z‖ ≤ 1`, hence `‖q z‖ = 1` for all `z ∈ 𝔻`!
    have hq_norm1 : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ = 1 := by
      intro z hz
      refine le_antisymm (hq_le1 z hz) ?_
      by_contra hlt
      push_neg at hlt
      have hqinv_gt1 : 1 < ‖(q z)⁻¹‖ := by
        rw [norm_inv, one_lt_inv₀ (norm_pos_iff.mpr (hq_nz z hz))]; exact hlt
      set ε : ℝ := (‖(q z)⁻¹‖ - 1) / 2
      have hε : 0 < ε := by positivity
      obtain ⟨r₀, hr₀, hprop⟩ := hq_prop (ε / (1 + ε)) (by positivity)
      let R : ℝ := max (max r₀ ‖z‖) ((max r₀ ‖z‖ + 1) / 2)
      have hm : max r₀ ‖z‖ < 1 := max_lt hr₀.2 (mem_ball_zero_iff.mp hz)
      have hR_lt1 : R < 1 := max_lt hm (by linarith)
      have hR_gt_z : ‖z‖ < R := lt_of_le_of_lt (le_max_right r₀ ‖z‖) (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      have hR_ge_r0 : r₀ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
      have hR_pos : 0 < R := lt_of_lt_of_le hr₀.1 hR_ge_r0
      have hqinv_diff : DifferentiableOn ℂ (fun w => (q w)⁻¹) (ball 0 1) :=
        hq_diff.inv hq_nz
      have hdiff_cl : DiffContOnCl ℂ (fun w => (q w)⁻¹) (ball 0 R) :=
        ⟨hqinv_diff.mono (ball_subset_ball hR_lt1.le),
          (hqinv_diff.continuousOn.mono (closedBall_subset_ball hR_lt1)).mono closure_ball_subset_closedBall⟩
      have hfront : ∀ w ∈ frontier (ball (0 : ℂ) R), ‖(q w)⁻¹‖ ≤ 1 + ε := by
        intro w hw
        rw [frontier_ball (0 : ℂ) hR_pos.ne'] at hw
        have hw_norm : ‖w‖ = R := mem_sphere_zero_iff_norm.mp hw
        have hw_ball : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_norm ▸ hR_lt1)
        have h1 := hprop w hw_ball (hw_norm ▸ hR_ge_r0)
        have h2 : 1 / (1 + ε) < ‖q w‖ := by
          have : 1 - ε / (1 + ε) = 1 / (1 + ε) := by field_simp [show (1 + ε) ≠ 0 by linarith]; ring
          linarith
        rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr (hq_nz w hw_ball)) (by linarith)]
        simpa [one_div] using h2.le
      have hle := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff_cl hfront
        (subset_closure (mem_ball_zero_iff.mpr hR_gt_z))
      dsimp [ε] at hle; linarith
    -- A holomorphic function of constant modulus `1` on connected `ball 0 1` is constant!
    have hconst : ∀ z ∈ ball (0 : ℂ) 1, q z = q 0 := by
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hmax : IsMaxOn (fun w => ‖q w‖) (ball 0 1) 0 := fun w hw => by
        change ‖q w‖ ≤ ‖q 0‖
        rw [hq_norm1 w hw, hq_norm1 0 h0]
      exact fun z hz =>
        Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected isOpen_ball
          hq_diff h0 hmax hz
    exact ⟨q 0, hq_norm1 0 (mem_ball_self one_pos), hconst⟩
  -- Finitely many zeros counted with multiplicity: extract all zeros via compactness of `closedBall 0 r₀`.
  obtain ⟨r₀, hr₀, hzero_bound⟩ := hh_proper (1 / 2) (by norm_num)
  have hh_nc : ∀ z ∈ ball (0 : ℂ) 1, analyticOrderAt h z ≠ ⊤ := by
    intro z hz htop
    have hfreq : ∃ᶠ w in 𝓝[≠] z, h w = 0 :=
      ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
    have hzero_all := (hh_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      analyticOnNhd_const (convex_ball 0 1).isPreconnected hz hfreq
    let w : ℂ := (((r₀ + 1) / 2 : ℝ) : ℂ)
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr₀.1])]; linarith [hr₀.2]
    have hw_ge : r₀ ≤ ‖w‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr₀.1])]; linarith [hr₀.2]
    have hgt := hzero_bound w hw_ball hw_ge
    rw [hzero_all hw_ball, norm_zero] at hgt
    linarith
  -- Every point `z ∈ closedBall 0 r₀` has a neighborhood where `h` has no other zeros; compactness gives
  -- a finite set `Z ⊆ closedBall 0 r₀` containing all zeros of `h` in `ball 0 1`!
  have hZ_fin : ({z ∈ ball (0 : ℂ) 1 | h z = 0}).Finite := by
    have hsub : {z ∈ ball (0 : ℂ) 1 | h z = 0} ⊆ closedBall 0 r₀ := by
      rintro z ⟨hz, hhz⟩
      by_contra hnot
      rw [mem_closedBall_zero_iff, not_le] at hnot
      have hgt := hzero_bound z hz hnot.le
      rw [hhz, norm_zero] at hgt; linarith
    have hiso : ∀ z ∈ closedBall (0 : ℂ) r₀, ∃ δ > 0, ∀ w ∈ ball z δ, w ≠ z → h w ≠ 0 := by
      intro z hz
      have hz_ball : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr₀.2 hz
      have hne_ev := ((hh_diff.analyticAt (isOpen_ball.mem_nhds hz_ball)).eventually_eq_zero_or_eventually_ne_zero).resolve_left
        (fun hev => hh_nc z hz_ball (analyticOrderAt_eq_top.mpr hev))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_ev
      obtain ⟨δ, hδ, hne⟩ := hne_ev
      exact ⟨δ, hδ, fun w hw hwne => hne (mem_ball.mp hw) hwne⟩
    choose δ hδ_pos hδ_ne using hiso
    have hcov : closedBall (0 : ℂ) r₀ ⊆ ⋃ z : closedBall (0 : ℂ) r₀, ball (z : ℂ) (δ z z.2) :=
      fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hδ_pos z hz)⟩
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) r₀).elim_finite_subcover
      (fun z : closedBall (0 : ℂ) r₀ => ball (z : ℂ) (δ z z.2))
      (fun _ => isOpen_ball) hcov
    refine (t.image (fun z : closedBall (0 : ℂ) r₀ => (z : ℂ))).finite_toSet.subset fun w hw => ?_
    have hw_cov := ht (hsub hw)
    simp only [mem_iUnion, Finset.mem_coe, Finset.mem_image] at hw_cov ⊢
    rcases hw_cov with ⟨z, hzt, hwball⟩
    refine ⟨z, hzt, ?_⟩
    by_contra hne
    exact hδ_ne z z.2 w hwball (Ne.symm hne) hw.2
  -- Total multiplicity `M := ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt h z` drops strictly by 1
  -- each time we divide by a Blaschke factor! Prove by induction on `N ≥ total multiplicity`.
  have hind : ∀ (N : ℕ) (q : ℂ → ℂ),
      DifferentiableOn ℂ q (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ ≤ 1) →
      (∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ → 1 - ε < ‖q z‖) →
      (∀ F : Finset ℂ, (∀ z ∈ F, z ∈ ball (0 : ℂ) 1) → (∑ z ∈ F, analyticOrderNatAt q z) ≤ N) →
      ∃ (m : ℕ) (lam : ℂ) (a : Fin m → ℂ),
        ‖lam‖ = 1 ∧ (∀ j, ‖a j‖ < 1) ∧
        ∀ z ∈ ball (0 : ℂ) 1, q z = lam * ∏ j : Fin m, mobiusDisk (a j) z := by
    intro N
    induction N with
    | zero =>
      intro q hq_diff hq_le1 hq_prop hsum0
      have hq_nz : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := by
        intro z hz hqz
        have hord_pos : 0 < analyticOrderNatAt q z := by
          have hne_top : analyticOrderAt q z ≠ ⊤ := by
            intro htop
            have hfreq : ∃ᶠ w in 𝓝[≠] z, q w = 0 :=
              ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
            have hall := (hq_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
              analyticOnNhd_const (convex_ball 0 1).isPreconnected hz hfreq
            obtain ⟨r1, hr1, hpr1⟩ := hq_prop (1 / 2) (by norm_num)
            let w : ℂ := (((r1 + 1) / 2 : ℝ) : ℂ)
            have hw1 : w ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1.1])]; linarith [hr1.2]
            have hw2 : r1 ≤ ‖w‖ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1.1])]; linarith [hr1.2]
            have hgt := hpr1 w hw1 hw2
            rw [hall hw1, norm_zero] at hgt; linarith
          have hord_ne0 : analyticOrderAt q z ≠ 0 :=
            (hq_diff.analyticAt (isOpen_ball.mem_nhds hz)).analyticOrderAt_ne_zero.mpr hqz
          rw [analyticOrderNatAt]
          exact Nat.pos_of_ne_zero (fun h0 => hord_ne0 ((ENat.toNat_eq_zero.mp h0).resolve_right hne_top))
        have hle0 := hsum0 {z} (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hz)
        simp only [Finset.sum_singleton] at hle0
        omega
      obtain ⟨lam, hlam, hq_eq⟩ := hnonvanish q hq_diff hq_le1 hq_nz hq_prop
      exact ⟨0, lam, Fin.elim0, hlam, fun j => j.elim0, fun z hz => by simpa using hq_eq z hz⟩
    | succ N ih =>
      intro q hq_diff hq_le1 hq_prop hsum_le
      by_cases hex : ∃ a ∈ ball (0 : ℂ) 1, q a = 0
      · rcases hex with ⟨a, ha_ball, hqa⟩
        have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp ha_ball
        have hq_lt1 : ∀ z ∈ ball (0 : ℂ) 1, ‖q z‖ < 1 := fun z hz => by
          refine lt_of_le_of_ne (hq_le1 z hz) fun heq1 => ?_
          have hmax : IsMaxOn (fun w => ‖q w‖) (ball 0 1) z := fun w hw => by
            change ‖q w‖ ≤ ‖q z‖; rw [heq1]; exact hq_le1 w hw
          have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
            isOpen_ball hq_diff hz hmax ha_ball
          have hnorm := congrArg norm hconst
          simp only [Function.const_apply, hqa, norm_zero, heq1] at hnorm
          norm_num at hnorm
        obtain ⟨q₁, hq₁_diff, hfac, hq₁_le1, hq₁_prop⟩ :=
          div_blaschkeFactor_of_zero ha hq_diff hq_lt1 hq_prop hqa
        -- Analytic order drops by 1 at `a` and stays equal at every `z ≠ a`!
        have hsum_q1 : ∀ F : Finset ℂ, (∀ z ∈ F, z ∈ ball (0 : ℂ) 1) →
            (∑ z ∈ F, analyticOrderNatAt q₁ z) ≤ N := by
          intro F hF
          let F' : Finset ℂ := insert a F
          have hF' : ∀ z ∈ F', z ∈ ball (0 : ℂ) 1 := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hzF
            · exact ha_ball
            · exact hF z hzF
          have hmb_ord : ∀ z ∈ ball (0 : ℂ) 1,
              analyticOrderAt (mobiusDisk a) z = if z = a then 1 else 0 := by
            intro z hz
            have hmb_ana : AnalyticAt ℂ (mobiusDisk a) z :=
              (differentiableOn_mobiusDisk ha).analyticAt (isOpen_ball.mem_nhds hz)
            by_cases hza : z = a
            · subst z
              simp only [↓reduceIte]
              have hd0 := mobiusDisk_denom_ne_zero ha ha.le
              exact hmb_ana.analyticOrderAt_eq_natCast.mpr
                ⟨fun w => (1 - star a * w)⁻¹,
                  (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv hd0,
                  inv_ne_zero hd0,
                  Filter.Eventually.of_forall fun w => by simp [mobiusDisk, div_eq_mul_inv, smul_eq_mul]⟩
            · simp only [hza, ↓reduceIte]
              exact hmb_ana.analyticOrderAt_eq_zero.mpr (fun h0 => by
                have hd := mobiusDisk_denom_ne_zero ha (mem_ball_zero_iff.mp hz).le
                exact hza (sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hd)))
          have hord_add : ∀ z ∈ ball (0 : ℂ) 1,
              analyticOrderNatAt q z = (if z = a then 1 else 0) + analyticOrderNatAt q₁ z := by
            intro z hz
            have hq_ana := hq_diff.analyticAt (isOpen_ball.mem_nhds hz)
            have hq1_ana := hq₁_diff.analyticAt (isOpen_ball.mem_nhds hz)
            have hmb_ana := (differentiableOn_mobiusDisk ha).analyticAt (isOpen_ball.mem_nhds hz)
            have hev : q =ᶠ[𝓝 z] (mobiusDisk a) * q₁ :=
              Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) (fun w hw => hfac w hw)
            have h1 : analyticOrderAt q z = analyticOrderAt (mobiusDisk a) z + analyticOrderAt q₁ z := by
              rw [analyticOrderAt_congr hev, analyticOrderAt_mul hmb_ana hq1_ana]
            have hq1_ne_top : analyticOrderAt q₁ z ≠ ⊤ := by
              intro htop
              have hfreq : ∃ᶠ w in 𝓝[≠] z, q₁ w = 0 :=
                ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently
              have hall := (hq₁_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
                analyticOnNhd_const (convex_ball 0 1).isPreconnected hz hfreq
              obtain ⟨r1, hr1, hpr1⟩ := hq₁_prop (1 / 2) (by norm_num)
              let w : ℂ := (((r1 + 1) / 2 : ℝ) : ℂ)
              have hw1 : w ∈ ball (0 : ℂ) 1 := by
                rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1.1])]; linarith [hr1.2]
              have hw2 : r1 ≤ ‖w‖ := by
                rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr1.1])]; linarith [hr1.2]
              have hgt := hpr1 w hw1 hw2
              rw [hall hw1, norm_zero] at hgt; linarith
            rw [analyticOrderNatAt, analyticOrderNatAt, h1, hmb_ord z hz]
            split_ifs with hza
            · rw [ENat.toNat_add (by simp) hq1_ne_top]; simp
            · simp
          have hsum_F' := hsum_le F' hF'
          have hsum_eq : ∑ z ∈ F', analyticOrderNatAt q z =
              1 + ∑ z ∈ F', analyticOrderNatAt q₁ z := by
            rw [Finset.sum_congr rfl (fun z hz => hord_add z (hF' z hz)), Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_ite_eq' F' a (fun _ => 1), if_pos (Finset.mem_insert_self a F)]
          have hF_le_F' : ∑ z ∈ F, analyticOrderNatAt q₁ z ≤ ∑ z ∈ F', analyticOrderNatAt q₁ z :=
            Finset.sum_le_sum_of_subset (Finset.subset_insert a F)
          omega
        obtain ⟨m, lam, b, hlam, hb, hq₁_eq⟩ := ih q₁ hq₁_diff hq₁_le1 hq₁_prop hsum_q1
        refine ⟨m + 1, lam, Fin.cons a b, hlam, Fin.cases ha hb, fun z hz => ?_⟩
        rw [hfac z hz, hq₁_eq z hz, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        ring
      · push_neg at hex
        obtain ⟨lam, hlam, hq_eq⟩ := hnonvanish q hq_diff hq_le1 hex hq_prop
        exact ⟨0, lam, Fin.elim0, hlam, fun j => j.elim0, fun z hz => by simpa using hq_eq z hz⟩
  -- Apply `hind` with `N := ∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt h z`!
  refine hind (∑ z ∈ hZ_fin.toFinset, analyticOrderNatAt h z) h hh_diff
    (fun z hz => (hh_maps z hz).le) hh_proper (fun F hF => ?_)
  have hsub_sum : ∑ z ∈ F, analyticOrderNatAt h z =
      ∑ z ∈ F.filter (fun z => h z = 0), analyticOrderNatAt h z := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ F) fun z hzF hnot => ?_
    have hhz : h z ≠ 0 := by simpa [Finset.mem_filter, hzF] using hnot
    have h0 : analyticOrderAt h z = 0 :=
      (hh_diff.analyticAt (isOpen_ball.mem_nhds (hF z hzF))).analyticOrderAt_eq_zero.mpr hhz
    simp [analyticOrderNatAt, h0]
  rw [hsub_sum]
  refine Finset.sum_le_sum_of_subset fun z hz => ?_
  have hz' := Finset.mem_filter.mp hz
  exact hZ_fin.mem_toFinset.mpr ⟨hF z hz'.1, hz'.2⟩

/-! ### Part 2: Half-Disc Uniformization `U(W) = 1/W - W/T²` Onto `ℍ` -/

/-- Explicit holomorphic inverse of `halfDiscU T (W) = 1/W - W/T²` mapping `ℍ` biholomorphically
    onto the open right half-disc `{W : ℂ | 0 < W.re ∧ ‖W‖ < T}`! -/
def halfDiscUInv (T : ℝ) (u : ℂ) : ℂ :=
  ((T : ℂ) ^ 2 / 2) *
    (Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2) - u)

/-- `halfDiscU T` maps the open right half-disc `{W | 0 < W.re ∧ ‖W‖ < T}` biholomorphically onto `ℍ`. -/
theorem halfDiscU_bijOn_rhp {T : ℝ} (hT : 0 < T) :
    let H := {W : ℂ | 0 < W.re ∧ ‖W‖ < T}
    DifferentiableOn ℂ (halfDiscU T) H ∧
    DifferentiableOn ℂ (halfDiscUInv T) rightHalfPlane ∧
    BijOn (halfDiscU T) H rightHalfPlane ∧
    (∀ W ∈ H, halfDiscUInv T (halfDiscU T W) = W) ∧
    (∀ u ∈ rightHalfPlane, halfDiscU T (halfDiscUInv T u) = u) := by
  intro H
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hc_pos : 0 < 4 / T ^ 2 := by positivity
  have hslit : ∀ u ∈ rightHalfPlane, u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    fun u hu => sq_add_pos_mem_slitPlane hu hc_pos
  have hsq : ∀ u ∈ rightHalfPlane,
      Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2) ^ 2 =
        u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) := fun u hu => by
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (Complex.slitPlane_ne_zero (hslit u hu))]
  have hroot_re : ∀ u ∈ rightHalfPlane,
      u.re < (Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2)).re := by
    intro u hu
    set D : ℂ := u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)
    set r : ℂ := Complex.exp (Complex.log D / 2)
    have hr_re_pos : 0 < r.re := by
      have hD_slit : D ∈ Complex.slitPlane := hslit u hu
      have harg_lt : Complex.arg D < Real.pi := by
        refine lt_of_le_of_ne (Complex.arg_le_pi D) fun heq => ?_
        have hneg := Complex.arg_eq_pi_iff.mp heq
        rcases Complex.mem_slitPlane_iff.mp hD_slit with hre | him
        · linarith [hneg.1]
        · exact him hneg.2
      rw [show r = Complex.exp (Complex.log D / 2) from rfl, Complex.exp_re]
      have him : (Complex.log D / 2).im = Complex.arg D / 2 := by simp [Complex.log_im]
      rw [him]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Complex.neg_pi_lt_arg D], by linarith⟩)
    have hr_sq : r ^ 2 = u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) := hsq u hu
    have hre_eq : r.re ^ 2 - r.im ^ 2 = u.re ^ 2 - u.im ^ 2 + 4 / T ^ 2 := by
      have := congrArg Complex.re hr_sq
      simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re] at this
      have hTsq : T * T = T ^ 2 := (sq T).symm
      rw [hTsq] at this; linarith
    have him_eq : r.re * r.im = u.re * u.im := by
      have := congrArg Complex.im hr_sq
      simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, add_zero] at this; linarith
    have hfact : (r.re ^ 2 - u.re ^ 2) * (r.re ^ 2 + u.im ^ 2) = (4 / T ^ 2) * r.re ^ 2 := by
      linear_combination r.re ^ 2 * hre_eq + (r.re * r.im + u.re * u.im) * him_eq
    have hpos : 0 < r.re ^ 2 - u.re ^ 2 := by
      nlinarith [hfact, sq_pos_of_pos hr_re_pos, sq_nonneg u.im]
    nlinarith [show 0 < u.re from hu]
  have hU_maps : MapsTo (halfDiscU T) H rightHalfPlane := by
    rintro W ⟨hW_re, hW_lt⟩
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hW_re; linarith
    have hre : (halfDiscU T W).re = W.re * (1 / ‖W‖ ^ 2 - 1 / T ^ 2) := by
      dsimp [halfDiscU]
      rw [one_div, Complex.inv_re, show (T : ℂ) ^ 2 = ((T ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.div_ofReal_re, Complex.normSq_eq_norm_sq]
      ring
    rw [rightHalfPlane, mem_setOf_eq, hre]
    have hpos : 0 < 1 / ‖W‖ ^ 2 - 1 / T ^ 2 := by
      rw [sub_pos, one_div_lt_one_div (sq_pos_of_pos hT) (sq_pos_of_pos (norm_pos_iff.mpr hW_ne))]
      nlinarith [norm_nonneg W]
    exact mul_pos hW_re hpos
  have hU_diff : DifferentiableOn ℂ (halfDiscU T) H := by
    intro W hW
    have hW_re : 0 < W.re := hW.1
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hW_re; linarith
    exact ((differentiableWithinAt_const 1).div differentiableWithinAt_id hW_ne).sub
      (differentiableWithinAt_id.div_const _)
  have hInv_diff : DifferentiableOn ℂ (halfDiscUInv T) rightHalfPlane := by
    intro u hu
    have hD_diff : DifferentiableAt ℂ (fun v : ℂ => v ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) u := by fun_prop
    have hlog := (Complex.differentiableAt_log (hslit u hu)).comp u hD_diff
    have hexp := (hlog.div_const 2).cexp
    exact ((differentiableAt_const _).mul (hexp.sub differentiableAt_id)).differentiableWithinAt
  have hInv_maps : MapsTo (halfDiscUInv T) rightHalfPlane H := by
    intro u hu
    set r : ℂ := Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2)
    have hr_gt : u.re < r.re := hroot_re u hu
    have hre_pos : 0 < (halfDiscUInv T u).re := by
      have : (halfDiscUInv T u).re = (T ^ 2 / 2) * (r.re - u.re) := by
        simp only [halfDiscUInv, r, Complex.mul_re, Complex.sub_re]
        have h1 : (((T : ℂ) ^ 2 / 2)).re = T ^ 2 / 2 := by norm_cast
        have h2 : (((T : ℂ) ^ 2 / 2)).im = 0 := by norm_cast
        rw [h1, h2]; ring
      rw [this]
      exact mul_pos (by positivity) (by linarith)
    have hnorm_lt : ‖halfDiscUInv T u‖ < T := by
      -- Notice `(r - u) * (r + u) = r² - u² = 4 / T²`, and `‖r - u‖ < ‖r + u‖` because `r.re > 0, u.re > 0`
      -- and `r.im * u.im ≥ 0` (since `r.re * r.im = u.re * u.im` and `r.re, u.re > 0`!)!
      -- Therefore `‖r - u‖² < ‖r - u‖ * ‖r + u‖ = 4 / T²`, so `‖r - u‖ < 2 / T`,
      -- whence `‖(T²/2)(r - u)‖ < T`!!
      have hr_sq : r ^ 2 = u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) := hsq u hu
      have hprod : (r - u) * (r + u) = ((4 / T ^ 2 : ℝ) : ℂ) := by linear_combination hr_sq
      have him_eq : r.re * r.im = u.re * u.im := by
        have := congrArg Complex.im hr_sq
        simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, add_zero] at this; linarith
      have him_nn : 0 ≤ r.im * u.im := by
        have hr_pos : 0 < r.re := lt_trans hu hr_gt
        have : r.re * (r.im * u.im) = u.re * u.im ^ 2 := by linear_combination u.im * him_eq
        nlinarith [sq_nonneg u.im, show 0 < u.re from hu]
      have hlt_sq : ‖r - u‖ ^ 2 < ‖r + u‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]
        have hr_pos : 0 < r.re := lt_trans hu hr_gt
        nlinarith [mul_pos hr_pos (show 0 < u.re from hu)]
      have hlt : ‖r - u‖ < ‖r + u‖ := by nlinarith [norm_nonneg (r - u), norm_nonneg (r + u)]
      have hprod_norm : ‖r - u‖ * ‖r + u‖ = 4 / T ^ 2 := by
        rw [← norm_mul, hprod, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      have hru_lt : ‖r - u‖ < 2 / T := by
        have hsq_lt : ‖r - u‖ ^ 2 < (2 / T) ^ 2 := by
          have : (2 / T) ^ 2 = 4 / T ^ 2 := by ring
          nlinarith [norm_nonneg (r - u)]
        nlinarith [norm_nonneg (r - u), show (0 : ℝ) < 2 / T by positivity]
      rw [show halfDiscUInv T u = ((T ^ 2 / 2 : ℝ) : ℂ) * (r - u) by simp [halfDiscUInv, r],
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hposT : 0 < T ^ 2 / 2 := by positivity
      calc (T ^ 2 / 2) * ‖r - u‖ < (T ^ 2 / 2) * (2 / T) := mul_lt_mul_of_pos_left hru_lt hposT
        _ = T := by field_simp [hT.ne']
    exact ⟨hre_pos, hnorm_lt⟩
  have hright : ∀ u ∈ rightHalfPlane, halfDiscU T (halfDiscUInv T u) = u := by
    intro u hu
    set r : ℂ := Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2)
    have hr_sq : r ^ 2 = u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ) := hsq u hu
    have hW_ne : halfDiscUInv T u ≠ 0 := by
      have hre := (hInv_maps hu).1
      intro h0; rw [h0, Complex.zero_re] at hre; linarith
    have hrmu_ne : r - u ≠ 0 := by
      intro h0; apply hW_ne
      change ((T : ℂ) ^ 2 / 2) * (r - u) = 0
      rw [h0, mul_zero]
    have h4T : ((4 / T ^ 2 : ℝ) : ℂ) = 4 / (T : ℂ) ^ 2 := by push_cast; rfl
    rw [h4T] at hr_sq
    dsimp [halfDiscU, halfDiscUInv]
    change 1 / (((T : ℂ) ^ 2 / 2) * (r - u)) - (((T : ℂ) ^ 2 / 2) * (r - u)) / (T : ℂ) ^ 2 = u
    field_simp [hT_ne, hrmu_ne] at hr_sq ⊢
    linear_combination -hr_sq
  have hleft : ∀ W ∈ H, halfDiscUInv T (halfDiscU T W) = W := by
    rintro W ⟨hW_re, hW_lt⟩
    have hW_ne : W ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hW_re; linarith
    set u := halfDiscU T W
    have hu : u ∈ rightHalfPlane := hU_maps ⟨hW_re, hW_lt⟩
    set r : ℂ := Complex.exp (Complex.log (u ^ 2 + ((4 / T ^ 2 : ℝ) : ℂ)) / 2)
    have hr_sq : r ^ 2 = (1 / W + W / (T : ℂ) ^ 2) ^ 2 := by
      rw [hsq u hu, show ((4 / T ^ 2 : ℝ) : ℂ) = 4 / (T : ℂ) ^ 2 by push_cast; rfl]
      dsimp [u, halfDiscU]
      field_simp [hT_ne, hW_ne]; ring
    have hsum_re : 0 < (1 / W + W / (T : ℂ) ^ 2).re := by
      rw [Complex.add_re, one_div, Complex.inv_re,
        show (T : ℂ) ^ 2 = ((T ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re]
      exact add_pos (div_pos hW_re (Complex.normSq_pos.mpr hW_ne)) (div_pos hW_re (sq_pos_of_pos hT))
    have hr_re : 0 < r.re := lt_trans hu (hroot_re u hu)
    have hr_eq : r = 1 / W + W / (T : ℂ) ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr_sq with h1 | h2
      · exact h1
      · exfalso
        have := congrArg Complex.re h2
        simp only [Complex.neg_re] at this
        linarith
    change ((T : ℂ) ^ 2 / 2) * (r - (1 / W - W / (T : ℂ) ^ 2)) = W
    rw [hr_eq]
    field_simp [hT_ne, hW_ne]; ring
  have hbij : BijOn (halfDiscU T) H rightHalfPlane :=
    ⟨hU_maps, fun W₁ hW₁ W₂ hW₂ heq => by rw [← hleft W₁ hW₁, ← hleft W₂ hW₂, heq],
      fun u hu => ⟨halfDiscUInv T u, hInv_maps hu, hright u hu⟩⟩
  exact ⟨hU_diff, hInv_diff, hbij, hleft, hright⟩

/-! ### Part 3: No-Holes Criterion for Half-Disc Preimage Components `V_h ⊂ U_s` -/

/-- Any connected component `V` of `{z ∈ U_s | 0 < (W z).re ∧ ‖W z‖ < T}` (where `W(z) = s v / P(z) - 1/2`
    is holomorphic on `U_s`, a bounded no-holes component of `P⁻¹(Δ_s)`) has no holes! -/
theorem hasNoHoles_halfDisc_preimage_component {U_s : Set ℂ} (hUs : HasNoHoles U_s)
    {W : ℂ → ℂ} (hW_diff : DifferentiableOn ℂ W U_s) {T : ℝ} (hT : 0 < T)
    {c : ℂ} (hc_Us : c ∈ U_s) (hc_re : 0 < (W c).re) (hc_norm : ‖W c‖ < T) :
    HasNoHoles (connectedComponentIn {z ∈ U_s | 0 < (W z).re ∧ ‖W z‖ < T} c) := by
  set S : Set ℂ := {z ∈ U_s | 0 < (W z).re ∧ ‖W z‖ < T}
  set V : Set ℂ := connectedComponentIn S c
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzUs, hzre, hznorm⟩
    have hcont : ContinuousAt W z := (hW_diff.differentiableAt (hUs.1.mem_nhds hzUs)).continuousAt
    have hopenW : IsOpen {w : ℂ | 0 < w.re ∧ ‖w‖ < T} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
    exact Filter.inter_mem (hUs.1.mem_nhds hzUs) (hcont.preimage_mem_nhds (hopenW.mem_nhds ⟨hzre, hznorm⟩))
  have hV_open : IsOpen V := hS_open.connectedComponentIn
  have hV_conn : IsConnected V := ⟨⟨c, mem_connectedComponentIn ⟨hc_Us, hc_re, hc_norm⟩⟩, isPreconnected_connectedComponentIn⟩
  refine ⟨hV_open, hV_conn, fun Ω hΩ_open hΩ_conn hΩ_bdd hΩ_front => ?_⟩
  -- Since `frontier Ω ⊆ V ⊆ U_s` and `U_s` has no holes, `Ω ⊆ U_s`!
  have hΩ_Us : Ω ⊆ U_s := hUs.2.2 Ω hΩ_open hΩ_conn hΩ_bdd (hΩ_front.trans (connectedComponentIn_subset S c |>.trans (fun _ h => h.1)))
  -- Moreover `closure Ω = Ω ∪ frontier Ω ⊆ U_s`, so `W` and `exp (-W)` are `DiffContOnCl` on `Ω`!
  have hcl_Us : closure Ω ⊆ U_s := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact hΩ_Us hxΩ
    · exact (connectedComponentIn_subset S c (hΩ_front ⟨hx, by rwa [hΩ_open.interior_eq]⟩)).1
  have hfront_ne : (frontier Ω).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hΩ_closed : IsClosed Ω := by
      rw [← closure_eq_iff_isClosed]
      refine Subset.antisymm (fun x hx => ?_) subset_closure
      by_contra hxΩ
      have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ_open.interior_eq]⟩
      rw [hempty] at hxfr; exact hxfr
    have hclopen : IsClopen Ω := ⟨hΩ_closed, hΩ_open⟩
    have hΩ_univ : Ω = univ := isClopen_iff.mp hclopen |>.resolve_left hΩ_conn.nonempty.ne_empty
    obtain ⟨M, hM⟩ := hΩ_bdd.subset_closedBall (0 : ℂ)
    have hle := mem_closedBall_zero_iff.mp (hM (by rw [hΩ_univ]; trivial : ((max M 0 + 1 : ℝ) : ℂ) ∈ Ω))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith [le_max_left M 0]
  have hfront_comp : IsCompact (frontier Ω) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- Max modulus on `W` gives `‖W z‖ < T` on `Ω`; max modulus on `exp (-W)` gives `(W z).re > 0` on `Ω`!
  have hW_cl : DiffContOnCl ℂ W Ω := ⟨hW_diff.mono hΩ_Us, hW_diff.continuousOn.mono hcl_Us⟩
  have hexp_cl : DiffContOnCl ℂ (fun z => Complex.exp (-W z)) Ω :=
    ⟨(hW_diff.mono hΩ_Us).neg.cexp, (hW_diff.mono hcl_Us).neg.cexp.continuousOn⟩
  obtain ⟨z₁, hz₁, hmax1⟩ := hfront_comp.exists_isMaxOn hfront_ne
    (continuous_norm.comp_continuousOn (hW_diff.continuousOn.mono (frontier_subset_closure.trans hcl_Us)))
  obtain ⟨z₂, hz₂, hmax2⟩ := hfront_comp.exists_isMaxOn hfront_ne
    (continuous_norm.comp_continuousOn (((hW_diff.mono hcl_Us).neg.cexp).continuousOn.mono frontier_subset_closure))
  have hz₁_lt : ‖W z₁‖ < T := (connectedComponentIn_subset S c (hΩ_front hz₁)).2.2
  have hz₂_lt : ‖Complex.exp (-W z₂)‖ < 1 := by
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_lt_one_iff]
    linarith [(connectedComponentIn_subset S c (hΩ_front hz₂)).2.1]
  have hΩ_S : Ω ⊆ S := fun z hz => by
    refine ⟨hΩ_Us hz, ?_, ?_⟩
    · have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hΩ_bdd hexp_cl
        (fun u hu => hmax2 hu) (subset_closure hz)
      have hlt : Real.exp (-(W z).re) < 1 := by
        simpa [Complex.norm_exp, Complex.neg_re] using lt_of_le_of_lt hle hz₂_lt
      linarith [Real.exp_lt_one_iff.mp hlt]
    · exact lt_of_le_of_lt (Complex.norm_le_of_forall_mem_frontier_norm_le hΩ_bdd hW_cl
        (fun u hu => hmax1 hu) (subset_closure hz)) hz₁_lt
  have hΩV_conn : IsPreconnected (Ω ∪ V) := by
    have hΩ_cl : IsPreconnected (Ω ∪ {z₁}) :=
      hΩ_conn.isPreconnected.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.mpr (frontier_subset_closure hz₁)))
    have h1 := hΩ_cl.union z₁ (Or.inr rfl) (hΩ_front hz₁) hV_conn.isPreconnected
    have heq : (Ω ∪ {z₁}) ∪ V = Ω ∪ V := by
      ext x; constructor
      · rintro ((hx | rfl) | hx)
        · exact Or.inl hx
        · exact Or.inr (hΩ_front hz₁)
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
    rwa [heq] at h1
  exact subset_union_left.trans
    (hΩV_conn.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn ⟨hc_Us, hc_re, hc_norm⟩))
      (union_subset hΩ_S (connectedComponentIn_subset S c)))

end DualSmale.Proofs
end
end
