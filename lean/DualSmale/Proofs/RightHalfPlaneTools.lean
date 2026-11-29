/-
DualSmale — Right-half-plane Schwarz–Pick, Julia's lemma, rational comparison-domain inverse G,
and half-disc uniformization U(W) = 1/W - W/T² for Section 2.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.RatPos
public import DualSmale.Proofs.RationalPositivity
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Complex Filter Metric Set Topology
open scoped Topology

/-- The open right half-plane `ℍ = {z : ℂ | 0 < z.re}`. -/
def rightHalfPlane : Set ℂ :=
  {z : ℂ | 0 < z.re}

lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

/-! ### Part 1: Schwarz–Pick for Maps into the Right Half-Plane & Julia's Lemma -/

/-- Exact norm identity `‖a + star b‖² - ‖a - b‖² = 4 a.re b.re` for `a, b : ℂ`. -/
lemma norm_add_star_sq_sub_norm_sub_sq (a b : ℂ) :
    ‖a + star b‖ ^ 2 - ‖a - b‖ ^ 2 = 4 * a.re * b.re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- For `a, b ∈ ℍ`, `a + star b ≠ 0` and `‖(a - b) / (a + star b)‖ < 1`. -/
lemma rhp_cayley_norm_lt_one {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    a + star b ≠ 0 ∧ ‖(a - b) / (a + star b)‖ < 1 := by
  have hne : a + star b ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
    linarith
  refine ⟨hne, ?_⟩
  rw [norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  have hdiff := norm_add_star_sq_sub_norm_sub_sq a b
  have hpos : 0 < 4 * a.re * b.re := by positivity
  nlinarith [norm_nonneg (a - b), norm_nonneg (a + star b)]

/-- Lower bound `|a.re - b.re| / (a.re + b.re) ≤ ‖(a - b) / (a + star b)‖` on `ℍ`. -/
lemma abs_re_sub_div_add_le_rhp_cayley {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    |a.re - b.re| / (a.re + b.re) ≤ ‖(a - b) / (a + star b)‖ := by
  have hne : a + star b ≠ 0 := (rhp_cayley_norm_lt_one ha hb).1
  have hden_pos : 0 < a.re + b.re := by linarith
  have hnorm_pos : 0 < ‖a + star b‖ := norm_pos_iff.mpr hne
  rw [norm_div, div_le_div_iff₀ hden_pos hnorm_pos]
  have hsq : (|a.re - b.re| * ‖a + star b‖) ^ 2 ≤ (‖a - b‖ * (a.re + b.re)) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
    have hdiff : ‖a - b‖ ^ 2 * (a.re + b.re) ^ 2 - (a.re - b.re) ^ 2 * ‖a + star b‖ ^ 2 =
        4 * a.re * b.re * (a.im - b.im) ^ 2 := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hnn : 0 ≤ 4 * a.re * b.re * (a.im - b.im) ^ 2 := by positivity
    linarith
  have hL : 0 ≤ |a.re - b.re| * ‖a + star b‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hR : 0 ≤ ‖a - b‖ * (a.re + b.re) := mul_nonneg (norm_nonneg _) hden_pos.le
  nlinarith

/-- **Schwarz–Pick from the unit disc into the right half-plane `ℍ`:**
    if `h : 𝔻 → ℍ` is holomorphic, then `|Re h(0) - Re h(z)| / (Re h(0) + Re h(z)) ≤ ‖z‖`. -/
theorem schwarz_pick_disk_to_rhp {h : ℂ → ℂ}
    (hh_diff : DifferentiableOn ℂ h (ball 0 1))
    (hh_rhp : ∀ z ∈ ball 0 1, 0 < (h z).re)
    {z : ℂ} (hz : z ∈ ball 0 1) :
    |(h 0).re - (h z).re| / ((h 0).re + (h z).re) ≤ ‖z‖ := by
  have h0 : 0 < (h 0).re := hh_rhp 0 (mem_ball_self one_pos)
  have hz_re : 0 < (h z).re := hh_rhp z hz
  let g : ℂ → ℂ := fun w => (h w - h 0) / (h w + star (h 0))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun w hw =>
    ((hh_diff w hw).sub (differentiableWithinAt_const _)).div
      ((hh_diff w hw).add (differentiableWithinAt_const _))
      (rhp_cayley_norm_lt_one (hh_rhp w hw) h0).1
  have hg_maps : MapsTo g (ball 0 1) (closedBall 0 1) := fun w hw =>
    mem_closedBall_zero_iff.mpr (rhp_cayley_norm_lt_one (hh_rhp w hw) h0).2.le
  have hg0 : g 0 = 0 := by simp [g]
  have hschwarz : ‖g z‖ ≤ ‖z‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hg_diff hg_maps hg0 (mem_ball_zero_iff.mp hz)
  have hlow := abs_re_sub_div_add_le_rhp_cayley hz_re h0
  rw [abs_sub_comm, add_comm (h z).re (h 0).re] at hlow
  exact hlow.trans hschwarz

/-- **Schwarz–Pick on the right half-plane `ℍ`:**
    if `F : ℍ → ℍ` is holomorphic, then for all `z, w ∈ ℍ`,
    `‖(F z - F w) / (F z + star (F w))‖ ≤ ‖(z - w) / (z + star w)‖`. -/
theorem schwarz_pick_rhp {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F rightHalfPlane)
    (hF_rhp : ∀ z ∈ rightHalfPlane, 0 < (F z).re)
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    ‖(F z - F w) / (F z + star (F w))‖ ≤ ‖(z - w) / (z + star w)‖ := by
  let ψ : ℂ → ℂ := fun ζ => (w + star w * ζ) / (1 - ζ)
  have hψ_rhp : ∀ ζ ∈ ball 0 1, 0 < (ψ ζ).re := by
    intro ζ hζ
    have h1ζ : 1 - ζ ≠ 0 := by
      intro h0; have : ζ = 1 := (sub_eq_zero.mp h0).symm
      rw [this, mem_ball_zero_iff, norm_one] at hζ; linarith
    have hre_num : ((w + star w * ζ) * star (1 - ζ)).re = w.re * (1 - ‖ζ‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
      ring
    have hdiv_re : (ψ ζ).re = ((w + star w * ζ) * star (1 - ζ)).re / ‖1 - ζ‖ ^ 2 := by
      rw [show ψ ζ = (w + star w * ζ) / (1 - ζ) from rfl, Complex.div_re,
        ← Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hdiv_re, hre_num]
    have hζ1 : 0 < 1 - ‖ζ‖ ^ 2 := by
      have : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      nlinarith [norm_nonneg ζ]
    exact div_pos (mul_pos hw hζ1) (sq_pos_of_pos (norm_pos_iff.mpr h1ζ))
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := fun ζ hζ => by
    have h1ζ : 1 - ζ ≠ 0 := by
      intro h0; have : ζ = 1 := (sub_eq_zero.mp h0).symm
      rw [this, mem_ball_zero_iff, norm_one] at hζ; linarith
    exact ((differentiableWithinAt_const _).add
      ((differentiableWithinAt_const _).mul differentiableWithinAt_id)).div
      ((differentiableWithinAt_const _).sub differentiableWithinAt_id) h1ζ
  have hψ0 : ψ 0 = w := by simp [ψ]
  let ζ₀ : ℂ := (z - w) / (z + star w)
  have hζ₀_ball : ζ₀ ∈ ball 0 1 := mem_ball_zero_iff.mpr (rhp_cayley_norm_lt_one hz hw).2
  have hψζ₀ : ψ ζ₀ = z := by
    have hd : z + star w ≠ 0 := (rhp_cayley_norm_lt_one hz hw).1
    have h1ζ : 1 - ζ₀ ≠ 0 := by
      intro h0; have : ζ₀ = 1 := (sub_eq_zero.mp h0).symm
      rw [this, mem_ball_zero_iff, norm_one] at hζ₀_ball; linarith
    have hw_sum : w + star w ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre; linarith
    have hnum : w + star w * ζ₀ = z * (w + star w) / (z + star w) := by
      have h1 : w + star w * ((z - w) / (z + star w)) =
          (w * (z + star w) + star w * (z - w)) / (z + star w) := by
        rw [mul_div_assoc', add_div' _ _ _ hd]
      change w + star w * ((z - w) / (z + star w)) = _
      rw [h1]; congr 1; ring
    have hden : 1 - ζ₀ = (w + star w) / (z + star w) := by
      have h1 : 1 - (z - w) / (z + star w) = ((z + star w) - (z - w)) / (z + star w) :=
        one_sub_div hd
      change 1 - (z - w) / (z + star w) = _
      rw [h1]; congr 1; ring
    change (w + star w * ζ₀) / (1 - ζ₀) = z
    rw [hnum, hden, div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ z hw_sum]
  let g : ℂ → ℂ := fun ζ => (F (ψ ζ) - F w) / (F (ψ ζ) + star (F w))
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun ζ hζ => by
    have hFψ : DifferentiableWithinAt ℂ (F ∘ ψ) (ball 0 1) ζ :=
      (hF_diff (ψ ζ) (hψ_rhp ζ hζ)).comp ζ (hψ_diff ζ hζ) (fun u hu => hψ_rhp u hu)
    exact (hFψ.sub (differentiableWithinAt_const _)).div
      (hFψ.add (differentiableWithinAt_const _))
      (rhp_cayley_norm_lt_one (hF_rhp (ψ ζ) (hψ_rhp ζ hζ)) (hF_rhp w hw)).1
  have hg_maps : MapsTo g (ball 0 1) (closedBall 0 1) := fun ζ hζ =>
    mem_closedBall_zero_iff.mpr (rhp_cayley_norm_lt_one (hF_rhp (ψ ζ) (hψ_rhp ζ hζ)) (hF_rhp w hw)).2.le
  have hg0 : g 0 = 0 := by simp [g, hψ0]
  have hle : ‖g ζ₀‖ ≤ ‖ζ₀‖ :=
    Complex.norm_le_norm_of_mapsTo_ball hg_diff hg_maps hg0 (mem_ball_zero_iff.mp hζ₀_ball)
  change ‖(F (ψ ζ₀) - F w) / (F (ψ ζ₀) + star (F w))‖ ≤ ‖ζ₀‖ at hle
  rwa [hψζ₀] at hle

private lemma tendsto_const_div_ofReal_atTop (c : ℂ) :
    Tendsto (fun M : ℝ => c / (M : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun M : ℝ => ‖c‖ / M) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- **Julia's Lemma on `ℍ`:** If `F : ℍ → ℍ` is holomorphic and `F(M) = M + O(1)` as `M → +∞`
    along the positive real axis, then `z.re ≤ (F z).re` for all `z ∈ ℍ`. -/
theorem julia_lemma_rhp {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F rightHalfPlane)
    (hF_rhp : ∀ z ∈ rightHalfPlane, 0 < (F z).re)
    (hF_asymp : ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ‖F (M : ℂ) - (M : ℂ)‖ ≤ C)
    {z : ℂ} (hz : 0 < z.re) :
    z.re ≤ (F z).re := by
  rcases hF_asymp with ⟨C, hC⟩
  have hstep : ∀ M : ℝ, 1 ≤ M →
      (4 * z.re * M) / ‖z + (M : ℂ)‖ ^ 2 ≤
        (4 * (F z).re * (F (M : ℂ)).re) / ‖F z + star (F (M : ℂ))‖ ^ 2 := by
    intro M hM
    have hM_pos : 0 < ((M : ℂ)).re := by simpa using lt_of_lt_of_le one_pos hM
    have hsp := schwarz_pick_rhp hF_diff hF_rhp hz hM_pos
    have hne1 : F z + star (F (M : ℂ)) ≠ 0 :=
      (rhp_cayley_norm_lt_one (hF_rhp z hz) (hF_rhp (M : ℂ) hM_pos)).1
    have hne2 : z + star (M : ℂ) ≠ 0 := (rhp_cayley_norm_lt_one hz hM_pos).1
    have hsq : ‖F z - F (M : ℂ)‖ ^ 2 / ‖F z + star (F (M : ℂ))‖ ^ 2 ≤
        ‖z - (M : ℂ)‖ ^ 2 / ‖z + star (M : ℂ)‖ ^ 2 := by
      rw [norm_div, norm_div] at hsp
      have h1 : (‖F z - F (M : ℂ)‖ / ‖F z + star (F (M : ℂ))‖) ^ 2 ≤
          (‖z - (M : ℂ)‖ / ‖z + star (M : ℂ)‖) ^ 2 := by
        nlinarith [div_nonneg (norm_nonneg (F z - F (M : ℂ))) (norm_nonneg (F z + star (F (M : ℂ)))),
          div_nonneg (norm_nonneg (z - (M : ℂ))) (norm_nonneg (z + star (M : ℂ)))]
      simpa [div_pow] using h1
    have hid1 : 1 - ‖F z - F (M : ℂ)‖ ^ 2 / ‖F z + star (F (M : ℂ))‖ ^ 2 =
        4 * (F z).re * (F (M : ℂ)).re / ‖F z + star (F (M : ℂ))‖ ^ 2 := by
      have hd : ‖F z + star (F (M : ℂ))‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hne1)).ne'
      rw [one_sub_div hd, norm_add_star_sq_sub_norm_sub_sq]
    have hid2 : 1 - ‖z - (M : ℂ)‖ ^ 2 / ‖z + star (M : ℂ)‖ ^ 2 =
        4 * z.re * M / ‖z + (M : ℂ)‖ ^ 2 := by
      have hd : ‖z + star (M : ℂ)‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hne2)).ne'
      rw [one_sub_div hd, norm_add_star_sq_sub_norm_sub_sq]
      simp [Complex.star_def]
    linarith
  have hlimL : Tendsto (fun M : ℝ => M * ((4 * z.re * M) / ‖z + (M : ℂ)‖ ^ 2)) atTop (𝓝 (4 * z.re)) := by
    have hnorm : Tendsto (fun M : ℝ => ‖z / (M : ℂ) + 1‖ ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun M : ℝ => z / (M : ℂ)) atTop (𝓝 0) := tendsto_const_div_ofReal_atTop z
      have h1 : Tendsto (fun M : ℝ => z / (M : ℂ) + 1) atTop (𝓝 1) := by
        simpa using h0.add tendsto_const_nhds
      simpa using ((continuous_norm.tendsto _).comp h1).pow 2
    have hdiv : Tendsto (fun M : ℝ => (4 * z.re) / ‖z / (M : ℂ) + 1‖ ^ 2) atTop (𝓝 (4 * z.re)) := by
      have h1 := (tendsto_const_nhds (x := 4 * z.re)).div hnorm (by norm_num : (1 : ℝ) ≠ 0)
      rwa [div_one] at h1
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
    have hM0 : M ≠ 0 := by linarith
    have hMc0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0
    have hfac : ‖z + (M : ℂ)‖ = M * ‖z / (M : ℂ) + 1‖ := by
      have : z + (M : ℂ) = (M : ℂ) * (z / (M : ℂ) + 1) := by field_simp [hMc0]
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hfac, mul_pow]
    field_simp [hM0]
  have hlimR : Tendsto (fun M : ℝ => M * ((4 * (F z).re * (F (M : ℂ)).re) / ‖F z + star (F (M : ℂ))‖ ^ 2))
      atTop (𝓝 (4 * (F z).re)) := by
    have herr : Tendsto (fun M : ℝ => (F (M : ℂ) - (M : ℂ)) / (M : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hC0 : Tendsto (fun M : ℝ => max C 0 / M) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hC0
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact div_le_div_of_nonneg_right ((hC M hM).trans (le_max_left C 0)) (by linarith)
    have hFM_div : Tendsto (fun M : ℝ => F (M : ℂ) / (M : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun M : ℝ => (F (M : ℂ) - (M : ℂ)) / (M : ℂ) + 1) atTop (𝓝 1) := by
        simpa using herr.add tendsto_const_nhds
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
      have hMc0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      field_simp [hMc0]; ring
    have hre_div : Tendsto (fun M : ℝ => (F (M : ℂ)).re / M) atTop (𝓝 1) := by
      have h1 := (Complex.continuous_re.tendsto _).comp hFM_div
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M _
      simp [Complex.div_ofReal_re]
    have hden_div : Tendsto (fun M : ℝ => ‖F z / (M : ℂ) + star (F (M : ℂ) / (M : ℂ))‖ ^ 2) atTop (𝓝 1) := by
      have hFz0 : Tendsto (fun M : ℝ => F z / (M : ℂ)) atTop (𝓝 0) := tendsto_const_div_ofReal_atTop (F z)
      have hstar : Tendsto (fun M : ℝ => star (F (M : ℂ) / (M : ℂ))) atTop (𝓝 (1 : ℂ)) := by
        have h1 := (continuous_star.tendsto (1 : ℂ)).comp hFM_div
        simpa [Function.comp_def] using h1
      have hsum : Tendsto (fun M : ℝ => F z / (M : ℂ) + star (F (M : ℂ) / (M : ℂ))) atTop (𝓝 (1 : ℂ)) := by
        simpa using hFz0.add hstar
      simpa using ((continuous_norm.tendsto (1 : ℂ)).comp hsum).pow 2
    have hquot : Tendsto (fun M : ℝ => (4 * (F z).re * ((F (M : ℂ)).re / M)) /
        ‖F z / (M : ℂ) + star (F (M : ℂ) / (M : ℂ))‖ ^ 2) atTop (𝓝 (4 * (F z).re)) := by
      have hnum : Tendsto (fun M : ℝ => 4 * (F z).re * ((F (M : ℂ)).re / M)) atTop (𝓝 (4 * (F z).re)) := by
        simpa using (tendsto_const_nhds (x := 4 * (F z).re)).mul hre_div
      have hdiv := hnum.div hden_div (by norm_num : (1 : ℝ) ≠ 0)
      rwa [div_one] at hdiv
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with M hM
    have hM0 : M ≠ 0 := by linarith
    have hMc0 : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM0
    have hfac : ‖F z + star (F (M : ℂ))‖ = M * ‖F z / (M : ℂ) + star (F (M : ℂ) / (M : ℂ))‖ := by
      have hstar_div : star (F (M : ℂ) / (M : ℂ)) = star (F (M : ℂ)) / (M : ℂ) := by
        simp [Complex.star_def]
      have : F z + star (F (M : ℂ)) = (M : ℂ) * (F z / (M : ℂ) + star (F (M : ℂ) / (M : ℂ))) := by
        rw [hstar_div]; field_simp [hMc0]
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [hfac, mul_pow]
    field_simp [hM0]
  have hle : 4 * z.re ≤ 4 * (F z).re :=
    le_of_tendsto_of_tendsto hlimL hlimR
      (Filter.eventually_ge_atTop (1 : ℝ) |>.mono fun M hM =>
        mul_le_mul_of_nonneg_left (hstep M hM) (by linarith))
  linarith

/-- Shifted Julia's lemma: if `F` maps `{z | t < z.re}` into `ℍ` with `F(M) = M + O(1)` as `M → +∞`,
    then `z.re - t ≤ (F z).re` for all `z` with `t < z.re`. -/
theorem julia_lemma_shifted_rhp {t : ℝ} {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F {z : ℂ | t < z.re})
    (hF_rhp : ∀ z : ℂ, t < z.re → 0 < (F z).re)
    (hF_asymp : ∃ C : ℝ, ∀ M : ℝ, max t 0 + 1 ≤ M → ‖F (M : ℂ) - (M : ℂ)‖ ≤ C)
    {z : ℂ} (hz : t < z.re) :
    z.re - t ≤ (F z).re := by
  let G : ℂ → ℂ := fun w => F (w + (t : ℂ))
  have hG_diff : DifferentiableOn ℂ G rightHalfPlane := fun w hw => by
    have h1 : t < (w + (t : ℂ)).re := by simp; exact hw
    exact (hF_diff (w + (t : ℂ)) h1).comp w (differentiableWithinAt_id.add (differentiableWithinAt_const _))
      (fun u hu => by simp; exact hu)
  have hG_rhp : ∀ w ∈ rightHalfPlane, 0 < (G w).re := fun w hw =>
    hF_rhp (w + (t : ℂ)) (by simp; exact hw)
  have hG_asymp : ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ‖G (M : ℂ) - (M : ℂ)‖ ≤ C := by
    rcases hF_asymp with ⟨C, hC⟩
    let B : ℝ := max (max t 0 - t + 1) 1
    have hcont : ContinuousOn (fun M : ℝ => ‖G (M : ℂ) - (M : ℂ)‖) (Icc 1 B) := by
      refine continuous_norm.comp_continuousOn ?_
      have hG_cont : ContinuousOn G rightHalfPlane := hG_diff.continuousOn
      exact (hG_cont.comp Complex.continuous_ofReal.continuousOn (fun M hM => by
        simp [rightHalfPlane]; linarith [hM.1])).sub Complex.continuous_ofReal.continuousOn
    obtain ⟨M₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨1, left_mem_Icc.mpr (le_max_right _ _)⟩ hcont
    refine ⟨max (C + |t|) ‖G (M₀ : ℂ) - (M₀ : ℂ)‖, fun M hM => ?_⟩
    by_cases hMB : M ≤ B
    · exact (hmax ⟨hM, hMB⟩).trans (le_max_right _ _)
    · push_neg at hMB
      have hMt : max t 0 + 1 ≤ M + t := by linarith [le_max_left (max t 0 - t + 1) 1]
      have h1 := hC (M + t) hMt
      have htri : ‖G (M : ℂ) - (M : ℂ)‖ ≤ ‖F ((M + t : ℝ) : ℂ) - ((M + t : ℝ) : ℂ)‖ + |t| := by
        have heq : G (M : ℂ) - (M : ℂ) = (F ((M + t : ℝ) : ℂ) - ((M + t : ℝ) : ℂ)) + (t : ℂ) := by
          simp [G]; ring
        rw [heq]
        calc ‖(F ((M + t : ℝ) : ℂ) - ((M + t : ℝ) : ℂ)) + (t : ℂ)‖
            ≤ ‖F ((M + t : ℝ) : ℂ) - ((M + t : ℝ) : ℂ)‖ + ‖(t : ℂ)‖ := norm_add_le _ _
          _ = ‖F ((M + t : ℝ) : ℂ) - ((M + t : ℝ) : ℂ)‖ + |t| := by simp
      exact (by linarith : ‖G (M : ℂ) - (M : ℂ)‖ ≤ C + |t|).trans (le_max_left _ _)
  have hsub : 0 < (z - (t : ℂ)).re := by simp; linarith
  have hres := julia_lemma_rhp hG_diff hG_rhp hG_asymp hsub
  simpa [G] using hres

/-! ### Part 2: Explicit Holomorphic Comparison Inverse `G : ℍ → Ω_s` -/

/-- Helper: if `z.re > 0` and `c > 0`, then `z² + c ∈ Complex.slitPlane`. -/
lemma sq_add_pos_mem_slitPlane {z : ℂ} {c : ℝ} (hz : 0 < z.re) (hc : 0 < c) :
    z ^ 2 + (c : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : z.im = 0
  · left
    simp only [Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, him, mul_zero, sub_zero]
    positivity
  · right
    simp only [Complex.add_im, sq, Complex.mul_im, Complex.ofReal_im, add_zero]
    have h2 : z.re * z.im + z.im * z.re = 2 * z.re * z.im := by ring
    rw [h2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hz.ne') him

/-- Explicit holomorphic inverse `G` of `J(z) = z - t (t + 1/3) / (z + 1/3)` on `ℍ`. -/
def comparisonG (t : ℝ) (u : ℂ) : ℂ :=
  ((u - (1 / 3 : ℂ)) +
    Complex.exp (Complex.log ((u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2)) / 2

/-- Properties of `comparisonG t`: holomorphic on `ℍ`, right inverse of `comparisonJ t`,
    `comparisonG t (M) = M + O(1)` at `+∞`, `comparisonG t (comparisonJReal t w) = w`, and
    maps `ℍ` into `Ω_s = {z | 0 < z.re ∧ s < ‖z + 1/2‖}`! -/
theorem comparisonG_properties {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    let s := ratPosS x
    let t := ratPosLowerT x
    let w := ratPosW x
    DifferentiableOn ℂ (comparisonG t) rightHalfPlane ∧
    (∀ u ∈ rightHalfPlane, comparisonJ t (comparisonG t u) = u) ∧
    (∀ u ∈ rightHalfPlane, 0 < (comparisonG t u).re ∧ s < ‖comparisonG t u + (1 / 2 : ℂ)‖) ∧
    (∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ‖comparisonG t (M : ℂ) - (M : ℂ)‖ ≤ C) ∧
    comparisonG t (comparisonJReal t w : ℂ) = (w : ℂ) := by
  intro s t w
  have ht_pos : 0 < t := by
    dsimp [t, ratPosLowerT, ratPosS, ratPosA]; nlinarith
  have hc_pos : 0 < 4 * t * (t + 1 / 3) := by positivity
  have hone3_re : ((1 / 3 : ℂ)).re = 1 / 3 := by norm_num
  have hone2_re : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  have hadd13_re : ∀ u : ℂ, (u + (1 / 3 : ℂ)).re = u.re + 1 / 3 := fun u => by
    rw [Complex.add_re, hone3_re]
  have hadd12_re : ∀ u : ℂ, (u + (1 / 2 : ℂ)).re = u.re + 1 / 2 := fun u => by
    rw [Complex.add_re, hone2_re]
  have hslit : ∀ u ∈ rightHalfPlane,
      (u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) ∈ Complex.slitPlane := fun u hu =>
    sq_add_pos_mem_slitPlane (by rw [hadd13_re]; linarith [show 0 < u.re from hu]) hc_pos
  have hsq_root : ∀ u ∈ rightHalfPlane,
      Complex.exp (Complex.log ((u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2) ^ 2 =
        (u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) := by
    intro u hu
    rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log (Complex.slitPlane_ne_zero (hslit u hu))]
  have hroot_gt_a : ∀ u ∈ rightHalfPlane,
      let r := Complex.exp (Complex.log ((u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2)
      0 < r.re ∧ (u + (1 / 3 : ℂ)).re < r.re := by
    intro u hu r
    set D : ℂ := (u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)
    have hD_slit : D ∈ Complex.slitPlane := hslit u hu
    have hr_re : 0 < r.re := by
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
    set a : ℂ := u + (1 / 3 : ℂ)
    have hr_sq : r ^ 2 = a ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) := hsq_root u hu
    have ha : 0 < a.re := by rw [show a.re = u.re + 1 / 3 from hadd13_re u]; linarith [show 0 < u.re from hu]
    have hre_eq : r.re ^ 2 - r.im ^ 2 = a.re ^ 2 - a.im ^ 2 + 4 * t * (t + 1 / 3) := by
      have h := congrArg Complex.re hr_sq
      simp only [sq, Complex.mul_re, Complex.add_re, Complex.ofReal_re] at h
      linarith
    have him_eq : r.re * r.im = a.re * a.im := by
      have h := congrArg Complex.im hr_sq
      simp only [sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, add_zero] at h
      linarith
    have hfact : (r.re ^ 2 - a.re ^ 2) * (r.re ^ 2 + a.im ^ 2) =
        4 * t * (t + 1 / 3) * r.re ^ 2 := by
      linear_combination r.re ^ 2 * hre_eq + (r.re * r.im + a.re * a.im) * him_eq
    have hpos_lhs : 0 < r.re ^ 2 - a.re ^ 2 := by
      have hden_pos : 0 < r.re ^ 2 + a.im ^ 2 := by positivity
      have hrhs_pos : 0 < 4 * t * (t + 1 / 3) * r.re ^ 2 := by positivity
      by_contra hle; push Not at hle
      have : (r.re ^ 2 - a.re ^ 2) * (r.re ^ 2 + a.im ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hle hden_pos.le
      linarith
    exact ⟨hr_re, by nlinarith⟩
  have hG_re_gt : ∀ u ∈ rightHalfPlane, u.re < (comparisonG t u).re := by
    intro u hu
    have hr := (hroot_gt_a u hu).2
    have hG_re : (comparisonG t u).re =
        (u.re - 1 / 3 + (Complex.exp (Complex.log ((u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2)).re) / 2 := by
      dsimp [comparisonG]
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re, Complex.add_re, Complex.sub_re, hone3_re]
    rw [hG_re]
    rw [hadd13_re] at hr
    linarith
  have hG_re_pos : ∀ u ∈ rightHalfPlane, 0 < (comparisonG t u).re := fun u hu =>
    lt_trans hu (hG_re_gt u hu)
  have hG_inv : ∀ u ∈ rightHalfPlane, comparisonJ t (comparisonG t u) = u := by
    intro u hu
    set r : ℂ := Complex.exp (Complex.log ((u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2)
    have hG13_ne : comparisonG t u + (1 / 3 : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [hadd13_re, Complex.zero_re] at hre
      linarith [hG_re_pos u hu]
    have hr_sq : r ^ 2 = (u + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) := hsq_root u hu
    have hG13 : comparisonG t u + (1 / 3 : ℂ) = (u + (1 / 3 : ℂ) + r) / 2 := by
      simp [comparisonG, r]; ring
    have hsub : comparisonG t u - u = (r - (u + (1 / 3 : ℂ))) / 2 := by
      simp [comparisonG, r]; ring
    have hden_ne : u + (1 / 3 : ℂ) + r ≠ 0 := by
      intro h0; apply hG13_ne; rw [hG13, h0, zero_div]
    dsimp [comparisonJ]
    rw [hG13]
    change (u - 1 / 3 + r) / 2 - ((t * (t + 1 / 3) : ℝ) : ℂ) / ((u + 1 / 3 + r) / 2) = u
    have h4t : ((4 * t * (t + 1 / 3) : ℝ) : ℂ) = 4 * ((t * (t + 1 / 3) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h4t] at hr_sq
    apply mul_right_cancel₀ hden_ne
    rw [sub_mul, div_div_eq_mul_div, div_mul_cancel₀ _ hden_ne]
    linear_combination (1 / 2 : ℂ) * hr_sq
  have hG_diff : DifferentiableOn ℂ (comparisonG t) rightHalfPlane := by
    intro u hu
    have hD_diff : DifferentiableAt ℂ
        (fun v => (v + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) u := by fun_prop
    have hlog_diff : DifferentiableAt ℂ
        (fun v => Complex.log ((v + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ))) u := by
      have h1 := ((Complex.hasDerivAt_log (hslit u hu)).comp u hD_diff.hasDerivAt).differentiableAt
      exact h1
    have hexp_diff : DifferentiableAt ℂ
        (fun v => Complex.exp (Complex.log ((v + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2)) u :=
      (hlog_diff.div_const 2).cexp
    exact ((((differentiableAt_id.sub (differentiableAt_const _)).add hexp_diff).div_const 2)).differentiableWithinAt
  have hG_norm_gt : ∀ u ∈ rightHalfPlane, s < ‖comparisonG t u + (1 / 2 : ℂ)‖ := by
    intro u hu
    have hs_eq : s = t + 1 / 2 := by dsimp [s, t, ratPosLowerT]; ring
    have hne_s : ∀ v ∈ rightHalfPlane, ‖comparisonG t v + (1 / 2 : ℂ)‖ ≠ s := by
      intro v hv heq
      set z := comparisonG t v
      have hz_re : 0 < z.re := hG_re_pos v hv
      have hz_le_t : z.re ≤ t := by
        have h1 : z.re + 1 / 2 ≤ ‖z + (1 / 2 : ℂ)‖ := by
          rw [← hadd12_re]; exact Complex.re_le_norm (z + (1 / 2 : ℂ))
        linarith
      have hJ_le := ((thm_1_3_comparisonJ_identities x hx0 hx1).2.1 z heq hz_re.le hz_le_t).2
      rw [hG_inv v hv] at hJ_le
      linarith [show 0 < v.re from hv]
    by_contra hle
    push_neg at hle
    have hlt : ‖comparisonG t u + (1 / 2 : ℂ)‖ < s := lt_of_le_of_ne hle (hne_s u hu)
    let τ : ℝ := 2 * t + 2
    have hτ_pos : 0 < τ := by positivity
    have huτ : u + (τ : ℂ) ∈ rightHalfPlane := by
      change 0 < (u + (τ : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [show 0 < u.re from hu]
    have hgt : s < ‖comparisonG t (u + (τ : ℂ)) + (1 / 2 : ℂ)‖ := by
      have hG_re : (u + (τ : ℂ)).re < (comparisonG t (u + (τ : ℂ))).re := hG_re_gt _ huτ
      have hre_le : (comparisonG t (u + (τ : ℂ))).re + 1 / 2 ≤ ‖comparisonG t (u + (τ : ℂ)) + (1 / 2 : ℂ)‖ := by
        rw [← hadd12_re]; exact Complex.re_le_norm _
      have huτ_re : (u + (τ : ℂ)).re = u.re + τ := by rw [Complex.add_re, Complex.ofReal_re]
      linarith [show 0 < u.re from hu]
    have hcont_ray : ContinuousOn (fun a : ℝ => ‖comparisonG t (u + (a : ℂ)) + (1 / 2 : ℂ)‖) (Icc 0 τ) := by
      refine continuous_norm.comp_continuousOn ?_
      refine (hG_diff.continuousOn.comp (continuous_const.add Complex.continuous_ofReal).continuousOn ?_).add continuousOn_const
      intro a ha
      change 0 < (u + (a : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [show 0 < u.re from hu, ha.1]
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc hτ_pos.le hcont_ray
      ⟨by simpa using hlt.le, hgt.le⟩
    have hua : u + (a : ℂ) ∈ rightHalfPlane := by
      change 0 < (u + (a : ℂ)).re
      rw [Complex.add_re, Complex.ofReal_re]
      linarith [show 0 < u.re from hu, ha_mem.1]
    exact hne_s (u + (a : ℂ)) hua ha_eq
  have hG_asymp : ∃ C : ℝ, ∀ M : ℝ, 1 ≤ M → ‖comparisonG t (M : ℂ) - (M : ℂ)‖ ≤ C := by
    refine ⟨4 * t * (t + 1 / 3), fun M hM => ?_⟩
    have hD_pos : 0 < (M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3) := by positivity
    have h13c : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
    have hroot_real :
        Complex.exp (Complex.log (((M : ℂ) + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2) =
          (Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) : ℂ) := by
      have h1 : ((M : ℂ) + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) =
          (((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3) : ℝ) : ℂ) := by rw [h13c]; push_cast; ring
      rw [h1, ← Complex.ofReal_log hD_pos.le]
      have h2 : ((Real.log ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) : ℂ) / 2) =
          ((Real.log ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h2, ← Complex.ofReal_exp]
      congr 1
      rw [show Real.log ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) / 2 =
          Real.log ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) * (1 / 2) by ring,
        ← Real.rpow_def_of_pos hD_pos, ← Real.sqrt_eq_rpow]
    have hdiff_real : comparisonG t (M : ℂ) - (M : ℂ) =
        (((Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) - (M + 1 / 3)) / 2 : ℝ) : ℂ) := by
      dsimp [comparisonG]; rw [hroot_real, h13c]; push_cast; ring
    rw [hdiff_real, Complex.norm_real, Real.norm_eq_abs]
    have hge : M + 1 / 3 ≤ Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) := by
      calc M + 1 / 3 = Real.sqrt ((M + 1 / 3) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) := Real.sqrt_le_sqrt (by linarith)
    have hrat : Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) - (M + 1 / 3) =
        4 * t * (t + 1 / 3) / (Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) + (M + 1 / 3)) := by
      have hden : 0 < Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) + (M + 1 / 3) := by positivity
      rw [eq_div_iff hden.ne']
      have hsq := Real.sq_sqrt hD_pos.le
      nlinarith
    rw [abs_of_nonneg (by linarith), hrat]
    have hden_ge : 1 ≤ Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) + (M + 1 / 3) := by
      have hsq_nn : 0 ≤ Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) := Real.sqrt_nonneg _
      linarith
    have hdiv_le : 4 * t * (t + 1 / 3) / (Real.sqrt ((M + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) + (M + 1 / 3)) ≤
        4 * t * (t + 1 / 3) := div_le_self hc_pos.le hden_ge
    linarith
  have hG_w : comparisonG t (comparisonJReal t w : ℂ) = (w : ℂ) := by
    have hw_gt_t : t < w := by
      dsimp [t, w, ratPosLowerT, ratPosW, ratPosS, ratPosA]
      have hs_pos : 0 < (8 - 3 * x ^ 2) / 8 := by nlinarith
      have : (8 - 3 * x ^ 2) / 8 < ((8 - 3 * x ^ 2) / 8) / x := by
        rw [lt_div_iff₀ hx0]; nlinarith
      linarith
    have hw13_pos : 0 < w + 1 / 3 := by linarith
    have hD_eq : (comparisonJReal t w + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3) =
        (w + 1 / 3 + t * (t + 1 / 3) / (w + 1 / 3)) ^ 2 := by
      have halg : ∀ b c : ℝ, b ≠ 0 → (b - c / b) ^ 2 + 4 * c = (b + c / b) ^ 2 := by
        intro b c hb; field_simp [hb]; ring
      have h1 := halg (w + 1 / 3) (t * (t + 1 / 3)) hw13_pos.ne'
      have hL : comparisonJReal t w + 1 / 3 = (w + 1 / 3) - t * (t + 1 / 3) / (w + 1 / 3) := by
        dsimp [comparisonJReal]; ring
      rw [hL]
      linarith
    have hpos_sum : 0 < w + 1 / 3 + t * (t + 1 / 3) / (w + 1 / 3) := by positivity
    have hD_pos : 0 < (comparisonJReal t w + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3) := by
      rw [hD_eq]; positivity
    have h13c : (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) := by norm_num
    have hroot_real :
        Complex.exp (Complex.log (((comparisonJReal t w : ℂ) + (1 / 3 : ℂ)) ^ 2 +
            ((4 * t * (t + 1 / 3) : ℝ) : ℂ)) / 2) =
          ((w + 1 / 3 + t * (t + 1 / 3) / (w + 1 / 3) : ℝ) : ℂ) := by
      have h1 : ((comparisonJReal t w : ℂ) + (1 / 3 : ℂ)) ^ 2 + ((4 * t * (t + 1 / 3) : ℝ) : ℂ) =
          (((comparisonJReal t w + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3) : ℝ) : ℂ) := by
        rw [h13c]; push_cast; ring
      rw [h1, ← Complex.ofReal_log hD_pos.le]
      have h2 : ((Real.log ((comparisonJReal t w + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) : ℂ) / 2) =
          ((Real.log ((comparisonJReal t w + 1 / 3) ^ 2 + 4 * t * (t + 1 / 3)) / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [h2, ← Complex.ofReal_exp]
      congr 1
      rw [hD_eq, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        Real.exp_log hpos_sum]
    dsimp [comparisonG]
    rw [hroot_real]
    dsimp [comparisonJReal]
    rw [h13c]
    push_cast; ring
  exact ⟨hG_diff, hG_inv, fun u hu => ⟨hG_re_pos u hu, hG_norm_gt u hu⟩, hG_asymp, hG_w⟩

end DualSmale.Proofs
end
end
