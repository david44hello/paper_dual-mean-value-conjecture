/-
DualSmale — Gronwall's area theorem (`|b₁| ≤ 1`), Bieberbach's `|a₂| ≤ 2`, Koebe 1/4
theorem, Koebe distortion & growth theorems, compactness of the Schlicht class `𝒮`, and
Proposition 4.2 (`prop:escape`, nontangential escape at boundary singularities).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.FirstInverseBranch
public import DualSmale.Proofs.RiemannMappingFull
public import DualSmale.Proofs.HomologicalCauchy
public import DualSmale.Proofs.Section2Discharge
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Classical

/-! ### Part 1: Elementary Area, Cutoff & Power-Series Orthogonality Helpers -/

private lemma s6_det_complex_mul_eq_norm_sq (a : ℂ) :
    (a • (1 : ℂ →L[ℝ] ℂ)).det = ‖a‖ ^ 2 := by
  have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI (a • (1 : ℂ →L[ℝ] ℂ)).toLinearMap =
      !![a.re, -a.im; a.im, a.re] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.head_fin_const]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma s6_integral_image_holomorphic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (h : ℂ → ℝ) :
    ∫ w in f '' U, h w = ∫ z in U, ‖deriv f z‖ ^ 2 * h (f z) := by
  have hfd : ∀ z ∈ U, HasFDerivWithinAt f ((deriv f z) • (1 : ℂ →L[ℝ] ℂ)) U z := fun z hz =>
    (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet hfd hinj h]
  refine MeasureTheory.setIntegral_congr_fun hU.measurableSet (fun z _ => ?_)
  rw [s6_det_complex_mul_eq_norm_sq, abs_of_nonneg (sq_nonneg _), smul_eq_mul]

private lemma s6_integral_square_eq_iterated (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (h : ℂ → ℝ)
    (hint : IntegrableOn h (Set.Icc a b ×ℂ Set.Icc c d) volume) :
    ∫ z in Set.Icc a b ×ℂ Set.Icc c d, h z =
      ∫ x in a..b, ∫ y in c..d, h ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) =
      Set.Icc a b ×ℂ Set.Icc c d := rfl
  have h1 : ∫ z in Set.Icc a b ×ℂ Set.Icc c d, h z =
      ∫ p in Set.Icc a b ×ˢ Set.Icc c d, h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    rw [← hpre]
    have hcomp := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Icc a b ×ˢ Set.Icc c d)
    rw [← hcomp]
    refine MeasureTheory.setIntegral_congr_fun
      (by rw [hpre]; exact (isClosed_Icc.reProdIm isClosed_Icc).measurableSet) (fun z _ => ?_)
    simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [h1]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc a b ×ˢ Set.Icc c d) volume := by
    have hcomp := hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.measurableEmbedding
      (f := fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (s := Set.Icc a b ×ˢ Set.Icc c d)
    refine hcomp.mp ?_
    rw [hpre]
    refine hint.congr_fun (fun z _ => ?_) (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
    simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  simp only [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hcd]

private lemma s6_integral_square_swap (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (h : ℂ → ℝ)
    (hint : IntegrableOn h (Set.Icc a b ×ℂ Set.Icc c d) volume) :
    ∫ z in Set.Icc a b ×ℂ Set.Icc c d, h z =
      ∫ y in c..d, ∫ x in a..b, h ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Icc c d) =
      Set.Icc a b ×ℂ Set.Icc c d := rfl
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Icc a b ×ˢ Set.Icc c d) volume := by
    have hcomp := hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.measurableEmbedding
      (f := fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (s := Set.Icc a b ×ˢ Set.Icc c d)
    refine hcomp.mp ?_
    rw [hpre]
    refine hint.congr_fun (fun z _ => ?_) (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
    simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [s6_integral_square_eq_iterated a b c d hab hcd h hint]
  have hint_swap : Integrable (Function.uncurry fun (x y : ℝ) => h ((x : ℂ) + (y : ℂ) * Complex.I))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint_prod.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simpa only [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hcd] using
    MeasureTheory.integral_integral_swap hint_swap

private lemma s6_integral_annulus_polar {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (h : ℂ → ℝ) (hcont : ContinuousOn h {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}) :
    ∫ z in {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}, h z =
      ∫ ρ in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ρ * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let Φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  let S : Set (ℝ × ℝ) := Set.Ioo r₁ r₂ ×ˢ Set.Ioo 0 (2 * Real.pi)
  let A : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  let ray : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.im = 0}
  have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hΦ_inj : InjOn Φ S := by
    rintro ⟨ρ₁, θ₁⟩ h1 ⟨ρ₂, θ₂⟩ h2 heq
    have hρ₁ : 0 < ρ₁ := lt_trans hr₁ h1.1.1
    have hρ₂ : 0 < ρ₂ := lt_trans hr₁ h2.1.1
    have hnorm := congrArg norm heq
    simp only [Φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ₁),
      Real.norm_of_nonneg (le_of_lt hρ₂), Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    subst hnorm
    have hρ₁_ne : (ρ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ₁)
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
      mul_left_cancel₀ hρ₁_ne heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_real : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat,
        mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at him
      linarith
    have hk0 : k = 0 := by
      have h1' : θ₁ ∈ Ioo 0 (2 * Real.pi) := h1.2
      have h2' : θ₂ ∈ Ioo 0 (2 * Real.pi) := h2.2
      have hlt : -(2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [h1'.1, h1'.2, h2'.1, h2'.2]
      have hgt : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [h1'.1, h1'.2, h2'.1, h2'.2]
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hk1 : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have hk2 : (k : ℝ) < 1 := by nlinarith
      have hk1' : (-1 : ℤ) < k := by exact_mod_cast hk1
      have hk2' : k < (1 : ℤ) := by exact_mod_cast hk2
      omega
    subst hk0; simp at hk_real; exact Prod.ext rfl hk_real
  have hΦ_img : Φ '' S = A \ ray := by
    ext z; constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, hθ⟩, rfl⟩
      have hρ_pos : 0 < ρ := lt_trans hr₁ hρ.1
      refine ⟨?_, ?_⟩
      · simp only [A, Φ, mem_setOf_eq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ_pos), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨hρ.1, hρ.2⟩
      · rintro ⟨hre, him⟩
        simp only [Φ, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero] at hre him
        have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp him).resolve_left (ne_of_gt hρ_pos)
        have hcos_nn : 0 ≤ Real.cos θ := nonneg_of_mul_nonneg_right hre hρ_pos
        have hθ_eq : θ = Real.pi := by
          obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
          have hk1 : (0 : ℝ) < (k : ℝ) := by nlinarith [hθ.1, Real.pi_pos]
          have hk2 : (k : ℝ) < 2 := by nlinarith [hθ.2, Real.pi_pos]
          have hk1' : (0 : ℤ) < k := by exact_mod_cast hk1
          have hk2' : k < (2 : ℤ) := by exact_mod_cast hk2
          have : k = 1 := by omega
          subst this; simpa using hk.symm
        rw [hθ_eq, Real.cos_pi] at hcos_nn; linarith
    · rintro ⟨⟨hz1, hz2⟩, hnotray⟩
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_trans hr₁ hz1)
      let θ : ℝ := if 0 < Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi
      have harg_ne0 : Complex.arg z ≠ 0 := fun h0 => by
        apply hnotray
        have h1 := (Complex.arg_eq_zero_iff (z := z)).mp h0
        exact ⟨h1.1, h1.2⟩
      have hθ_mem : θ ∈ Ioo 0 (2 * Real.pi) := by
        dsimp [θ]
        split_ifs with hp
        · exact ⟨hp, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
        · have hneg : Complex.arg z < 0 := lt_of_le_of_ne (not_lt.mp hp) harg_ne0
          exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
      refine ⟨(‖z‖, θ), ⟨⟨hz1, hz2⟩, hθ_mem⟩, ?_⟩
      dsimp [Φ, θ]
      split_ifs
      · exact Complex.norm_mul_exp_arg_mul_I z
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one]
        exact Complex.norm_mul_exp_arg_mul_I z
  have hray_zero : volume ray = 0 := by
    have hsub : ray ⊆ Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {(0 : ℝ)}) := fun z hz => by
      simp [Complex.measurableEquivRealProd_apply, hz.2]
    refine measure_mono_null hsub ?_
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod (MeasurableSet.singleton 0)).nullMeasurableSet]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hA_eq : ∫ z in A, h z = ∫ z in A \ ray, h z := by
    refine (MeasureTheory.setIntegral_congr_set ?_).symm
    rw [MeasureTheory.ae_eq_set]
    refine ⟨measure_mono_null (fun z hz => by simp at hz) measure_empty,
      measure_mono_null (fun z hz => by
        simp only [mem_diff] at hz
        by_contra hnr; exact hz.2 ⟨hz.1, hnr⟩) hray_zero⟩
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  have hΦ_fderiv : ∀ p ∈ S,
      HasFDerivWithinAt Φ
        (((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp
          (e.toContinuousLinearMap.comp
            (ContinuousLinearMap.prod
              (ContinuousLinearMap.fst ℝ ℝ ℝ)
              ((p.1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)))) S p := by
    intro p _
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => Complex.exp ((q.2 : ℂ) * Complex.I))
        ((Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I) •
          (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
          (Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I) p.2 := by
        simpa [Function.comp_def] using
          ((Complex.hasDerivAt_exp _).comp (p.2 : ℂ) ((hasDerivAt_id' (p.2 : ℂ)).mul_const Complex.I)).comp_ofReal
      have hfd := hexp.hasFDerivAt.comp p hasFDerivAt_snd
      refine hfd.congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
      simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.real_smul]; ring
    have hprod := h1.mul h2
    refine hprod.hasFDerivWithinAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    have he_val : e (a, p.1 * b) = (a : ℂ) + ((p.1 * b : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · change a = ((a : ℂ) + ((p.1 * b : ℝ) : ℂ) * Complex.I).re; simp
      · change p.1 * b = ((a : ℂ) + ((p.1 * b : ℝ) : ℂ) * Complex.I).im; simp
    change (p.1 : ℂ) * ((Complex.exp ((p.2 : ℂ) * Complex.I) * Complex.I) * (b : ℂ)) +
        Complex.exp ((p.2 : ℂ) * Complex.I) * (a : ℂ) =
      Complex.exp ((p.2 : ℂ) * Complex.I) * e (a, p.1 * b)
    rw [he_val]; push_cast; ring
  have hdet : ∀ p ∈ S,
      |((((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp
        (e.toContinuousLinearMap.comp
          (ContinuousLinearMap.prod
            (ContinuousLinearMap.fst ℝ ℝ ℝ)
            ((p.1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)))).comp e.symm.toContinuousLinearMap).det| = p.1 := by
    intro p hp
    have hρ_pos : 0 < p.1 := lt_trans hr₁ hp.1.1
    set D : ℂ →L[ℝ] ℂ := e.toContinuousLinearMap.comp
      ((ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((p.1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).comp e.symm.toContinuousLinearMap)
    have hD_det : D.det = p.1 := by
      have hmat : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI D.toLinearMap =
          !![1, 0; 0, p.1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [D, e, LinearMap.toMatrix_apply, Complex.basisOneI]
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, hmat, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.head_fin_const]
      ring
    have hcomp_eq :
        (((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp
          (e.toContinuousLinearMap.comp
            (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
              ((p.1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)))).comp e.symm.toContinuousLinearMap =
        ((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp D := by
      ext z; simp [D]
    rw [hcomp_eq]
    change |LinearMap.det (((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).toLinearMap.comp D.toLinearMap)| = p.1
    rw [LinearMap.det_comp, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det,
      s6_det_complex_mul_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul, hD_det, abs_of_pos hρ_pos]
  -- Pull back from `S` via `e : ℝ × ℝ ≃ ℂ` to apply `integral_image_eq_integral_abs_det_fderiv_smul`!
  let Ψ : ℂ → ℂ := Φ ∘ e.symm
  have hΨ_img : Ψ '' (e '' S) = A \ ray := by
    rw [← Set.image_comp, show Ψ ∘ e = Φ from by ext p; simp [Ψ], hΦ_img]
  have hΨ_inj : InjOn Ψ (e '' S) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ heq
    have h1 : Φ p₁ = Φ p₂ := by simpa [Ψ] using heq
    rw [hΦ_inj hp₁ hp₂ h1]
  have heS_open : IsOpen (e '' S) := e.toHomeomorph.isOpenMap S hS_open
  let LΨ : ℂ → (ℂ →L[ℝ] ℂ) := fun z =>
    (((Complex.exp (((e.symm z).2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp
      (e.toContinuousLinearMap.comp
        (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
          (((e.symm z).1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)))).comp e.symm.toContinuousLinearMap
  have hΨ_fderiv : ∀ z ∈ e '' S, HasFDerivWithinAt Ψ (LΨ z) (e '' S) z := by
    rintro _ ⟨p, hp, rfl⟩
    have hmaps : MapsTo e.symm (e '' S) S := by
      rintro _ ⟨q, hq, rfl⟩; simpa using hq
    have hfd := (hΦ_fderiv p hp).comp (e p) (e.symm.hasFDerivAt.hasFDerivWithinAt (s := e '' S)) hmaps
    simpa [Ψ, LΨ] using hfd
  rw [hA_eq, ← hΨ_img]
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume heS_open.measurableSet hΨ_fderiv hΨ_inj h]
  have heS_pre : e '' S = Complex.measurableEquivRealProd ⁻¹' S := by
    ext z; constructor
    · rintro ⟨p, hp, rfl⟩; simpa [e, Complex.measurableEquivRealProd_apply] using hp
    · intro hz; refine ⟨Complex.measurableEquivRealProd z, hz, ?_⟩
      change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM z) = z
      exact Complex.equivRealProdCLM.symm_apply_apply z
  rw [heS_pre]
  -- Directly rewrite via `Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb`!
  have hrew : (∫ z in Complex.measurableEquivRealProd ⁻¹' S, |(LΨ z).det| • h (Ψ z)) =
      ∫ p in S, p.1 * h (Φ p) := by
    have h1 := Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => |(LΨ (e p)).det| • h (Φ p)) S
    have heq_f : ∀ z, |(LΨ z).det| • h (Ψ z) =
        |(LΨ (e (Complex.measurableEquivRealProd z))).det| • h (Φ (Complex.measurableEquivRealProd z)) := fun z => by
      have hz_eq : e (Complex.measurableEquivRealProd z) = z :=
        Complex.equivRealProdCLM.symm_apply_apply z
      rw [hz_eq]; rfl
    simp_rw [heq_f]
    rw [h1]
    refine MeasureTheory.setIntegral_congr_fun hS_open.measurableSet (fun p hp => ?_)
    have hdet_eq : |(LΨ (e p)).det| = p.1 := by
      have hclm : LΨ (e p) =
          (((Complex.exp ((p.2 : ℂ) * Complex.I)) • (1 : ℂ →L[ℝ] ℂ)).comp
            (e.toContinuousLinearMap.comp
              (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
                ((p.1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)))).comp e.symm.toContinuousLinearMap := by
        ext z; simp [LΨ]
      rw [hclm, hdet p hp]
    rw [smul_eq_mul, hdet_eq]
  rw [hrew]
  have hint_S : IntegrableOn (fun p : ℝ × ℝ => p.1 * h (Φ p)) S (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ => p.1 * h (Φ p)) (Icc r₁ r₂ ×ˢ Icc 0 (2 * Real.pi)) := by
      refine continuousOn_fst.mul (hcont.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn ?_)
      rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₁ hρ.1
      dsimp only [Φ]
      simp only [Set.mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρ
    exact (hcomp_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_S]
  have hIoo_Ioc : ∀ {a b : ℝ} (f : ℝ → ℝ), ∫ x in Ioo a b, f x = ∫ x in Ioc a b, f x :=
    fun f => MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc
  simp_rw [hIoo_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hr₁₂),
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rfl

/-- Smooth `C¹` cubic Hermite cutoff: `1` for `r ≤ a`, strictly decreasing on `[a, b]`, `0` for `r ≥ b`. -/
private def s6Cutoff (a b r : ℝ) : ℝ :=
  if r ≤ a then 1
  else if b ≤ r then 0
  else let t := (r - a) / (b - a); 1 - 3 * t ^ 2 + 2 * t ^ 3

private def s6CutoffDeriv (a b r : ℝ) : ℝ :=
  if r ≤ a then 0
  else if b ≤ r then 0
  else let t := (r - a) / (b - a); (-6 * t + 6 * t ^ 2) / (b - a)

private lemma s6Cutoff_bounds {a b : ℝ} (hab : a < b) (r : ℝ) :
    0 ≤ s6Cutoff a b r ∧ s6Cutoff a b r ≤ 1 := by
  dsimp [s6Cutoff]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · push Not at h1 h2
    set t := (r - a) / (b - a)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hlo : 1 - 3 * t ^ 2 + 2 * t ^ 3 = (1 - t) ^ 2 * (1 + 2 * t) := by ring
    have hhi : 1 - (1 - 3 * t ^ 2 + 2 * t ^ 3) = t ^ 2 * (3 - 2 * t) := by ring
    constructor <;> nlinarith

private lemma s6CutoffDeriv_nonpos {a b : ℝ} (hab : a < b) (r : ℝ) :
    s6CutoffDeriv a b r ≤ 0 := by
  dsimp [s6CutoffDeriv]
  split_ifs with h1 h2
  · exact le_rfl
  · exact le_rfl
  · push Not at h1 h2
    set t := (r - a) / (b - a)
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hnum : -6 * t + 6 * t ^ 2 ≤ 0 := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith)

private lemma s6Cutoff_hasDerivAt {a b : ℝ} (hab : a < b) (r : ℝ) :
    HasDerivAt (s6Cutoff a b) (s6CutoffDeriv a b r) r := by
  let p : ℝ → ℝ := fun x => 1 - 3 * ((x - a) / (b - a)) ^ 2 + 2 * ((x - a) / (b - a)) ^ 3
  let p' : ℝ → ℝ := fun x => (-6 * ((x - a) / (b - a)) + 6 * ((x - a) / (b - a)) ^ 2) / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (p' x) x := fun x => by
    have ht : HasDerivAt (fun y : ℝ => (y - a) / (b - a)) (1 / (b - a)) x := by
      simpa using ((hasDerivAt_id x).sub_const a).div_const (b - a)
    have h1 := ((hasDerivAt_const x (1 : ℝ)).sub ((ht.pow 2).const_mul 3)).add ((ht.pow 3).const_mul 2)
    convert h1 using 1
    dsimp [p']; field_simp [hba]; ring
  have hpa : p a = 1 := by dsimp [p]; simp
  have hpb : p b = 0 := by dsimp [p]; rw [div_self hba]; ring
  have hp'a : p' a = 0 := by dsimp [p']; simp
  have hp'b : p' b = 0 := by dsimp [p']; rw [div_self hba]; ring
  have hasDeriv_of_Iic_Ici : ∀ (f : ℝ → ℝ) (d x : ℝ),
      HasDerivWithinAt f d (Iic x) x → HasDerivWithinAt f d (Ici x) x → HasDerivAt f d x := by
    intro f d x hL hR
    rw [hasDerivAt_iff_tendsto_slope]
    rw [hasDerivWithinAt_iff_tendsto_slope] at hL hR
    have hunion : (Iic x \ {x}) ∪ (Ici x \ {x}) = ({x} : Set ℝ)ᶜ := by
      ext y; simp only [mem_union, mem_diff, mem_Iic, mem_Ici, mem_singleton_iff, mem_compl_iff]
      constructor
      · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne
      · intro hne; rcases le_total y x with h | h <;> [exact Or.inl ⟨h, hne⟩; exact Or.inr ⟨h, hne⟩]
    have hsup := hL.sup hR
    rw [← nhdsWithin_union, hunion] at hsup
    exact hsup
  rcases lt_trichotomy r a with hra | rfl | hra
  · have hev : s6Cutoff a b =ᶠ[𝓝 r] fun _ => 1 :=
      Filter.eventually_of_mem (Iio_mem_nhds hra) (fun x hx => by simp [s6Cutoff, le_of_lt hx])
    have hd : s6CutoffDeriv a b r = 0 := by simp [s6CutoffDeriv, le_of_lt hra]
    rw [hd]; exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev
  · rw [show s6CutoffDeriv r b r = 0 by simp [s6CutoffDeriv]]
    refine hasDeriv_of_Iic_Ici (s6Cutoff r b) 0 r ?_ ?_
    · have hev : s6Cutoff r b =ᶠ[𝓝[≤] r] fun _ => 1 :=
        Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => by simp [s6Cutoff, Set.mem_Iic.mp hx])
      exact (hasDerivAt_const r (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [s6Cutoff])
    · have hev : s6Cutoff r b =ᶠ[𝓝[≥] r] p := by
        filter_upwards [Ico_mem_nhdsGE hab] with x hx
        by_cases hxa : x = r
        · subst hxa; simp [s6Cutoff, hpa]
        · simp [s6Cutoff, not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxa)), not_le.mpr hx.2, p]
      have h1 : HasDerivWithinAt p 0 (Ici r) r := by simpa [hp'a] using (hp_deriv r).hasDerivWithinAt
      exact h1.congr_of_eventuallyEq hev (by simp [s6Cutoff, hpa])
  · rcases lt_trichotomy r b with hrb | rfl | hrb
    · have hev : s6Cutoff a b =ᶠ[𝓝 r] p :=
        Filter.eventually_of_mem (Ioo_mem_nhds hra hrb) (fun x hx => by
          simp [s6Cutoff, not_le.mpr hx.1, not_le.mpr hx.2, p])
      have hd : s6CutoffDeriv a b r = p' r := by
        simp [s6CutoffDeriv, not_le.mpr hra, not_le.mpr hrb, p']
      rw [hd]; exact (hp_deriv r).congr_of_eventuallyEq hev
    · rw [show s6CutoffDeriv a r r = 0 by simp [s6CutoffDeriv]]
      refine hasDeriv_of_Iic_Ici (s6Cutoff a r) 0 r ?_ ?_
      · have hev : s6Cutoff a r =ᶠ[𝓝[≤] r] p := by
          filter_upwards [Ioc_mem_nhdsLE hab] with x hx
          by_cases hxb : x = r
          · subst hxb; simp [s6Cutoff, not_le.mpr hab, hpb]
          · simp [s6Cutoff, not_le.mpr hx.1, not_le.mpr (lt_of_le_of_ne hx.2 hxb), p]
        have h1 : HasDerivWithinAt p 0 (Iic r) r := by simpa [hp'b] using (hp_deriv r).hasDerivWithinAt
        exact h1.congr_of_eventuallyEq hev (by simp [s6Cutoff, not_le.mpr hab, hpb])
      · have hev : s6Cutoff a r =ᶠ[𝓝[≥] r] fun _ => 0 :=
          Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => by
            simp [s6Cutoff, not_le.mpr (lt_of_lt_of_le hab (Set.mem_Ici.mp hx)), Set.mem_Ici.mp hx])
        exact (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
          (by simp [s6Cutoff, not_le.mpr hab])
    · have hev : s6Cutoff a b =ᶠ[𝓝 r] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hrb) (fun x hx => by
          simp [s6Cutoff, not_le.mpr (lt_trans hab hx), le_of_lt hx])
      have hd : s6CutoffDeriv a b r = 0 := by
        simp [s6CutoffDeriv, not_le.mpr hra, le_of_lt hrb]
      rw [hd]; exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma s6CutoffDeriv_continuous {a b : ℝ} (hab : a < b) :
    Continuous (s6CutoffDeriv a b) := by
  let p' : ℝ → ℝ := fun x => (-6 * ((x - a) / (b - a)) + 6 * ((x - a) / (b - a)) ^ 2) / (b - a)
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have hp'_cont : Continuous p' := by dsimp [p']; fun_prop
  have h1 : ContinuousOn (s6CutoffDeriv a b) (Iic a) :=
    (continuousOn_const (c := (0 : ℝ))).congr (fun x hx => by simp [s6CutoffDeriv, Set.mem_Iic.mp hx])
  have h2 : ContinuousOn (s6CutoffDeriv a b) (Icc a b) :=
    hp'_cont.continuousOn.congr (fun x hx => by
      dsimp [s6CutoffDeriv]
      by_cases hxa : x ≤ a
      · have heq : x = a := le_antisymm hxa hx.1
        subst heq; simp [p']
      · by_cases hxb : b ≤ x
        · have heq : x = b := le_antisymm hx.2 hxb
          subst heq; simp [p', div_self hba]
        · simp [p', hxa, hxb])
  have h3 : ContinuousOn (s6CutoffDeriv a b) (Ici b) :=
    (continuousOn_const (c := (0 : ℝ))).congr (fun x hx => by
      simp [s6CutoffDeriv, not_le.mpr (lt_of_lt_of_le hab hx), Set.mem_Ici.mp hx])
  have h12 : ContinuousOn (s6CutoffDeriv a b) (Iic b) := by
    have heq : Iic b = Iic a ∪ Icc a b := by
      ext x; simp only [mem_Iic, mem_union, mem_Icc]; constructor
      · intro hx; rcases le_total x a with h | h <;> [exact Or.inl h; exact Or.inr ⟨h, hx⟩]
      · rintro (h | h); exact le_trans h (le_of_lt hab); exact h.2
    rw [heq]; exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Icc
  have hall : ContinuousOn (s6CutoffDeriv a b) univ := by
    have heq : (univ : Set ℝ) = Iic b ∪ Ici b := by
      ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Ici, true_iff]; exact le_total x b
    rw [heq]; exact h12.union_of_isClosed h3 isClosed_Iic isClosed_Ici
  exact continuousOn_univ.mp hall

/-- Mean-value lower bound on circles: for `F` holomorphic on `ball 0 1` and `r ∈ (0, 1)`,
    `2π * ‖F 0‖² ≤ ∫ θ in 0..2π, ‖F (r e^{iθ})‖²`. -/
private lemma circle_l2_ge_center {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * Real.pi * ‖F 0‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
  have hmean : (2 * Real.pi : ℂ) * F 0 =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hcauchy := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty (Metric.mem_ball_self hr0) (hF.continuousOn.mono (Metric.closedBall_subset_ball hr1))
      (fun z hz => hF.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (le_of_lt hr1) hz.1)))
    have hci : (∮ z in C(0, r), (z - 0)⁻¹ • F z) =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      simp only [circleIntegral, deriv_circleMap, circleMap, zero_add, sub_zero, smul_eq_mul]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
      have he : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      field_simp [hrc, he]
    rw [hci] at hcauchy
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have h2piI : (2 * Real.pi * Complex.I : ℂ) * F 0 =
        Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      simpa [smul_eq_mul] using hcauchy.symm
    exact mul_left_cancel₀ hI (by linear_combination h2piI)
  have hcont : Continuous (fun θ : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hF.continuousOn.comp_continuous
      (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
      (fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hr0), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr1)
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - F 0‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
  have hexpand : ∀ θ : ℝ,
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - F 0‖ ^ 2 =
        ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 + ‖F 0‖ ^ 2 -
          2 * (star (F 0) * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
    intro θ
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hint1 : IntervalIntegrable (fun θ => ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
      volume 0 (2 * Real.pi) := (hcont.norm.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun _ : ℝ => ‖F 0‖ ^ 2) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hint3 : IntervalIntegrable
      (fun θ => 2 * (star (F 0) * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hcont))).intervalIntegrable _ _
  have hcross : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (star (F 0) * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) =
      2 * Real.pi * ‖F 0‖ ^ 2 := by
    have hint_f : IntervalIntegrable (fun θ : ℝ => star (F 0) * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
        volume 0 (2 * Real.pi) :=
      ((continuous_const (y := star (F 0))).mul hcont).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint_f
    have hconst_mul := intervalIntegral.integral_const_mul (μ := volume) (star (F 0))
      (fun θ : ℝ => F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (a := 0) (b := 2 * Real.pi)
    change ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.reCLM (star (F 0) * F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = _
    rw [hre_int, hconst_mul, ← hmean]
    have hmul : star (F 0) * ((2 * Real.pi : ℂ) * F 0) = (((2 * Real.pi * ‖F 0‖ ^ 2 : ℝ) : ℂ)) := by
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
      push_cast; ring
    rw [hmul, Complex.reCLM_apply, Complex.ofReal_re]
  have hstep : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - F 0‖ ^ 2) =
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) +
        2 * Real.pi * ‖F 0‖ ^ 2 - 2 * (2 * Real.pi * ‖F 0‖ ^ 2) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_sub (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_const_mul, hcross]
  linarith

/-- Radial energy lower bound on circles: for `h` holomorphic on `ball 0 1` and `ρ ∈ (0, 1)`,
    `2π * ‖deriv h 0‖² * ρ² ≤ ∫ θ in 0..2π, Re (star (h (ρ e^{iθ})) * (ρ e^{iθ}) * deriv h (ρ e^{iθ}))`. -/
private lemma circle_re_star_mul_z_deriv_ge {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    2 * Real.pi * ‖deriv h 0‖ ^ 2 * ρ ^ 2 ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
  let w : ℝ → ℝ → ℂ := fun r θ =>
    star (h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
      ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  let ψ : ℝ → ℝ := fun r => ∫ θ in (0 : ℝ)..(2 * Real.pi), (w r θ).re
  have hh'_diff : DifferentiableOn ℂ (deriv h) (Metric.ball 0 1) := hh.deriv Metric.isOpen_ball
  have hh''_diff : DifferentiableOn ℂ (deriv (deriv h)) (Metric.ball 0 1) := hh'_diff.deriv Metric.isOpen_ball
  -- Pointwise identity: `∂_r (Re w) = 2 * r * ‖h'(r e^{iθ})‖² + (1 / r) * ∂_θ (Im w)` for `r ∈ (0, 1)`!
  have hw_deriv_r : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ => (w t θ).re)
        (2 * r * ‖deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 +
          r⁻¹ * ((star (h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  deriv (deriv h) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) -
            Complex.I * star (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
              (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).im)) r := by
    intro r hr θ
    set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set z : ℂ := (r : ℂ) * eθ
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr.1), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
    have hpath : HasDerivAt (fun t : ℝ => (t : ℂ) * eθ) eθ r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const eθ
    have hh_r : HasDerivAt (fun t : ℝ => h ((t : ℂ) * eθ)) (deriv h z * eθ) r := by
      have h1 := ((hh.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hpath
      exact h1.congr_deriv (by change eθ * deriv h z = deriv h z * eθ; ring)
    have hstar_r : HasDerivAt (fun t : ℝ => star (h ((t : ℂ) * eθ))) (star (deriv h z * eθ)) r := by
      simpa [Function.comp_def, Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r hh_r
    have hh'_r : HasDerivAt (fun t : ℝ => deriv h ((t : ℂ) * eθ)) (deriv (deriv h) z * eθ) r := by
      have h1 := ((hh'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r hpath
      exact h1.congr_deriv (by change eθ * deriv (deriv h) z = deriv (deriv h) z * eθ; ring)
    have hzf'_r : HasDerivAt (fun t : ℝ => ((t : ℂ) * eθ) * deriv h ((t : ℂ) * eθ))
        (eθ * deriv h z + z * (deriv (deriv h) z * eθ)) r := hpath.fun_mul hh'_r
    have hw_r : HasDerivAt (fun t : ℝ => w t θ)
        (star (deriv h z * eθ) * (z * deriv h z) +
          star (h z) * (eθ * deriv h z + z * (deriv (deriv h) z * eθ))) r := by
      have h1 := hstar_r.fun_mul hzf'_r
      simpa [w, z, eθ, mul_assoc] using h1
    have hre_r : HasDerivAt (fun t : ℝ => (w t θ).re)
        (star (deriv h z * eθ) * (z * deriv h z) +
          star (h z) * (eθ * deriv h z + z * (deriv (deriv h) z * eθ))).re r := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hw_r
    convert hre_r using 1
    have hre_term1 : (star (deriv h z * eθ) * (z * deriv h z)).re = r * ‖deriv h z‖ ^ 2 := by
      have h1 : star (deriv h z * eθ) * (z * deriv h z) = (r : ℂ) * (star (deriv h z) * deriv h z) := by
        have he_mul : star eθ * eθ = 1 := by
          dsimp [eθ]; rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
        rw [star_mul']
        dsimp only [z]
        calc star (deriv h ((r : ℂ) * eθ)) * star eθ * ((r : ℂ) * eθ * deriv h ((r : ℂ) * eθ))
            = (r : ℂ) * (star eθ * eθ) * (star (deriv h ((r : ℂ) * eθ)) * deriv h ((r : ℂ) * eθ)) := by ring
          _ = (r : ℂ) * (star (deriv h ((r : ℂ) * eθ)) * deriv h ((r : ℂ) * eθ)) := by rw [he_mul, mul_one]
      rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hre_term2 : (Complex.I * star (z * deriv h z) * (z * deriv h z)).im = r ^ 2 * ‖deriv h z‖ ^ 2 := by
      have h1 : star (z * deriv h z) * (z * deriv h z) = ((r ^ 2 * ‖deriv h z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, norm_mul, mul_pow,
          show ‖z‖ = r by dsimp [z, eθ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr.1),
            Complex.norm_exp_ofReal_mul_I, mul_one]]
      rw [mul_assoc, h1, Complex.I_mul_im, Complex.ofReal_re]
    have hre_term3 : (star (h z) * (Complex.I * z * (deriv h z + z * deriv (deriv h) z))).im =
        r * (star (h z) * (eθ * deriv h z + z * (deriv (deriv h) z * eθ))).re := by
      have h1 : star (h z) * (Complex.I * z * (deriv h z + z * deriv (deriv h) z)) =
          Complex.I * ((r : ℂ) * (star (h z) * (eθ * deriv h z + z * (deriv (deriv h) z * eθ)))) := by
        dsimp [z]; ring
      rw [h1, Complex.I_mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Complex.add_re, hre_term1, Complex.sub_im, hre_term3, hre_term2]
    field_simp [ne_of_gt hr.1]
    ring
  -- Also the `θ`-derivative of `Im (w r θ)` is precisely that second bracket!
  have hw_deriv_θ : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      HasDerivAt (fun φ : ℝ => (w r φ).im)
        (star (h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (Complex.I * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  deriv (deriv h) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) -
          Complex.I * star (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).im θ := by
    intro r hr θ
    set z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hr.1), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
    have hpath : HasDerivAt (fun φ : ℝ => (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) (Complex.I * z) θ := by
      have h1 : HasDerivAt (fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I))
          (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := by
        simpa [Function.comp_def] using
          ((Complex.hasDerivAt_exp _).comp (θ : ℂ) ((hasDerivAt_id' (θ : ℂ)).mul_const Complex.I)).comp_ofReal
      convert h1.const_mul (r : ℂ) using 1
      dsimp [z]; ring
    have hh_θ : HasDerivAt (fun φ : ℝ => h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
        (deriv h z * (Complex.I * z)) θ := by
      have h1 := ((hh.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hpath
      exact h1.congr_deriv (by change (Complex.I * z) * deriv h z = deriv h z * (Complex.I * z); ring)
    have hstar_θ : HasDerivAt (fun φ : ℝ => star (h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))))
        (-Complex.I * star (z * deriv h z)) θ := by
      have h1 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ hh_θ
      refine h1.congr_deriv ?_
      change starRingEnd ℂ (deriv h z * (Complex.I * z)) = -Complex.I * star (z * deriv h z)
      simp only [Complex.star_def, map_mul, Complex.conj_I]; ring
    have hh'_θ : HasDerivAt (fun φ : ℝ => deriv h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
        (deriv (deriv h) z * (Complex.I * z)) θ := by
      have h1 := ((hh'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ hpath
      exact h1.congr_deriv (by change (Complex.I * z) * deriv (deriv h) z = deriv (deriv h) z * (Complex.I * z); ring)
    have hzf'_θ : HasDerivAt (fun φ : ℝ => ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
        deriv h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
        (Complex.I * z * (deriv h z + z * deriv (deriv h) z)) θ := by
      convert hpath.fun_mul hh'_θ using 1; ring
    have hw_θ := hstar_θ.fun_mul hzf'_θ
    have him_θ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hw_θ
    have hfn_eq : (fun φ : ℝ => (w r φ).im) =
        Complex.imCLM ∘ fun φ : ℝ =>
          star (h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) *
            (((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
              deriv h ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) := by
      ext φ; simp [w, mul_assoc]
    rw [hfn_eq]
    refine him_θ.congr_deriv ?_
    simp only [Complex.imCLM_apply]; congr 1; ring
  -- Apply 1D FTC + Fubini on `[ε, ρ] × [0, 2π]` for every `ε ∈ (0, ρ)` and let `ε ↓ 0`!
  set D_fun : ℝ → ℝ → ℝ := fun t θ =>
    (star (deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I)) *
      (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) +
      star (h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        (Complex.exp ((θ : ℂ) * Complex.I) * deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (deriv (deriv h) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              Complex.exp ((θ : ℂ) * Complex.I)))).re
  have hD_cont : ContinuousOn (fun p : ℝ × ℝ => D_fun p.1 p.2) (Icc 0 ρ ×ˢ Icc 0 (2 * Real.pi)) := by
    have hz_cont : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Icc 0 ρ ×ˢ Icc 0 (2 * Real.pi)) :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
    have hz_maps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Icc 0 ρ ×ˢ Icc 0 (2 * Real.pi)) (Metric.ball 0 1) := fun p hp => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hp.1.1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt hp.1.2 hρ1
    have h1 := hh.continuousOn.comp hz_cont hz_maps
    have h2 := hh'_diff.continuousOn.comp hz_cont hz_maps
    have h3 := hh''_diff.continuousOn.comp hz_cont hz_maps
    have he : ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I))
        (Icc 0 ρ ×ˢ Icc 0 (2 * Real.pi)) :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
    exact Complex.continuous_re.continuousOn.comp
      (((Complex.continuous_conj.continuousOn.comp (h2.mul he) (mapsTo_univ _ _)).mul (hz_cont.mul h2)).add
        ((Complex.continuous_conj.continuousOn.comp h1 (mapsTo_univ _ _)).mul
          ((he.mul h2).add (hz_cont.mul (h3.mul he))))) (mapsTo_univ _ _)
  have hw_deriv_D : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ, HasDerivAt (fun s : ℝ => (w s θ).re) (D_fun t θ) t := by
    intro t ht θ
    set eθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    set z : ℂ := (t : ℂ) * eθ
    have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht.1), Complex.norm_exp_ofReal_mul_I, mul_one]; exact ht.2
    have hpath : HasDerivAt (fun s : ℝ => (s : ℂ) * eθ) eθ t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const eθ
    have hh_r : HasDerivAt (fun s : ℝ => h ((s : ℂ) * eθ)) (deriv h z * eθ) t := by
      have h1 := ((hh.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hpath
      exact h1.congr_deriv (by change eθ * deriv h z = deriv h z * eθ; ring)
    have hstar_r : HasDerivAt (fun s : ℝ => star (h ((s : ℂ) * eθ))) (star (deriv h z * eθ)) t := by
      simpa [Function.comp_def, Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hh_r
    have hh'_r : HasDerivAt (fun s : ℝ => deriv h ((s : ℂ) * eθ)) (deriv (deriv h) z * eθ) t := by
      have h1 := ((hh'_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hpath
      exact h1.congr_deriv (by change eθ * deriv (deriv h) z = deriv (deriv h) z * eθ; ring)
    have hzf'_r : HasDerivAt (fun s : ℝ => ((s : ℂ) * eθ) * deriv h ((s : ℂ) * eθ))
        (eθ * deriv h z + z * (deriv (deriv h) z * eθ)) t := hpath.fun_mul hh'_r
    have hw_r : HasDerivAt (fun s : ℝ => w s θ)
        (star (deriv h z * eθ) * (z * deriv h z) +
          star (h z) * (eθ * deriv h z + z * (deriv (deriv h) z * eθ))) t := by
      simpa [w, z, eθ, mul_assoc] using hstar_r.fun_mul hzf'_r
    simpa [D_fun, z, eθ, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw_r
  have hD_eq_split : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      D_fun t θ = 2 * t * ‖deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 +
        t⁻¹ * (star (h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (Complex.I * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                deriv (deriv h) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) -
          Complex.I * star (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).im := fun t ht θ =>
    (hw_deriv_D t ht θ).unique (hw_deriv_r t ht θ)
  have hstep_eps : ∀ ε : ℝ, 0 < ε → ε < ρ →
      2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - ε ^ 2) ≤ ψ ρ - ψ ε := by
    intro ε hε0 hερ
    have hint_D : IntegrableOn (fun p : ℝ × ℝ => D_fun p.1 p.2) (Icc ε ρ ×ˢ Icc 0 (2 * Real.pi)) volume :=
      (hD_cont.mono (Set.prod_mono (Icc_subset_Icc_left (le_of_lt hε0)) Subset.rfl)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hftc_t : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        ∫ t in ε..ρ, D_fun t θ = (w ρ θ).re - (w ε θ).re := fun θ hθ => by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => (w s θ).re) (f' := fun t => D_fun t θ)
        (fun t ht => ?_) ?_
      · rw [Set.uIcc_of_le (le_of_lt hερ)] at ht
        exact hw_deriv_D t ⟨lt_of_lt_of_le hε0 ht.1, lt_of_le_of_lt ht.2 hρ1⟩ θ
      · refine (hD_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          (fun t ht => ⟨⟨le_trans (le_of_lt hε0) ht.1, ht.2⟩, hθ⟩)).intervalIntegrable_of_Icc (le_of_lt hερ)
    have hw_cont : ∀ r ∈ Icc (0 : ℝ) ρ, Continuous (fun θ : ℝ => (w r θ).re) := fun r hr => by
      have hz_c : Continuous (fun θ : ℝ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hz_m : ∀ θ : ℝ, (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1, Complex.norm_exp_ofReal_mul_I, mul_one]; exact lt_of_le_of_lt hr.2 hρ1
      exact Complex.continuous_re.comp (((Complex.continuous_conj.comp (hh.continuousOn.comp_continuous hz_c hz_m)).mul hz_c).mul
        (hh'_diff.continuousOn.comp_continuous hz_c hz_m))
    have hdiff_ψ : ψ ρ - ψ ε = ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in ε..ρ, D_fun t θ := by
      dsimp [ψ]
      rw [← intervalIntegral.integral_sub
        ((hw_cont ρ ⟨le_of_lt hρ0, le_rfl⟩).intervalIntegrable _ _)
        ((hw_cont ε ⟨le_of_lt hε0, le_of_lt hερ⟩).intervalIntegrable _ _)]
      refine (intervalIntegral.integral_congr (fun θ hθ => ?_)).symm
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
      exact hftc_t θ hθ
    have hswap : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ t in ε..ρ, D_fun t θ) =
        ∫ t in ε..ρ, ∫ θ in (0 : ℝ)..(2 * Real.pi), D_fun t θ := by
      have hint_swap : Integrable (Function.uncurry D_fun)
          ((volume.restrict (Ioc ε ρ)).prod (volume.restrict (Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hint_D.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      simpa only [← intervalIntegral.integral_of_le (le_of_lt hερ),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using
        (MeasureTheory.integral_integral_swap hint_swap).symm
    have hinner_ge : ∀ t ∈ Icc ε ρ,
        4 * Real.pi * ‖deriv h 0‖ ^ 2 * t ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), D_fun t θ := by
      intro t ht
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε0 ht.1, lt_of_le_of_lt ht.2 hρ1⟩
      have hz_c : Continuous (fun θ : ℝ => (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hz_m : ∀ θ : ℝ, (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht_oo.1), Complex.norm_exp_ofReal_mul_I, mul_one]; exact ht_oo.2
      have hterm1_cont : Continuous (fun θ : ℝ => 2 * t * ‖deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) :=
        continuous_const.mul ((hh'_diff.continuousOn.comp_continuous hz_c hz_m).norm.pow 2)
      let g_θ : ℝ → ℝ := fun θ =>
        (star (h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (Complex.I * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            (deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                deriv (deriv h) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) -
          Complex.I * star (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).im
      have hgθ_cont : Continuous g_θ := by
        have h1 := hh.continuousOn.comp_continuous hz_c hz_m
        have h2 := hh'_diff.continuousOn.comp_continuous hz_c hz_m
        have h3 := hh''_diff.continuousOn.comp_continuous hz_c hz_m
        exact Complex.continuous_im.comp
          (((Complex.continuous_conj.comp h1).mul ((continuous_const.mul hz_c).mul (h2.add (hz_c.mul h3)))).sub
            ((continuous_const.mul (Complex.continuous_conj.comp (hz_c.mul h2))).mul (hz_c.mul h2)))
      have hzero_θ : ∫ θ in (0 : ℝ)..(2 * Real.pi), g_θ θ = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hw_deriv_θ t ht_oo θ)
          (hgθ_cont.intervalIntegrable _ _)]
        simp [w, Complex.exp_two_pi_mul_I]
      have hsplit_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), D_fun t θ) =
          (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * t * ‖deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) +
            t⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), g_θ θ := by
        have hi_t1 : IntervalIntegrable (fun θ : ℝ => 2 * t * ‖deriv h ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2)
            volume 0 (2 * Real.pi) := hterm1_cont.intervalIntegrable _ _
        have hi_t2 : IntervalIntegrable (fun θ : ℝ => t⁻¹ * g_θ θ) volume 0 (2 * Real.pi) :=
          (continuous_const.mul hgθ_cont).intervalIntegrable _ _
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_t1 hi_t2]
        exact intervalIntegral.integral_congr (fun θ _ => hD_eq_split t ht_oo θ)
      rw [hsplit_int, hzero_θ, mul_zero, add_zero, intervalIntegral.integral_const_mul]
      have hl2 := circle_l2_ge_center hh'_diff ht_oo.1 ht_oo.2
      nlinarith [ht_oo.1]
    have hlhs_int : (∫ t in ε..ρ, 4 * Real.pi * ‖deriv h 0‖ ^ 2 * t) =
        2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - ε ^ 2) := by
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 2 * Real.pi * ‖deriv h 0‖ ^ 2 * s ^ 2)
          (4 * Real.pi * ‖deriv h 0‖ ^ 2 * t) t := fun t => by
        have h1 := ((hasDerivAt_pow 2 t).const_mul (2 * Real.pi * ‖deriv h 0‖ ^ 2))
        convert h1 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      ring
    rw [hdiff_ψ, hswap, ← hlhs_int]
    refine intervalIntegral.integral_mono_on (le_of_lt hερ)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _) ?_ hinner_ge
    -- Continuity of `t ↦ ∫ θ in 0..2π, D_fun t θ` on `[ε, ρ]` via uniform continuity on compact `[0, ρ] × [0, 2π]`
    have houter_cont : ContinuousOn (fun t : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), D_fun t θ) (Icc ε ρ) := by
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hD_cont
      rw [Metric.continuousOn_iff]
      intro t ht η hη
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / (2 * Real.pi + 1)) (by positivity)
      refine ⟨δ, hδ, fun s hs hst => ?_⟩
      have hi_s : IntervalIntegrable (fun θ => D_fun s θ) volume 0 (2 * Real.pi) :=
        (hD_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨⟨le_trans (le_of_lt hε0) hs.1, hs.2⟩, hθ⟩)).intervalIntegrable_of_Icc (by positivity)
      have hi_t : IntervalIntegrable (fun θ => D_fun t θ) volume 0 (2 * Real.pi) :=
        (hD_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨⟨le_trans (le_of_lt hε0) ht.1, ht.2⟩, hθ⟩)).intervalIntegrable_of_Icc (by positivity)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_s hi_t]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ => D_fun s θ - D_fun t θ) (C := η / (2 * Real.pi + 1)) (fun θ hθ => by
          rw [Set.uIoc_of_le (by positivity)] at hθ
          have hθ_cc : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hθ.1, hθ.2⟩
          have hdist_p : dist (s, θ) (t, θ) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hst
          have h1 := hδ_uc (s, θ) ⟨⟨le_trans (le_of_lt hε0) hs.1, hs.2⟩, hθ_cc⟩
            (t, θ) ⟨⟨le_trans (le_of_lt hε0) ht.1, ht.2⟩, hθ_cc⟩ hdist_p
          simpa [Real.dist_eq] using h1.le)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hbd
      have hlt : η / (2 * Real.pi + 1) * (2 * Real.pi) < η := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      linarith
    exact houter_cont.intervalIntegrable_of_Icc (le_of_lt hερ)
  -- Let `ε ↓ 0` in `hstep_eps` using `ψ ε → 0`!
  have hψ_lim0 : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
    have hcomp_b : IsCompact (Metric.closedBall (0 : ℂ) ρ) := isCompact_closedBall 0 ρ
    obtain ⟨M₁, hM₁⟩ := (hcomp_b.image_of_continuousOn (hh.continuousOn.mono (Metric.closedBall_subset_ball hρ1))).isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨M₂, hM₂⟩ := (hcomp_b.image_of_continuousOn (hh'_diff.continuousOn.mono (Metric.closedBall_subset_ball hρ1))).isBounded.subset_closedBall (0 : ℂ)
    let C : ℝ := 2 * Real.pi * max M₁ 1 * max M₂ 1
    have hlim_C : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => C * ε) := continuous_const.mul continuous_id
      have ht : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 (C * 0)) := (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using ht
    refine squeeze_zero_norm' ?_ hlim_C
    filter_upwards [Ioo_mem_nhdsGT hρ0] with ε hε
    rw [Real.norm_eq_abs]
    have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), ‖(w ε θ).re‖ ≤ max M₁ 1 * max M₂ 1 * ε := by
      intro θ _
      set z : ℂ := (ε : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_cb : z ∈ Metric.closedBall (0 : ℂ) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hε.1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact le_of_lt hε.2
      have h1 : ‖h z‖ ≤ max M₁ 1 :=
        le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM₁ ⟨z, hz_cb, rfl⟩) (le_max_left _ _)
      have h2 : ‖deriv h z‖ ≤ max M₂ 1 :=
        le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM₂ ⟨z, hz_cb, rfl⟩) (le_max_left _ _)
      have hzn : ‖z‖ = ε := by
        dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hε.1),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖(w ε θ).re‖ ≤ ‖w ε θ‖ := Complex.abs_re_le_norm _
        _ = ‖h z‖ * ε * ‖deriv h z‖ := by dsimp [w]; rw [norm_mul, norm_mul, Complex.norm_conj, hzn]
        _ ≤ max M₁ 1 * ε * max M₂ 1 := by
          have hM1p : 0 ≤ max M₁ 1 := le_trans zero_le_one (le_max_right _ _)
          exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (le_of_lt hε.1)) h2 (norm_nonneg _)
            (mul_nonneg hM1p (le_of_lt hε.1))
        _ = max M₁ 1 * max M₂ 1 * ε := by ring
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ => (w ε θ).re) (C := max M₁ 1 * max M₂ 1 * ε) (fun θ hθ => by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ; exact hpt θ hθ)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hbd
    have hmulC : max M₁ 1 * max M₂ 1 * ε * (2 * Real.pi) = C * ε := by dsimp [C]; ring
    dsimp [ψ]; linarith
  have hlimL : Tendsto (fun ε : ℝ => 2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - ε ^ 2)) (𝓝[>] 0)
      (𝓝 (2 * Real.pi * ‖deriv h 0‖ ^ 2 * ρ ^ 2)) := by
    have hc : Continuous (fun ε : ℝ => 2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - ε ^ 2)) := by fun_prop
    have ht : Tendsto (fun ε : ℝ => 2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - ε ^ 2)) (𝓝[>] 0)
        (𝓝 (2 * Real.pi * ‖deriv h 0‖ ^ 2 * (ρ ^ 2 - (0 : ℝ) ^ 2))) :=
      (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa using ht
  have hlimR : Tendsto (fun ε : ℝ => ψ ρ - ψ ε) (𝓝[>] 0) (𝓝 (ψ ρ)) := by
    simpa using tendsto_const_nhds.sub hψ_lim0
  exact le_of_tendsto_of_tendsto hlimL hlimR
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hρ0) fun ε hε => hstep_eps ε hε.1 hε.2)

/-! ### Part 2: Gronwall's Area Theorem (`|b₁| ≤ 1`) -/

private lemma s6_hasFDerivAt_norm_complex {z : ℂ} (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖)
      ((‖z‖⁻¹ : ℝ) • (Complex.reCLM.comp ((star z) • (1 : ℂ →L[ℝ] ℂ)))) z := by
  have hsq : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2)
      ((2 : ℝ) • (Complex.reCLM.comp ((star z) • (1 : ℂ →L[ℝ] ℂ)))) z := by
    have h1 : HasFDerivAt (fun w : ℂ => star w * w)
        ((star z) • (1 : ℂ →L[ℝ] ℂ) + (z • (Complex.conjCLE : ℂ →L[ℝ] ℂ))) z := by
      have hmul := (Complex.conjCLE.hasFDerivAt (x := z)).mul (hasFDerivAt_id z)
      refine hmul.congr_fderiv ?_
      ext v; simp [smul_eq_mul]
    have h2 := Complex.reCLM.hasFDerivAt.comp z h1
    have hfn : (Complex.reCLM ∘ fun w : ℂ => star w * w) = fun w : ℂ => ‖w‖ ^ 2 := by
      ext w; simp [Complex.conj_mul', ← Complex.ofReal_pow]
    rw [hfn] at h2
    refine h2.congr_fderiv ?_
    ext v
    change (star z * v + z * starRingEnd ℂ v).re = 2 * (star z * v).re
    rw [Complex.add_re]
    have hconj : (z * starRingEnd ℂ v).re = (star z * v).re := by
      rw [← Complex.conj_re, map_mul, Complex.conj_conj, Complex.star_def, mul_comm]
    rw [hconj]; ring
  have hsqrt := Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hcomp := hsqrt.hasFDerivAt.comp z hsq
  have hfn : Real.sqrt ∘ (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => ‖w‖ := by
    ext w; exact Real.sqrt_sq (norm_nonneg w)
  rw [hfn, Real.sqrt_sq (norm_nonneg z)] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  change (2 * (star z * v).re) * (1 / (2 * ‖z‖)) = ‖z‖⁻¹ * (star z * v).re
  field_simp [norm_ne_zero_iff.mpr hz]

/-- **Gronwall's Area Theorem (`|b₁| ≤ 1`):** If `g(ζ) = ζ⁻¹ + h(ζ)` is injective on `𝔻 \ {0}`
    with `h` holomorphic on `𝔻`, then `‖deriv h 0‖ ≤ 1`. -/
theorem gronwall_area_b1_le_one {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (hinj : InjOn (fun ζ : ℂ => ζ⁻¹ + h ζ) (Metric.ball 0 1 \ {0})) :
    ‖deriv h 0‖ ≤ 1 := by
  let g : ℂ → ℂ := fun ζ => ζ⁻¹ + h ζ
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1 \ {0}) :=
    (differentiableOn_id.inv (fun _ hz => hz.2)).add (hh.mono diff_subset)
  have hopen_punct : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hg_deriv_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, deriv g ζ ≠ 0 :=
    deriv_ne_zero_of_injOn hopen_punct hg_diff hinj
  have hg_open_img : ∀ U : Set ℂ, IsOpen U → U ⊆ Metric.ball (0 : ℂ) 1 \ {0} → IsOpen (g '' U) := by
    intro U hU hUsub
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨ζ, hζU, rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hζU)
    have han : AnalyticOnNhd ℂ g (Metric.ball ζ r) :=
      (hg_diff.mono (hball.trans hUsub)).analyticOnNhd Metric.isOpen_ball
    have hnc : ¬ (∃ c : ℂ, ∀ w ∈ Metric.ball ζ r, g w = c) := by
      rintro ⟨c, hc⟩
      have hev : g =ᶠ[𝓝 ζ] fun _ => c := Filter.eventually_of_mem (Metric.ball_mem_nhds ζ hr) hc
      exact hg_deriv_ne ζ (hUsub hζU) (by rw [hev.deriv_eq, deriv_const])
    have hopen_b := (han.is_constant_or_isOpen (convex_ball ζ r).isPreconnected).resolve_left hnc
      (Metric.ball ζ r) Subset.rfl Metric.isOpen_ball
    exact Filter.mem_of_superset (hopen_b.mem_nhds (mem_image_of_mem g (Metric.mem_ball_self hr)))
      (image_mono hball)
  -- Prove `‖deriv h 0‖ ≤ r₁⁻²` for every `r₁ ∈ (0, 1)`, then let `r₁ ↑ 1`!
  suffices hstep : ∀ r₁ : ℝ, 0 < r₁ → r₁ < 1 → ‖deriv h 0‖ ≤ r₁⁻¹ ^ 2 by
    have hlim : Tendsto (fun r₁ : ℝ => r₁⁻¹ ^ 2) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun r : ℝ => r⁻¹ ^ 2) 1 := (continuousAt_inv₀ one_ne_zero).pow 2
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun r₁ hr₁ => hstep r₁ hr₁.1 hr₁.2)
  intro r₁ hr₁0 hr₁1
  set r₂ : ℝ := (r₁ + 1) / 2
  have hr₁₂ : r₁ < r₂ := by dsimp [r₂]; linarith
  have hr₂1 : r₂ < 1 := by dsimp [r₂]; linarith
  have hr₂_pos : 0 < r₂ := lt_trans hr₁0 hr₁₂
  -- Uniform bound `M_h` on `‖h ζ‖` over `closedBall 0 r₂`
  obtain ⟨M_h0, hM_h0⟩ :=
    ((isCompact_closedBall (0 : ℂ) r₂).image_of_continuousOn (hh.continuousOn.mono (Metric.closedBall_subset_ball hr₂1))).isBounded.subset_closedBall (0 : ℂ)
  set M_h : ℝ := max M_h0 1
  have hMh_pos : 0 < M_h := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hh_bd : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r₂, ‖h ζ‖ ≤ M_h := fun ζ hζ =>
    le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hM_h0 ⟨ζ, hζ, rfl⟩) (le_max_left _ _)
  -- Step A: Exterior `g '' (ball 0 r₁ \ {0})` contains `{W | M₀ ≤ ‖W‖}` via open mapping on `q(ζ) = ζ / (1 + ζ h ζ)`!
  obtain ⟨M₀, hM₀_pos, hExt⟩ : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ W : ℂ, M₀ ≤ ‖W‖ → W ∈ g '' (Metric.ball 0 r₁ \ {0}) := by
    let r₀ : ℝ := min (r₁ / 2) (1 / (4 * M_h))
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁0) (by positivity)
    have hr₀_le1 : r₀ ≤ r₁ / 2 := min_le_left _ _
    have hr₀_lt_r₁ : r₀ < r₁ := lt_of_le_of_lt hr₀_le1 (by linarith)
    have hr₀_lt_r₂ : r₀ < r₂ := lt_trans hr₀_lt_r₁ hr₁₂
    have hden_ne : ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, 1 + ζ * h ζ ≠ 0 := by
      intro ζ hζ h0
      have hζn : ‖ζ‖ < r₀ := mem_ball_zero_iff.mp hζ
      have hζcb : ζ ∈ Metric.closedBall (0 : ℂ) r₂ := mem_closedBall_zero_iff.mpr (le_of_lt (lt_trans hζn hr₀_lt_r₂))
      have hprod : ‖ζ * h ζ‖ < 1 / 2 := by
        rw [norm_mul]
        have h1 := hh_bd ζ hζcb
        have h2 : r₀ ≤ 1 / (4 * M_h) := min_le_right _ _
        have h3 : r₀ * M_h ≤ 1 / 4 := by
          have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hMh_pos)
          have heq : 1 / (4 * M_h) * M_h = 1 / 4 := by field_simp [ne_of_gt hMh_pos]
          linarith
        nlinarith [norm_nonneg ζ, norm_nonneg (h ζ)]
      have hnorm1 : ‖ζ * h ζ‖ = 1 := by
        have : ζ * h ζ = -1 := eq_neg_of_add_eq_zero_right h0
        rw [this, norm_neg, norm_one]
      linarith
    let q : ℂ → ℂ := fun ζ => ζ / (1 + ζ * h ζ)
    have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 r₀) := fun ζ hζ =>
      (differentiableAt_id.div ((differentiableAt_const 1).add (differentiableAt_id.mul
        (hh.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (le_of_lt (lt_trans hr₀_lt_r₂ hr₂1)) hζ)))))
        (hden_ne ζ hζ)).differentiableWithinAt
    have hq_deriv0 : HasDerivAt q 1 0 := by
      have hh0 : DifferentiableAt ℂ h 0 := hh.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      have hden_d : HasDerivAt (fun ζ : ℂ => 1 + ζ * h ζ) (h 0) 0 := by
        simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hh0.hasDerivAt)
      have h1 := (hasDerivAt_id' (0 : ℂ)).fun_div hden_d (by simp)
      simpa [q] using h1
    have hq_open : IsOpen (q '' Metric.ball 0 r₀) := by
      have han := hq_diff.analyticOnNhd Metric.isOpen_ball
      have hnc : ¬ (∃ c : ℂ, ∀ ζ ∈ Metric.ball (0 : ℂ) r₀, q ζ = c) := by
        rintro ⟨c, hc⟩
        have hev : q =ᶠ[𝓝 (0 : ℂ)] fun _ => c := Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr₀_pos) hc
        have h0 := hq_deriv0.unique ((hasDerivAt_const (0 : ℂ) c).congr_of_eventuallyEq hev)
        exact one_ne_zero h0
      exact (han.is_constant_or_isOpen (convex_ball 0 r₀).isPreconnected).resolve_left hnc
        (Metric.ball 0 r₀) Subset.rfl Metric.isOpen_ball
    have h0_mem : (0 : ℂ) ∈ q '' Metric.ball 0 r₀ := ⟨0, Metric.mem_ball_self hr₀_pos, by simp [q]⟩
    obtain ⟨ε, hε, hball_ε⟩ := Metric.mem_nhds_iff.mp (hq_open.mem_nhds h0_mem)
    refine ⟨1 / ε + 1, by positivity, fun W hW => ?_⟩
    have hW_ne : W ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hW)
    have hWinv_mem : W⁻¹ ∈ Metric.ball (0 : ℂ) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_inv]
      have hlt : 1 / ε < ‖W‖ := by linarith
      rw [inv_lt_comm₀ (norm_pos_iff.mpr hW_ne) hε]
      simpa [one_div] using hlt
    obtain ⟨ζ, hζ_ball, hqζ⟩ := hball_ε hWinv_mem
    have hζ_ne : ζ ≠ 0 := fun h0 => by
      subst h0; simp [q] at hqζ; exact hW_ne hqζ.symm
    refine ⟨ζ, ⟨Metric.ball_subset_ball (le_of_lt hr₀_lt_r₁) hζ_ball, hζ_ne⟩, ?_⟩
    have h1 : g ζ = (q ζ)⁻¹ := by
      dsimp [g, q]; field_simp [hζ_ne, hden_ne ζ hζ_ball]
    rw [h1, hqζ, inv_inv]
  -- Step B: Define globally `C¹` cutoff `η : ℂ → ℝ` with `η = 1` on `g(ball 0 r₁ \ {0})`, `η = 0` outside `g(ball 0 r₂ \ {0})`!
  let g_inv : ℂ → ℂ := Function.invFunOn g (Metric.ball 0 1 \ {0})
  let η : ℂ → ℝ := fun W =>
    if W ∈ g '' (Metric.ball 0 r₂ \ {0}) then s6Cutoff r₁ r₂ ‖g_inv W‖ else 0
  have hginv_g : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, g_inv (g ζ) = ζ := fun ζ hζ =>
    hinj.leftInvOn_invFunOn hζ
  have hη_g : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, η (g ζ) = s6Cutoff r₁ r₂ ‖ζ‖ := by
    intro ζ hζ
    dsimp [η]
    split_ifs with hmem
    · rw [hginv_g ζ hζ]
    · have hge : r₂ ≤ ‖ζ‖ := by
        by_contra hlt; push Not at hlt
        exact hmem ⟨ζ, ⟨mem_ball_zero_iff.mpr hlt, hζ.2⟩, rfl⟩
      simp [s6Cutoff, not_le.mpr (lt_of_lt_of_le hr₁₂ hge), hge]
  have hη_le1 : ∀ W : ℂ, η W ≤ 1 := fun W => by
    dsimp [η]; split_ifs
    · exact (s6Cutoff_bounds hr₁₂ _).2
    · exact zero_le_one
  have hη_eq1 : ∀ W ∈ g '' (Metric.ball 0 r₁ \ {0}), η W = 1 := by
    rintro _ ⟨ζ, ⟨hζ1, hζ0⟩, rfl⟩
    rw [hη_g ζ ⟨Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1)) hζ1, hζ0⟩]
    simp [s6Cutoff, le_of_lt (mem_ball_zero_iff.mp hζ1)]
  -- `g '' (closedBall 0 r₂ \ {0})` is closed in `ℂ`!
  have hclosed_img : IsClosed (g '' (Metric.closedBall 0 r₂ \ {0})) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u W hu hlim
    have hmem : ∀ n, ∃ ζ ∈ Metric.closedBall (0 : ℂ) r₂ \ {0}, g ζ = u n := fun n => hu n
    choose ζ hζ hu_eq using hmem
    obtain ⟨ζ_lim, hζ_cb, φ, hφ_mono, hζ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) r₂).tendsto_subseq (fun n => (hζ n).1)
    have hζ_ne0 : ζ_lim ≠ 0 := by
      intro h0; subst h0
      have hu_bdd : ∃ B : ℝ, ∀ k, ‖u (φ k)‖ ≤ B := by
        obtain ⟨B, hB⟩ := (hlim.comp hφ_mono.tendsto_atTop).norm.isBoundedUnder_le
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hB
        let S := Finset.range (N + 1)
        refine ⟨max B (S.sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ (fun k => ‖u (φ k)‖)), fun k => ?_⟩
        by_cases hk : N ≤ k
        · exact (hN k hk).trans (le_max_left _ _)
        · exact (Finset.le_sup' (f := fun j => ‖u (φ j)‖) (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
      rcases hu_bdd with ⟨B, hB⟩
      have hsmall : ∀ᶠ k in atTop, ‖ζ (φ k)‖ < 1 / (max B 0 + M_h + 1) := by
        have h1 := Metric.tendsto_atTop.mp hζ_lim (1 / (max B 0 + M_h + 1)) (by positivity)
        filter_upwards [Filter.eventually_ge_atTop h1.choose] with k hk
        simpa [dist_zero_right] using h1.choose_spec k hk
      obtain ⟨k, hk⟩ := hsmall.exists
      have hζ_pos : 0 < ‖ζ (φ k)‖ := norm_pos_iff.mpr (hζ (φ k)).2
      have hinv_gt : max B 0 + M_h + 1 < ‖(ζ (φ k))⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ (by positivity) hζ_pos]; simpa [one_div] using hk
      have htri := norm_sub_norm_le (ζ (φ k))⁻¹ (-h (ζ (φ k)))
      rw [sub_neg_eq_add, norm_neg] at htri
      have hle_B : ‖(ζ (φ k))⁻¹ + h (ζ (φ k))‖ ≤ B := by simpa [g, hu_eq (φ k)] using hB k
      have hh_le := hh_bd (ζ (φ k)) (hζ (φ k)).1
      linarith [le_max_left B 0]
    have hg_cont : ContinuousAt g ζ_lim :=
      (hg_diff.differentiableAt (hopen_punct.mem_nhds ⟨Metric.closedBall_subset_ball hr₂1 hζ_cb, hζ_ne0⟩)).continuousAt
    have hlim2 : Tendsto (fun k => u (φ k)) atTop (𝓝 (g ζ_lim)) := by
      refine (hg_cont.tendsto.comp hζ_lim).congr (fun k => hu_eq (φ k))
    have heq : g ζ_lim = W := tendsto_nhds_unique hlim2 (hlim.comp hφ_mono.tendsto_atTop)
    exact ⟨ζ_lim, ⟨hζ_cb, hζ_ne0⟩, heq⟩
  -- Compute explicit continuous `fderiv ℝ η W` everywhere on `ℂ`!
  set A_big : Set ℂ := {ζ : ℂ | r₁ / 2 < ‖ζ‖ ∧ ‖ζ‖ < (r₂ + 1) / 2}
  have hAbig_open : IsOpen A_big :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAbig_sub : A_big ⊆ Metric.ball (0 : ℂ) 1 \ {0} := fun ζ hζ =>
    ⟨mem_ball_zero_iff.mpr (lt_trans hζ.2 (by linarith)), norm_pos_iff.mp (lt_trans (half_pos hr₁0) hζ.1)⟩
  have hUann_open : IsOpen (g '' A_big) := hg_open_img A_big hAbig_open hAbig_sub
  have hginv_diff : DifferentiableOn ℂ g_inv (g '' A_big) := by
    have hbij : BijOn g A_big (g '' A_big) := ⟨mapsTo_image g A_big, hinj.mono hAbig_sub, surjOn_image g A_big⟩
    have hinv_A := (differentiableOn_invFunOn_of_bijOn hAbig_open hUann_open (hg_diff.mono hAbig_sub) hbij).1
    refine hinv_A.congr (fun W hW => ?_)
    rcases hW with ⟨ζ, hζ, rfl⟩
    rw [hginv_g ζ (hAbig_sub hζ), hbij.injOn.leftInvOn_invFunOn hζ]
  -- Define explicit radial Fréchet derivative `L_η W : ℂ →L[ℝ] ℝ`
  let L_η : ℂ → (ℂ →L[ℝ] ℝ) := fun W =>
    if W ∈ g '' A_big then
      (s6CutoffDeriv r₁ r₂ ‖g_inv W‖ * ‖g_inv W‖⁻¹) •
        (Complex.reCLM.comp ((star (g_inv W) * (deriv g (g_inv W))⁻¹) • (1 : ℂ →L[ℝ] ℂ)))
    else 0
  have hη_fderiv : ∀ W : ℂ, HasFDerivAt η (L_η W) W := by
    intro W
    by_cases hW1 : W ∈ g '' (Metric.ball 0 r₁ \ {0})
    · have hU1_open : IsOpen (g '' (Metric.ball 0 r₁ \ {0})) :=
        hg_open_img _ (Metric.isOpen_ball.sdiff isClosed_singleton)
          (diff_subset_diff_left (Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1))))
      have hev : η =ᶠ[𝓝 W] fun _ => (1 : ℝ) := Filter.eventually_of_mem (hU1_open.mem_nhds hW1) hη_eq1
      have hL0 : L_η W = 0 := by
        dsimp [L_η]; split_ifs with hA
        · rcases hW1 with ⟨ζ, ⟨hζ1, hζ0⟩, rfl⟩
          rw [hginv_g ζ ⟨Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1)) hζ1, hζ0⟩]
          have hd0 : s6CutoffDeriv r₁ r₂ ‖ζ‖ = 0 := by simp [s6CutoffDeriv, le_of_lt (mem_ball_zero_iff.mp hζ1)]
          rw [hd0, zero_mul, zero_smul]
        · rfl
      rw [hL0]; exact (hasFDerivAt_const (1 : ℝ) W).congr_of_eventuallyEq hev
    · by_cases hW2 : W ∉ g '' (Metric.closedBall 0 r₂ \ {0})
      · have hU2_open : IsOpen (g '' (Metric.closedBall 0 r₂ \ {0}))ᶜ := hclosed_img.isOpen_compl
        have hev : η =ᶠ[𝓝 W] fun _ => (0 : ℝ) := by
          filter_upwards [hU2_open.mem_nhds hW2] with U hU
          dsimp [η]; rw [if_neg fun hmem => hU (image_mono (diff_subset_diff_left Metric.ball_subset_closedBall) hmem)]
        have hL0 : L_η W = 0 := by
          dsimp [L_η]; split_ifs with hA
          · rcases hA with ⟨ζ, hζA, rfl⟩
            rw [hginv_g ζ (hAbig_sub hζA)]
            have hgt : r₂ < ‖ζ‖ := by
              by_contra hle; push Not at hle
              exact hW2 ⟨ζ, ⟨mem_closedBall_zero_iff.mpr hle, (hAbig_sub hζA).2⟩, rfl⟩
            have hd0 : s6CutoffDeriv r₁ r₂ ‖ζ‖ = 0 := by
              simp [s6CutoffDeriv, not_le.mpr (lt_trans hr₁₂ hgt), le_of_lt hgt]
            rw [hd0, zero_mul, zero_smul]
          · rfl
        rw [hL0]; exact (hasFDerivAt_const (0 : ℝ) W).congr_of_eventuallyEq hev
      · push Not at hW2
        rcases hW2 with ⟨ζ, ⟨hζcb, hζ0⟩, rfl⟩
        have hζ_ge : r₁ ≤ ‖ζ‖ := by
          by_contra hlt; push Not at hlt; exact hW1 ⟨ζ, ⟨mem_ball_zero_iff.mpr hlt, hζ0⟩, rfl⟩
        have hζA : ζ ∈ A_big := ⟨by linarith [hr₁0], lt_of_le_of_lt (mem_closedBall_zero_iff.mp hζcb) (by linarith)⟩
        have hgζ_A : g ζ ∈ g '' A_big := mem_image_of_mem g hζA
        have hev : η =ᶠ[𝓝 (g ζ)] fun U => s6Cutoff r₁ r₂ ‖g_inv U‖ := by
          filter_upwards [hUann_open.mem_nhds hgζ_A] with U hU
          rcases hU with ⟨z, hzA, rfl⟩
          rw [hη_g z (hAbig_sub hzA), hginv_g z (hAbig_sub hzA)]
        have hginv_at : HasDerivAt g_inv (deriv g ζ)⁻¹ (g ζ) := by
          have hg_at : HasDerivAt g (deriv g ζ) ζ :=
            (hg_diff.differentiableAt (hopen_punct.mem_nhds (hAbig_sub hζA))).hasDerivAt
          have hgi_at : HasDerivAt g_inv (deriv g_inv (g ζ)) (g ζ) :=
            (hginv_diff.differentiableAt (hUann_open.mem_nhds hgζ_A)).hasDerivAt
          have hcomp := hgi_at.comp ζ hg_at
          have hid : HasDerivAt (g_inv ∘ g) 1 ζ :=
            (hasDerivAt_id ζ).congr_of_eventuallyEq
              (Filter.eventually_of_mem (hAbig_open.mem_nhds hζA) (fun z hz => hginv_g z (hAbig_sub hz)))
          have hmul : deriv g_inv (g ζ) * deriv g ζ = 1 := hcomp.unique hid
          have heq : deriv g_inv (g ζ) = (deriv g ζ)⁻¹ :=
            eq_inv_of_mul_eq_one_left hmul
          rwa [heq] at hgi_at
        have hnorm_fd : HasFDerivAt (fun z : ℂ => ‖z‖)
            ((‖ζ‖⁻¹ : ℝ) • (Complex.reCLM.comp ((star ζ) • (1 : ℂ →L[ℝ] ℂ)))) (g_inv (g ζ)) := by
          rw [hginv_g ζ (hAbig_sub hζA)]
          exact s6_hasFDerivAt_norm_complex hζ0
        have hcut_fd : HasFDerivAt (fun U : ℂ => s6Cutoff r₁ r₂ ‖g_inv U‖)
            ((s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) •
              (Complex.reCLM.comp ((star ζ * (deriv g ζ)⁻¹) • (1 : ℂ →L[ℝ] ℂ)))) (g ζ) := by
          have hgn := hnorm_fd.comp (g ζ) (hginv_at.hasFDerivAt.restrictScalars ℝ)
          have hcut_at : HasFDerivAt (s6Cutoff r₁ r₂)
              (ContinuousLinearMap.toSpanSingleton ℝ (s6CutoffDeriv r₁ r₂ ‖ζ‖)) ‖g_inv (g ζ)‖ := by
            rw [hginv_g ζ (hAbig_sub hζA)]
            exact (s6Cutoff_hasDerivAt hr₁₂ ‖ζ‖).hasFDerivAt
          have h1 := hcut_at.comp (g ζ) hgn
          refine h1.congr_fderiv ?_
          ext v
          change (‖ζ‖⁻¹ * (star ζ * (v * (deriv g ζ)⁻¹)).re) * s6CutoffDeriv r₁ r₂ ‖ζ‖ =
              (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) * (star ζ * (deriv g ζ)⁻¹ * v).re
          rw [mul_comm v (deriv g ζ)⁻¹, ← mul_assoc (star ζ)]; ring
        have hL_eq : L_η (g ζ) = (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) •
            (Complex.reCLM.comp ((star ζ * (deriv g ζ)⁻¹) • (1 : ℂ →L[ℝ] ℂ))) := by
          dsimp [L_η]; rw [if_pos hgζ_A, hginv_g ζ (hAbig_sub hζA)]
        rw [hL_eq]
        exact hcut_fd.congr_of_eventuallyEq hev
  -- Step C: Apply 2D FTC on big square `Q = [-M, M]²`!
  set M : ℝ := max (M₀ + 1) (1 / r₁ + M_h + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_gt_M₀ : M₀ < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set Q : Set ℂ := Set.Icc (-M) M ×ℂ Set.Icc (-M) M
  have hbdry_1 : ∀ W : ℂ, M ≤ ‖W‖ → η W = 1 := fun W hW => hη_eq1 W (hExt W (le_trans (le_of_lt hM_gt_M₀) hW))
  have hL_cont : Continuous (fun W : ℂ => L_η W W) := by
    have h1 : ContinuousOn (fun W : ℂ => L_η W W) (g '' A_big) := by
      have hgi_c : ContinuousOn g_inv (g '' A_big) := hginv_diff.continuousOn
      have hgd_c : ContinuousOn (fun W => (deriv g (g_inv W))⁻¹) (g '' A_big) := by
        refine ((hg_diff.deriv hopen_punct).continuousOn.comp hgi_c (fun W hW => by
          rcases hW with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]; exact hAbig_sub hζ)).inv₀ (fun W hW => by
          rcases hW with ⟨ζ, hζ, rfl⟩; change deriv g (g_inv (g ζ)) ≠ 0; rw [hginv_g ζ (hAbig_sub hζ)]; exact hg_deriv_ne ζ (hAbig_sub hζ))
      refine ContinuousOn.congr (f := fun W =>
        (s6CutoffDeriv r₁ r₂ ‖g_inv W‖ * ‖g_inv W‖⁻¹) * (star (g_inv W) * (deriv g (g_inv W))⁻¹ * W).re) ?_
        (fun W hW => by dsimp [L_η]; rw [if_pos hW]; simp [smul_eq_mul])
      refine (((s6CutoffDeriv_continuous hr₁₂).continuousOn.comp hgi_c.norm (mapsTo_univ _ _)).mul
        (hgi_c.norm.inv₀ fun W hW => by
          rcases hW with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]
          exact norm_ne_zero_iff.mpr (hAbig_sub hζ).2)).mul
        (Complex.continuous_re.continuousOn.comp
          (((Complex.continuous_conj.continuousOn.comp hgi_c (mapsTo_univ _ _)).mul hgd_c).mul continuousOn_id)
          (mapsTo_univ _ _))
    rw [continuous_iff_continuousAt]
    intro W
    by_cases hWA : W ∈ g '' A_big
    · exact h1.continuousAt (hUann_open.mem_nhds hWA)
    · have hzero_nhds : (fun U => L_η U U) =ᶠ[𝓝 W] fun _ => (0 : ℝ) := by
        by_cases hW1 : W ∈ g '' (Metric.ball 0 r₁ \ {0})
        · have hU1 : IsOpen (g '' (Metric.ball 0 r₁ \ {0})) :=
            hg_open_img _ (Metric.isOpen_ball.sdiff isClosed_singleton)
              (diff_subset_diff_left (Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1))))
          filter_upwards [hU1.mem_nhds hW1] with U ⟨ζ, ⟨hζ1, hζ0⟩, hUeq⟩
          subst hUeq; dsimp [L_η]
          split_ifs with hA
          · rw [hginv_g ζ ⟨Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1)) hζ1, hζ0⟩]
            simp [s6CutoffDeriv, le_of_lt (mem_ball_zero_iff.mp hζ1)]
          · simp
        · have hW2 : W ∉ g '' (Metric.closedBall 0 r₂ \ {0}) := by
            rintro ⟨ζ, ⟨hζcb, hζ0⟩, rfl⟩
            have hge : r₁ ≤ ‖ζ‖ := by
              by_contra hlt; push Not at hlt; exact hW1 ⟨ζ, ⟨mem_ball_zero_iff.mpr hlt, hζ0⟩, rfl⟩
            exact hWA ⟨ζ, ⟨by linarith [hr₁0], lt_of_le_of_lt (mem_closedBall_zero_iff.mp hζcb) (by linarith)⟩, rfl⟩
          filter_upwards [hclosed_img.isOpen_compl.mem_nhds hW2] with U hU
          dsimp [L_η]; split_ifs with hA
          · rcases hA with ⟨ζ, hζA, rfl⟩
            rw [hginv_g ζ (hAbig_sub hζA)]
            have hgt : r₂ < ‖ζ‖ := by
              by_contra hle; push Not at hle
              exact hU ⟨ζ, ⟨mem_closedBall_zero_iff.mpr hle, (hAbig_sub hζA).2⟩, rfl⟩
            simp [s6CutoffDeriv, not_le.mpr (lt_trans hr₁₂ hgt), le_of_lt hgt]
          · simp
      exact continuousAt_const.congr hzero_nhds.symm
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun W => (hη_fderiv W).continuousAt
  have hint_Q : IntegrableOn (fun W : ℂ => 2 * η W + L_η W W) Q volume :=
    ((continuous_const.mul hη_cont).add hL_cont).continuousOn.integrableOn_compact
      (isCompact_Icc.reProdIm isCompact_Icc)
  have hQ_eval : ∫ W in Q, (2 * η W + L_η W W) = 8 * M ^ 2 := by
    have hsplit_fn : (fun W : ℂ => 2 * η W + L_η W W) =
        (fun W => (η W + W.re * L_η W 1) + (η W + W.im * L_η W Complex.I)) := by
      ext W
      have hdecomp : W = W.re • (1 : ℂ) + W.im • Complex.I := by
        simp [Complex.real_smul, Complex.re_add_im]
      have hLW : L_η W W = W.re * L_η W 1 + W.im * L_η W Complex.I := by
        conv_lhs => arg 2; rw [hdecomp]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith
    have hcont_x : Continuous (fun W : ℂ => η W + W.re * L_η W 1) := by
      have hL1 : Continuous (fun W : ℂ => L_η W 1) := by
        -- Same piecewise continuity argument as `hL_cont` for evaluation at fixed vector `1`!
        rw [continuous_iff_continuousAt]
        intro W
        by_cases hWA : W ∈ g '' A_big
        · have hgi_c : ContinuousOn g_inv (g '' A_big) := hginv_diff.continuousOn
          have hgd_c : ContinuousOn (fun U => (deriv g (g_inv U))⁻¹) (g '' A_big) :=
            ((hg_diff.deriv hopen_punct).continuousOn.comp hgi_c (fun U hU => by
              rcases hU with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]; exact hAbig_sub hζ)).inv₀ (fun U hU => by
              rcases hU with ⟨ζ, hζ, rfl⟩; change deriv g (g_inv (g ζ)) ≠ 0; rw [hginv_g ζ (hAbig_sub hζ)]; exact hg_deriv_ne ζ (hAbig_sub hζ))
          have hco : ContinuousOn (fun U => L_η U 1) (g '' A_big) :=
            ContinuousOn.congr (f := fun U =>
              (s6CutoffDeriv r₁ r₂ ‖g_inv U‖ * ‖g_inv U‖⁻¹) * (star (g_inv U) * (deriv g (g_inv U))⁻¹).re)
              ((((s6CutoffDeriv_continuous hr₁₂).continuousOn.comp hgi_c.norm (mapsTo_univ _ _)).mul
                (hgi_c.norm.inv₀ fun U hU => by
                  rcases hU with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]; exact norm_ne_zero_iff.mpr (hAbig_sub hζ).2)).mul
                (Complex.continuous_re.continuousOn.comp
                  ((Complex.continuous_conj.continuousOn.comp hgi_c (mapsTo_univ _ _)).mul hgd_c) (mapsTo_univ _ _)))
              (fun U hU => by dsimp [L_η]; rw [if_pos hU]; simp [smul_eq_mul])
          exact hco.continuousAt (hUann_open.mem_nhds hWA)
        · have hzero : (fun U => L_η U 1) =ᶠ[𝓝 W] fun _ => (0 : ℝ) := by
            by_cases hW1 : W ∈ g '' (Metric.ball 0 r₁ \ {0})
            · filter_upwards [(hg_open_img _ (Metric.isOpen_ball.sdiff isClosed_singleton)
                (diff_subset_diff_left (Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1))))).mem_nhds hW1] with U ⟨ζ, ⟨hζ1, hζ0⟩, hUeq⟩
              subst hUeq; dsimp [L_η]; split_ifs with hA
              · rw [hginv_g ζ ⟨Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1)) hζ1, hζ0⟩]
                simp [s6CutoffDeriv, le_of_lt (mem_ball_zero_iff.mp hζ1)]
              · simp
            · have hW2 : W ∉ g '' (Metric.closedBall 0 r₂ \ {0}) := by
                rintro ⟨ζ, ⟨hζcb, hζ0⟩, rfl⟩
                have hge : r₁ ≤ ‖ζ‖ := by
                  by_contra hlt; push Not at hlt; exact hW1 ⟨ζ, ⟨mem_ball_zero_iff.mpr hlt, hζ0⟩, rfl⟩
                exact hWA ⟨ζ, ⟨by linarith [hr₁0], lt_of_le_of_lt (mem_closedBall_zero_iff.mp hζcb) (by linarith)⟩, rfl⟩
              filter_upwards [hclosed_img.isOpen_compl.mem_nhds hW2] with U hU
              dsimp [L_η]; split_ifs with hA
              · rcases hA with ⟨ζ, hζA, rfl⟩
                rw [hginv_g ζ (hAbig_sub hζA)]
                have hgt : r₂ < ‖ζ‖ := by
                  by_contra hle; push Not at hle
                  exact hU ⟨ζ, ⟨mem_closedBall_zero_iff.mpr hle, (hAbig_sub hζA).2⟩, rfl⟩
                simp [s6CutoffDeriv, not_le.mpr (lt_trans hr₁₂ hgt), le_of_lt hgt]
              · simp
          exact continuousAt_const.congr hzero.symm
      exact hη_cont.add (Complex.continuous_re.mul hL1)
    have hcont_y : Continuous (fun W : ℂ => η W + W.im * L_η W Complex.I) := by
      have hLI : Continuous (fun W : ℂ => L_η W Complex.I) := by
        rw [continuous_iff_continuousAt]
        intro W
        by_cases hWA : W ∈ g '' A_big
        · have hgi_c : ContinuousOn g_inv (g '' A_big) := hginv_diff.continuousOn
          have hgd_c : ContinuousOn (fun U => (deriv g (g_inv U))⁻¹) (g '' A_big) :=
            ((hg_diff.deriv hopen_punct).continuousOn.comp hgi_c (fun U hU => by
              rcases hU with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]; exact hAbig_sub hζ)).inv₀ (fun U hU => by
              rcases hU with ⟨ζ, hζ, rfl⟩; change deriv g (g_inv (g ζ)) ≠ 0; rw [hginv_g ζ (hAbig_sub hζ)]; exact hg_deriv_ne ζ (hAbig_sub hζ))
          have hco : ContinuousOn (fun U => L_η U Complex.I) (g '' A_big) :=
            ContinuousOn.congr (f := fun U =>
              (s6CutoffDeriv r₁ r₂ ‖g_inv U‖ * ‖g_inv U‖⁻¹) * (star (g_inv U) * (deriv g (g_inv U))⁻¹ * Complex.I).re)
              ((((s6CutoffDeriv_continuous hr₁₂).continuousOn.comp hgi_c.norm (mapsTo_univ _ _)).mul
                (hgi_c.norm.inv₀ fun U hU => by
                  rcases hU with ⟨ζ, hζ, rfl⟩; rw [hginv_g ζ (hAbig_sub hζ)]; exact norm_ne_zero_iff.mpr (hAbig_sub hζ).2)).mul
                (Complex.continuous_re.continuousOn.comp
                  (((Complex.continuous_conj.continuousOn.comp hgi_c (mapsTo_univ _ _)).mul hgd_c).mul continuousOn_const)
                  (mapsTo_univ _ _)))
              (fun U hU => by dsimp [L_η]; rw [if_pos hU]; simp [smul_eq_mul])
          exact hco.continuousAt (hUann_open.mem_nhds hWA)
        · have hzero : (fun U => L_η U Complex.I) =ᶠ[𝓝 W] fun _ => (0 : ℝ) := by
            by_cases hW1 : W ∈ g '' (Metric.ball 0 r₁ \ {0})
            · filter_upwards [(hg_open_img _ (Metric.isOpen_ball.sdiff isClosed_singleton)
                (diff_subset_diff_left (Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1))))).mem_nhds hW1] with U ⟨ζ, ⟨hζ1, hζ0⟩, hUeq⟩
              subst hUeq; dsimp [L_η]; split_ifs with hA
              · rw [hginv_g ζ ⟨Metric.ball_subset_ball (le_of_lt (lt_trans hr₁₂ hr₂1)) hζ1, hζ0⟩]
                simp [s6CutoffDeriv, le_of_lt (mem_ball_zero_iff.mp hζ1)]
              · simp
            · have hW2 : W ∉ g '' (Metric.closedBall 0 r₂ \ {0}) := by
                rintro ⟨ζ, ⟨hζcb, hζ0⟩, rfl⟩
                have hge : r₁ ≤ ‖ζ‖ := by
                  by_contra hlt; push Not at hlt; exact hW1 ⟨ζ, ⟨mem_ball_zero_iff.mpr hlt, hζ0⟩, rfl⟩
                exact hWA ⟨ζ, ⟨by linarith [hr₁0], lt_of_le_of_lt (mem_closedBall_zero_iff.mp hζcb) (by linarith)⟩, rfl⟩
              filter_upwards [hclosed_img.isOpen_compl.mem_nhds hW2] with U hU
              dsimp [L_η]; split_ifs with hA
              · rcases hA with ⟨ζ, hζA, rfl⟩
                rw [hginv_g ζ (hAbig_sub hζA)]
                have hgt : r₂ < ‖ζ‖ := by
                  by_contra hle; push Not at hle
                  exact hU ⟨ζ, ⟨mem_closedBall_zero_iff.mpr hle, (hAbig_sub hζA).2⟩, rfl⟩
                simp [s6CutoffDeriv, not_le.mpr (lt_trans hr₁₂ hgt), le_of_lt hgt]
              · simp
          exact continuousAt_const.congr hzero.symm
      exact hη_cont.add (Complex.continuous_im.mul hLI)
    have hint_x : IntegrableOn (fun W : ℂ => η W + W.re * L_η W 1) Q volume :=
      hcont_x.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
    have hint_y : IntegrableOn (fun W : ℂ => η W + W.im * L_η W Complex.I) Q volume :=
      hcont_y.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
    rw [hsplit_fn, MeasureTheory.integral_add hint_x hint_y]
    have hIx : ∫ W in Q, (η W + W.re * L_η W 1) = 4 * M ^ 2 := by
      rw [s6_integral_square_swap (-M) M (-M) M (by linarith) (by linarith) _ hint_x]
      have hinner : ∀ y : ℝ, ∫ x in (-M)..M,
          (η ((x : ℂ) + (y : ℂ) * Complex.I) + ((x : ℂ) + (y : ℂ) * Complex.I).re *
            L_η ((x : ℂ) + (y : ℂ) * Complex.I) 1) = 2 * M := fun y => by
        have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t * η ((t : ℂ) + (y : ℂ) * Complex.I))
            (η ((x : ℂ) + (y : ℂ) * Complex.I) + ((x : ℂ) + (y : ℂ) * Complex.I).re *
              L_η ((x : ℂ) + (y : ℂ) * Complex.I) 1) x := fun x => by
          have hpath : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * Complex.I) 1 x := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
          have hηx : HasDerivAt (fun t : ℝ => η ((t : ℂ) + (y : ℂ) * Complex.I))
              (L_η ((x : ℂ) + (y : ℂ) * Complex.I) 1) x :=
            (hη_fderiv _).comp_hasDerivAt x hpath
          have hprod := (hasDerivAt_id' x).fun_mul hηx
          simpa [one_mul] using hprod
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
          ((hcont_x.comp (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable _ _)]
        have h1 : η ((M : ℂ) + (y : ℂ) * Complex.I) = 1 :=
          hbdry_1 _ (le_trans (by simp [abs_of_pos hM_pos]) (Complex.abs_re_le_norm _))
        have h2 : η (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I) = 1 :=
          hbdry_1 _ (le_trans (by simp [abs_of_pos hM_pos]) (Complex.abs_re_le_norm _))
        rw [h1, h2]; ring
      simp_rw [hinner]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hIy : ∫ W in Q, (η W + W.im * L_η W Complex.I) = 4 * M ^ 2 := by
      rw [s6_integral_square_eq_iterated (-M) M (-M) M (by linarith) (by linarith) _ hint_y]
      have hinner : ∀ x : ℝ, ∫ y in (-M)..M,
          (η ((x : ℂ) + (y : ℂ) * Complex.I) + ((x : ℂ) + (y : ℂ) * Complex.I).im *
            L_η ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I) = 2 * M := fun x => by
        have hd : ∀ y : ℝ, HasDerivAt (fun t : ℝ => t * η ((x : ℂ) + (t : ℂ) * Complex.I))
            (η ((x : ℂ) + (y : ℂ) * Complex.I) + ((x : ℂ) + (y : ℂ) * Complex.I).im *
              L_η ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I) y := fun y => by
          have hpath : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
          have hηy : HasDerivAt (fun t : ℝ => η ((x : ℂ) + (t : ℂ) * Complex.I))
              (L_η ((x : ℂ) + (y : ℂ) * Complex.I) Complex.I) y :=
            (hη_fderiv _).comp_hasDerivAt y hpath
          have hprod := (hasDerivAt_id' y).fun_mul hηy
          simpa [one_mul] using hprod
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
          ((hcont_y.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable _ _)]
        have h1 : η ((x : ℂ) + (M : ℂ) * Complex.I) = 1 :=
          hbdry_1 _ (le_trans (by simp [abs_of_pos hM_pos]) (Complex.abs_im_le_norm _))
        have h2 : η ((x : ℂ) + ((-M : ℝ) : ℂ) * Complex.I) = 1 :=
          hbdry_1 _ (le_trans (by simp [abs_of_pos hM_pos]) (Complex.abs_im_le_norm _))
        rw [h1, h2]; ring
      simp_rw [hinner]; rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    linarith
  have hQ_const : ∫ _ in Q, (2 : ℝ) = 8 * M ^ 2 := by
    rw [s6_integral_square_eq_iterated (-M) M (-M) M (by linarith) (by linarith) _
      (continuousOn_const.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc))]
    simp [intervalIntegral.integral_const]; ring
  have hL_nonneg : 0 ≤ ∫ W in Q, L_η W W := by
    have h1 : ∫ W in Q, (2 * (1 - η W)) = ∫ W in Q, L_η W W := by
      have hint1 : IntegrableOn (fun W : ℂ => 2 * η W) Q volume :=
        (continuous_const.mul hη_cont).continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
      have hint2 : IntegrableOn (fun W : ℂ => L_η W W) Q volume :=
        hL_cont.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
      have hintc : IntegrableOn (fun _ : ℂ => (2 : ℝ)) Q volume :=
        (continuousOn_const (c := (2 : ℝ))).integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
      rw [MeasureTheory.integral_add hint1 hint2] at hQ_eval
      have hsub : ∫ W in Q, (2 * (1 - η W)) = (∫ _ in Q, (2 : ℝ)) - ∫ W in Q, (2 * η W) := by
        rw [← MeasureTheory.integral_sub hintc hint1]
        refine MeasureTheory.setIntegral_congr_fun (isClosed_Icc.reProdIm isClosed_Icc).measurableSet (fun W _ => by ring)
      linarith
    rw [← h1]
    exact MeasureTheory.setIntegral_nonneg (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
      (fun W _ => by linarith [hη_le1 W])
  -- Step D: Restrict `∫_Q L_η W W` to `g '' A(r₁, r₂)`, pull back to `A(r₁, r₂)`, and integrate in polar coordinates!
  set A : Set ℂ := {ζ : ℂ | r₁ < ‖ζ‖ ∧ ‖ζ‖ < r₂}
  have hA_open : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub_Abig : A ⊆ A_big := fun ζ hζ => ⟨by linarith [hζ.1, hr₁0], by linarith [hζ.2, hr₂1]⟩
  have hA_sub_punct : A ⊆ Metric.ball (0 : ℂ) 1 \ {0} := hA_sub_Abig.trans hAbig_sub
  have hgA_sub_Q : g '' A ⊆ Q := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hζ_cb : ζ ∈ Metric.closedBall (0 : ℂ) r₂ := mem_closedBall_zero_iff.mpr (le_of_lt hζ.2)
    have hgn : ‖g ζ‖ < M := by
      calc ‖g ζ‖ = ‖ζ⁻¹ + h ζ‖ := rfl
        _ ≤ ‖ζ⁻¹‖ + ‖h ζ‖ := norm_add_le _ _
        _ = ‖ζ‖⁻¹ + ‖h ζ‖ := by rw [norm_inv]
        _ ≤ r₁⁻¹ + M_h := add_le_add ((inv_le_inv₀ (lt_trans hr₁0 hζ.1) hr₁0).mpr (le_of_lt hζ.1)) (hh_bd ζ hζ_cb)
        _ < M := by dsimp [M]; rw [one_div]; linarith [le_max_right (M₀ + 1) (r₁⁻¹ + M_h + 1)]
    exact ⟨⟨by linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) (le_of_lt hgn))).1],
            by linarith [(abs_le.mp (le_trans (Complex.abs_re_le_norm _) (le_of_lt hgn))).2]⟩,
           ⟨by linarith [(abs_le.mp (le_trans (Complex.abs_im_le_norm _) (le_of_lt hgn))).1],
            by linarith [(abs_le.mp (le_trans (Complex.abs_im_le_norm _) (le_of_lt hgn))).2]⟩⟩
  have hL_eq_gA : ∫ W in Q, L_η W W = ∫ W in g '' A, L_η W W := by
    have hzero : ∀ W ∈ Q \ (g '' A), L_η W W = 0 := by
      rintro W ⟨_, hnotA⟩
      dsimp [L_η]; split_ifs with hAb
      · rcases hAb with ⟨ζ, hζAb, rfl⟩
        rw [hginv_g ζ (hAbig_sub hζAb)]
        have hnot : ¬ (r₁ < ‖ζ‖ ∧ ‖ζ‖ < r₂) := fun h => hnotA ⟨ζ, h, rfl⟩
        have hd0 : s6CutoffDeriv r₁ r₂ ‖ζ‖ = 0 := by
          by_cases h1 : ‖ζ‖ ≤ r₁
          · simp [s6CutoffDeriv, h1]
          · have h2 : r₂ ≤ ‖ζ‖ := not_lt.mp (fun hlt => hnot ⟨not_le.mp h1, hlt⟩)
            simp [s6CutoffDeriv, h1, h2]
        rw [hd0, zero_mul, zero_smul, ContinuousLinearMap.zero_apply]
      · rfl
    have hgA_meas : MeasurableSet (g '' A) := (hg_open_img A hA_open hA_sub_punct).measurableSet
    have hQ_meas : MeasurableSet Q := (isClosed_Icc.reProdIm isClosed_Icc).measurableSet
    have hint_Q' : IntegrableOn (fun W => L_η W W) Q volume :=
      hL_cont.continuousOn.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
    have h1 := MeasureTheory.setIntegral_union (s := g '' A) (t := Q \ (g '' A))
      disjoint_sdiff_self_right (hQ_meas.diff hgA_meas)
      (hint_Q'.mono_set hgA_sub_Q) (hint_Q'.mono_set diff_subset)
    rw [union_diff_cancel hgA_sub_Q] at h1
    have h2 : ∫ W in Q \ (g '' A), L_η W W = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero hzero
    linarith
  rw [hL_eq_gA, s6_integral_image_holomorphic hA_open (hg_diff.mono hA_sub_punct) (hinj.mono hA_sub_punct)] at hL_nonneg
  -- Simplify integrand on `A`: `‖g' ζ‖² * L_η (g ζ) (g ζ) = (s6CutoffDeriv r₁ r₂ ‖ζ‖ / ‖ζ‖) * Re (star (g ζ) * ζ * deriv g ζ)`!
  have hrew_A : (∫ ζ in A, ‖deriv g ζ‖ ^ 2 * L_η (g ζ) (g ζ)) =
      ∫ ζ in A, (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) * (star (g ζ) * ζ * deriv g ζ).re := by
    refine MeasureTheory.setIntegral_congr_fun hA_open.measurableSet (fun ζ hζ => ?_)
    have hgζ_Ab : g ζ ∈ g '' A_big := mem_image_of_mem g (hA_sub_Abig hζ)
    dsimp [L_η]
    rw [if_pos hgζ_Ab, hginv_g ζ (hA_sub_punct hζ)]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, Complex.reCLM_apply,
      ContinuousLinearMap.one_apply, smul_eq_mul]
    have hgd_ne : deriv g ζ ≠ 0 := hg_deriv_ne ζ (hA_sub_punct hζ)
    have hnorm_sq : ((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) * (deriv g ζ)⁻¹ = star (deriv g ζ) := by
      have h1 : star (deriv g ζ) * deriv g ζ = ((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [← h1, mul_assoc, mul_inv_cancel₀ hgd_ne, mul_one]
    have hre_eq : ‖deriv g ζ‖ ^ 2 * (star ζ * (deriv g ζ)⁻¹ * g ζ).re = (star (g ζ) * ζ * deriv g ζ).re := by
      have h1 : (((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) * (star ζ * (deriv g ζ)⁻¹ * g ζ)).re =
          ‖deriv g ζ‖ ^ 2 * (star ζ * (deriv g ζ)⁻¹ * g ζ).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [← h1]
      have h2 : ((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) * (star ζ * (deriv g ζ)⁻¹ * g ζ) =
          star (star (g ζ) * ζ * deriv g ζ) := by
        calc ((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) * (star ζ * (deriv g ζ)⁻¹ * g ζ)
            = star ζ * (((‖deriv g ζ‖ ^ 2 : ℝ) : ℂ) * (deriv g ζ)⁻¹) * g ζ := by ring
          _ = star ζ * star (deriv g ζ) * g ζ := by rw [hnorm_sq]
          _ = star (star (g ζ) * ζ * deriv g ζ) := by simp [star_mul']; ring
      rw [h2, Complex.star_def, Complex.conj_re]
    calc ‖deriv g ζ‖ ^ 2 * (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹ * (star ζ * (deriv g ζ)⁻¹ * g ζ).re)
        = (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) * (‖deriv g ζ‖ ^ 2 * (star ζ * (deriv g ζ)⁻¹ * g ζ).re) := by ring
      _ = (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) * (star (g ζ) * ζ * deriv g ζ).re := by rw [hre_eq]
  rw [hrew_A] at hL_nonneg
  have hA_cont : ContinuousOn (fun ζ : ℂ => (s6CutoffDeriv r₁ r₂ ‖ζ‖ * ‖ζ‖⁻¹) * (star (g ζ) * ζ * deriv g ζ).re)
      {ζ : ℂ | r₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r₂} := by
    have hsub : {ζ : ℂ | r₁ ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r₂} ⊆ Metric.ball (0 : ℂ) 1 \ {0} := fun ζ hζ =>
      ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt hζ.2 hr₂1), norm_pos_iff.mp (lt_of_lt_of_le hr₁0 hζ.1)⟩
    refine (((s6CutoffDeriv_continuous hr₁₂).continuousOn.comp continuous_norm.continuousOn (mapsTo_univ _ _)).mul
      (continuous_norm.continuousOn.inv₀ fun ζ hζ => norm_ne_zero_iff.mpr (hsub hζ).2)).mul
      (Complex.continuous_re.continuousOn.comp
        (((Complex.continuous_conj.continuousOn.comp (hg_diff.continuousOn.mono hsub) (mapsTo_univ _ _)).mul
          continuousOn_id).mul ((hg_diff.deriv hopen_punct).continuousOn.mono hsub)) (mapsTo_univ _ _))
  rw [s6_integral_annulus_polar hr₁0 hr₁₂ _ hA_cont] at hL_nonneg
  -- Step E: Evaluate the inner `θ`-integral for each `ρ ∈ [r₁, r₂]`!
  have hinner_ge : ∀ ρ ∈ Icc r₁ r₂,
      2 * Real.pi * (-ρ⁻¹ ^ 2 + ‖deriv h 0‖ ^ 2 * ρ ^ 2) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁0 hρ.1
    have hρ1 : ρ < 1 := lt_of_le_of_lt hρ.2 hr₂1
    have hh'_diff : DifferentiableOn ℂ (deriv h) (Metric.ball 0 1) := hh.deriv Metric.isOpen_ball
    have hg_deriv : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, deriv g ζ = -(ζ ^ 2)⁻¹ + deriv h ζ := by
      intro ζ hζ
      have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-(ζ ^ 2)⁻¹) ζ := hasDerivAt_inv hζ.2
      have h2 : HasDerivAt h (deriv h ζ) ζ := (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hζ.1)).hasDerivAt
      exact (h1.add h2).deriv
    have hcross1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
          (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re) = 0 := by
      -- Notice `star ((ρ e^{iθ})⁻¹) * (ρ e^{iθ}) * h'(ρ e^{iθ}) = e^{2 i θ} h'(ρ e^{iθ}) = (1 / (i ρ²)) * z h'(z) * dz/dθ`!
      have hci : (∮ z in C(0, ρ), z * deriv h z) = 0 := by
        have hdiff_cl : DiffContOnCl ℂ (fun z => z * deriv h z) (Metric.ball 0 ρ) :=
          ⟨(differentiableOn_id.mul hh'_diff).mono (Metric.ball_subset_ball hρ1.le),
           (differentiableOn_id.mul hh'_diff).continuousOn.mono
             (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hρ1))⟩
        exact hdiff_cl.circleIntegral_eq_zero hρ0.le
      have hci_eq : (∮ z in C(0, ρ), z * deriv h z) =
          Complex.I * (ρ : ℂ) ^ 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
              (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
        simp only [circleIntegral, deriv_circleMap, circleMap, zero_add, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun θ _ => ?_)
        have hstar_inv : star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) =
            (ρ : ℂ)⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [mul_inv, star_mul', Complex.star_def, map_inv₀, map_inv₀, Complex.conj_ofReal,
            ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
            Complex.exp_neg, inv_inv, mul_comm]
        rw [hstar_inv]
        have hrc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)
        field_simp [hrc]
      rw [hci_eq] at hci
      have hcoeff_ne : Complex.I * (ρ : ℂ) ^ 2 ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)))
      have hint0 := (mul_eq_zero.mp hci).resolve_left hcoeff_ne
      have hz_c : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hz_m : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ0), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
      have hcont_c : Continuous (fun θ : ℝ =>
          star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
            (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
        (Complex.continuous_conj.comp (hz_c.inv₀ fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0))
          (Complex.exp_ne_zero _))).mul (hz_c.mul (hh'_diff.continuousOn.comp_continuous hz_c hz_m))
      have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (hcont_c.intervalIntegrable 0 (2 * Real.pi))
      change ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.reCLM _ = 0
      rw [hre, hint0]; simp
    have hcross2 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)).re) = 0 := by
      have hci : (∮ z in C(0, ρ), h z) = 0 := by
        have hdiff_cl : DiffContOnCl ℂ h (Metric.ball 0 ρ) :=
          ⟨hh.mono (Metric.ball_subset_ball hρ1.le),
           hh.continuousOn.mono (closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hρ1))⟩
        exact hdiff_cl.circleIntegral_eq_zero hρ0.le
      have hci_eq : (∮ z in C(0, ρ), h z) =
          Complex.I * (ρ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
        simp only [circleIntegral, deriv_circleMap, circleMap, zero_add, smul_eq_mul]
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun θ _ => by ring)
      rw [hci_eq] at hci
      have hcoeff_ne : Complex.I * (ρ : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0))
      have hint0 := (mul_eq_zero.mp hci).resolve_left hcoeff_ne
      have hz_c : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
        continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
      have hz_m : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ0), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
      have hcont_c : Continuous (fun θ : ℝ =>
          Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).mul
          (hh.continuousOn.comp_continuous hz_c hz_m)
      have hre0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) = 0 := by
        have hre := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (hcont_c.intervalIntegrable 0 (2 * Real.pi))
        change ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.reCLM _ = 0
        rw [hre, hint0]; simp
      have hrew_pt : ∀ θ : ℝ,
          (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)).re =
          -ρ⁻¹ * (Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := fun θ => by
        have hexp_conj : starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
          rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
        have h1 : star (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)) =
            ((-ρ⁻¹ : ℝ) : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
          rw [star_mul', star_star, star_neg, mul_inv, star_mul', Complex.star_def, map_inv₀, map_inv₀,
            Complex.conj_ofReal, hexp_conj, inv_inv]
          push_cast; ring
        rw [← Complex.conj_re, ← Complex.star_def, h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp_rw [hrew_pt]; rw [intervalIntegral.integral_const_mul, hre0, mul_zero]
    have hz_c : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hz_m : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hρ0), Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ1
    have hsplit : ∀ θ : ℝ,
        (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re =
        (-(ρ⁻¹ ^ 2)) +
        (star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
          (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re +
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)).re +
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
      intro θ
      set z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)) (Complex.exp_ne_zero _)
      have hzd : deriv g z = -(z ^ 2)⁻¹ + deriv h z := hg_deriv z ⟨hz_m θ, hz_ne⟩
      have hz_mul_d : z * deriv g z = -z⁻¹ + z * deriv h z := by rw [hzd]; field_simp [hz_ne]
      have hlead : (star z⁻¹ * (-z⁻¹)).re = -(ρ⁻¹ ^ 2) := by
        rw [mul_neg, Complex.neg_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re, norm_inv, show ‖z‖ = ρ by
            dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0),
              Complex.norm_exp_ofReal_mul_I, mul_one]]
      have hexp : star (g z) * z * deriv g z =
          star z⁻¹ * (-z⁻¹) + star z⁻¹ * (z * deriv h z) + star (h z) * (-z⁻¹) + star (h z) * z * deriv h z := by
        have hzg : star (g z) * z * deriv g z = star (g z) * (z * deriv g z) := by ring
        rw [hzg, hz_mul_d]
        dsimp only [g]; rw [star_add]; ring
      rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, hlead]
    have hcont1 : Continuous (fun _ : ℝ => -(ρ⁻¹ ^ 2)) := continuous_const
    have hcont2 : Continuous (fun θ : ℝ =>
        (star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
          (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re) :=
      Complex.continuous_re.comp ((Complex.continuous_conj.comp (hz_c.inv₀ fun θ =>
        mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)) (Complex.exp_ne_zero _))).mul
        (hz_c.mul (hh'_diff.continuousOn.comp_continuous hz_c hz_m)))
    have hcont3 : Continuous (fun θ : ℝ =>
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)).re) :=
      Complex.continuous_re.comp ((Complex.continuous_conj.comp (hh.continuousOn.comp_continuous hz_c hz_m)).mul
        (hz_c.inv₀ fun θ => mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hρ0)) (Complex.exp_ne_zero _)).neg)
    have hcont4 : Continuous (fun θ : ℝ =>
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) :=
      Complex.continuous_re.comp (((Complex.continuous_conj.comp (hh.continuousOn.comp_continuous hz_c hz_m)).mul hz_c).mul
        (hh'_diff.continuousOn.comp_continuous hz_c hz_m))
    have hi1 : IntervalIntegrable (fun _ : ℝ => -(ρ⁻¹ ^ 2)) volume 0 (2 * Real.pi) := hcont1.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ =>
        (star (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
          (((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re) volume 0 (2 * Real.pi) :=
      hcont2.intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun θ : ℝ =>
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (-((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹)).re) volume 0 (2 * Real.pi) :=
      hcont3.intervalIntegrable _ _
    have hi4 : IntervalIntegrable (fun θ : ℝ =>
        (star (h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re) volume 0 (2 * Real.pi) :=
      hcont4.intervalIntegrable _ _
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, hcross1, hcross2, add_zero, add_zero]
    have hge4 := circle_re_star_mul_z_deriv_ge hh hρ0 hρ1
    linarith
  -- Step F: Since `s6CutoffDeriv r₁ r₂ ρ ≤ 0`, multiply `hinner_ge` by `s6CutoffDeriv r₁ r₂ ρ` and integrate `ρ ∈ [r₁, r₂]`!
  have houter_le : (∫ ρ in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ρ * ((s6CutoffDeriv r₁ r₂ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ *
        ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹) *
        (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)) ≤
      2 * Real.pi * (r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2) := by
    have hpt_le : ∀ ρ ∈ Icc r₁ r₂,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ρ * ((s6CutoffDeriv r₁ r₂ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ *
            ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹) *
            (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
              ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)) ≤
        (-s6CutoffDeriv r₁ r₂ ρ) * (2 * Real.pi * (r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2)) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁0 hρ.1
      have hnorm_ρ : ∀ θ : ℝ, ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := fun θ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsimp : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ρ * ((s6CutoffDeriv r₁ r₂ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ *
            ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹) *
            (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
              ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)) =
          s6CutoffDeriv r₁ r₂ ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
              ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr (fun θ _ => ?_)
        rw [hnorm_ρ θ]
        have : ρ * (s6CutoffDeriv r₁ r₂ ρ * ρ⁻¹) = s6CutoffDeriv r₁ r₂ ρ := by field_simp [ne_of_gt hρ0]
        rw [← mul_assoc, this]
      rw [hsimp]
      have hnonpos := s6CutoffDeriv_nonpos hr₁₂ ρ
      have hmono_val : 2 * Real.pi * (-r₁⁻¹ ^ 2 + ‖deriv h 0‖ ^ 2 * r₁ ^ 2) ≤
          2 * Real.pi * (-ρ⁻¹ ^ 2 + ‖deriv h 0‖ ^ 2 * ρ ^ 2) := by
        have h1 : ρ⁻¹ ^ 2 ≤ r₁⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hρ0))
          ((inv_le_inv₀ hρ0 hr₁0).mpr hρ.1) 2
        have h2 : r₁ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (le_of_lt hr₁0) hρ.1 2
        have h3 : ‖deriv h 0‖ ^ 2 * r₁ ^ 2 ≤ ‖deriv h 0‖ ^ 2 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        nlinarith [Real.pi_pos]
      have hge := le_trans hmono_val (hinner_ge ρ hρ)
      have hmul := mul_le_mul_of_nonpos_left hge hnonpos
      linarith
    have hrhs_int : (∫ ρ in r₁..r₂, (-s6CutoffDeriv r₁ r₂ ρ) * (2 * Real.pi * (r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2))) =
        2 * Real.pi * (r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ => s6Cutoff_hasDerivAt hr₁₂ ρ)
          ((s6CutoffDeriv_continuous hr₁₂).intervalIntegrable _ _)]
      simp [s6Cutoff, not_le.mpr hr₁₂]
    rw [← hrhs_int]
    let K_pol : ℝ → ℝ → ℝ := fun ρ θ =>
      ρ * ((s6CutoffDeriv r₁ r₂ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ *
        ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖⁻¹) *
        (star (g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          deriv g ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re)
    have hK_cont : ContinuousOn (fun p : ℝ × ℝ => K_pol p.1 p.2) (Icc r₁ r₂ ×ˢ Icc 0 (2 * Real.pi)) := by
      refine continuousOn_fst.mul (hA_cont.comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))).continuousOn ?_)
      rintro ⟨ρ, θ⟩ ⟨hρ, _⟩
      have hρ0 : 0 < ρ := lt_of_lt_of_le hr₁0 hρ.1
      simp only [mem_setOf_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ0),
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hρ
    have hL_cont_outer : ContinuousOn (fun ρ : ℝ => ∫ θ in (0 : ℝ)..(2 * Real.pi), K_pol ρ θ) (Icc r₁ r₂) := by
      have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hK_cont
      rw [Metric.continuousOn_iff]
      intro t ht η hη
      obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / (2 * Real.pi + 1)) (by positivity)
      refine ⟨δ, hδ, fun s hs hst => ?_⟩
      have hi_s : IntervalIntegrable (fun θ => K_pol s θ) volume 0 (2 * Real.pi) :=
        (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨hs, hθ⟩)).intervalIntegrable_of_Icc (by positivity)
      have hi_t : IntervalIntegrable (fun θ => K_pol t θ) volume 0 (2 * Real.pi) :=
        (hK_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun θ hθ => ⟨ht, hθ⟩)).intervalIntegrable_of_Icc (by positivity)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub hi_s hi_t]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
        (f := fun θ => K_pol s θ - K_pol t θ) (C := η / (2 * Real.pi + 1)) (fun θ hθ => by
          rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
          have hθ_cc : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_of_lt hθ.1, hθ.2⟩
          have hdist_p : dist (s, θ) (t, θ) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hst
          have h1 := hδ_uc (s, θ) ⟨hs, hθ_cc⟩ (t, θ) ⟨ht, hθ_cc⟩ hdist_p
          simpa [Real.dist_eq] using h1.le)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hbd
      have hlt : η / (2 * Real.pi + 1) * (2 * Real.pi) < η := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
      linarith
    exact intervalIntegral.integral_mono_on (le_of_lt hr₁₂)
      (hL_cont_outer.intervalIntegrable_of_Icc (le_of_lt hr₁₂))
      (((s6CutoffDeriv_continuous hr₁₂).neg.mul continuous_const).intervalIntegrable _ _) hpt_le
  have hdiff_nn : 0 ≤ r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2 := by
    nlinarith [Real.pi_pos, hL_nonneg, houter_le]
  have hsq : ‖deriv h 0‖ ^ 2 ≤ (r₁⁻¹ ^ 2) ^ 2 := by
    have hr12_pos : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁0
    have hmul := mul_le_mul_of_nonneg_right hdiff_nn (inv_nonneg.mpr (le_of_lt hr12_pos))
    have h1 : (r₁⁻¹ ^ 2 - ‖deriv h 0‖ ^ 2 * r₁ ^ 2) * (r₁ ^ 2)⁻¹ = (r₁⁻¹ ^ 2) ^ 2 - ‖deriv h 0‖ ^ 2 := by
      field_simp [ne_of_gt hr₁0]
    linarith
  nlinarith [norm_nonneg (deriv h 0), sq_nonneg r₁⁻¹]

/-! ### Part 3: Bieberbach's `|a₂| ≤ 2` -/

/-- **Bieberbach's Second-Coefficient Bound (`|a₂| ≤ 2`):** Every injective holomorphic function
    `f : 𝔻 → ℂ` with `f 0 = 0` and `deriv f 0 = 1` satisfies `‖deriv (deriv f) 0‖ ≤ 4`. -/
theorem bieberbach_a2_le_two {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    ‖deriv (deriv f) 0‖ ≤ 4 := by
  -- Write `f(z) = z * q(z)` where `q = dslope f 0` is holomorphic and nonvanishing on `𝔻` with `q 0 = 1`!
  let q : ℂ → ℂ := dslope f 0
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr hf
  have hq0 : q 0 = 1 := by dsimp [q]; rw [dslope_same, hf'0]
  have hf_eq_zq : ∀ z : ℂ, z * q z = f z := fun z => by
    simpa [q, hf0, smul_eq_mul] using sub_smul_dslope f 0 z
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ≠ 0 := by
    intro z hz h0
    by_cases hz0 : z = 0
    · subst hz0; rw [hq0] at h0; exact one_ne_zero h0
    · have hfz : f z = 0 := by rw [← hf_eq_zq z, h0, mul_zero]
      exact hz0 (hinj hz (Metric.mem_ball_self zero_lt_one) (hfz.trans hf0.symm))
  -- Take holomorphic square root `s` of `q` on simply connected `𝔻` with `s 0 = 1`!
  have hD_sc : IsAnalyticallySimplyConnected (Metric.ball (0 : ℂ) 1) := by
    have hno : HasNoHoles (Metric.ball (0 : ℂ) 1) := by
      have heq : Metric.ball (0 : ℂ) 1 = connectedComponentIn {z : ℂ | ‖(X : ℂ[X]).eval z - 0‖ < 1} 0 := by
        have hS : {z : ℂ | ‖(X : ℂ[X]).eval z - 0‖ < 1} = Metric.ball (0 : ℂ) 1 := by
          ext z; simp [Metric.mem_ball, dist_zero_right]
        rw [hS, ((convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn (Metric.mem_ball_self zero_lt_one))]
      rw [heq]
      exact hasNoHoles_polySublevel_component X 0 1 (by simp) (by simp)
    exact isAnalyticallySimplyConnected_of_hasNoHoles hno
  obtain ⟨s₀, hs₀_diff, hs₀_sq⟩ := hD_sc.2.2 q hq_diff hq_ne
  have hs₀0_sq : s₀ 0 ^ 2 = 1 := by rw [hs₀_sq 0 (Metric.mem_ball_self zero_lt_one), hq0]
  let s : ℂ → ℂ := fun z => if s₀ 0 = 1 then s₀ z else -s₀ z
  have hs_diff : DifferentiableOn ℂ s (Metric.ball 0 1) := by
    dsimp [s]; split_ifs
    · exact hs₀_diff
    · exact hs₀_diff.neg
  have hs_sq : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ^ 2 = q z := fun z hz => by
    dsimp [s]; split_ifs
    · exact hs₀_sq z hz
    · rw [neg_sq]; exact hs₀_sq z hz
  have hs0 : s 0 = 1 := by
    dsimp [s]; split_ifs with h1
    · exact h1
    · rcases sq_eq_one_iff.mp hs₀0_sq with h | h
      · exact (h1 h).elim
      · rw [h]; norm_num
  have hs_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, s z ≠ 0 := fun z hz h0 =>
    hq_ne z hz (by rw [← hs_sq z hz, h0]; simp)
  -- Odd univalent transform `F(ζ) = ζ * s(ζ²)` and inverse `g(ζ) = 1 / F(ζ) = ζ⁻¹ + h(ζ)`!
  let F : ℂ → ℂ := fun ζ => ζ * s (ζ ^ 2)
  have hF_inj : InjOn F (Metric.ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have hsq1 : ζ₁ ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow]
      nlinarith [mem_ball_zero_iff.mp hζ₁, norm_nonneg ζ₁]
    have hsq2 : ζ₂ ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow]
      nlinarith [mem_ball_zero_iff.mp hζ₂, norm_nonneg ζ₂]
    have hf_eq : f (ζ₁ ^ 2) = f (ζ₂ ^ 2) := by
      calc f (ζ₁ ^ 2) = ζ₁ ^ 2 * q (ζ₁ ^ 2) := (hf_eq_zq _).symm
        _ = F ζ₁ ^ 2 := by dsimp [F]; rw [mul_pow, hs_sq _ hsq1]
        _ = F ζ₂ ^ 2 := by rw [heq]
        _ = ζ₂ ^ 2 * q (ζ₂ ^ 2) := by dsimp [F]; rw [mul_pow, hs_sq _ hsq2]
        _ = f (ζ₂ ^ 2) := hf_eq_zq _
    have hsq_eq : ζ₁ ^ 2 = ζ₂ ^ 2 := hinj hsq1 hsq2 hf_eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h1 | h2
    · exact h1
    · have hF_neg : F ζ₁ = -F ζ₂ := by dsimp [F]; rw [h2, neg_sq]; ring
      have hF2_0 : F ζ₂ = 0 := by
        have h2f : (2 : ℂ) * F ζ₂ = 0 := by linear_combination hF_neg - heq
        exact (mul_eq_zero.mp h2f).resolve_left two_ne_zero
      have hζ2_0 : ζ₂ = 0 := (mul_eq_zero.mp hF2_0).resolve_right (hs_ne _ hsq2)
      rw [h2, hζ2_0, neg_zero]
  let r : ℂ → ℂ := dslope (fun z => (s z)⁻¹) 0
  have hr_diff : DifferentiableOn ℂ r (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr
      (hs_diff.inv hs_ne)
  have hsinv_eq : ∀ z : ℂ, z * r z = (s z)⁻¹ - 1 := fun z => by
    have h0 : (s 0)⁻¹ = 1 := by rw [hs0, inv_one]
    simpa [r, h0, smul_eq_mul] using sub_smul_dslope (fun w => (s w)⁻¹) 0 z
  let h : ℂ → ℂ := fun ζ => ζ * r (ζ ^ 2)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
    intro ζ hζ
    have hsq : ζ ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_pow]; nlinarith [mem_ball_zero_iff.mp hζ, norm_nonneg ζ]
    have hpow : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) ζ := differentiableAt_id.pow 2
    have hcomp : DifferentiableAt ℂ (fun z : ℂ => r (z ^ 2)) ζ :=
      DifferentiableAt.comp (g := r) (f := fun z : ℂ => z ^ 2) ζ
        (hr_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hsq)) hpow
    exact (differentiableAt_id.mul hcomp).differentiableWithinAt
  have hg_eq_Finv : ∀ ζ ∈ Metric.ball (0 : ℂ) 1 \ {0}, ζ⁻¹ + h ζ = (F ζ)⁻¹ := by
    intro ζ ⟨_, hζ0⟩
    have h1 := hsinv_eq (ζ ^ 2)
    dsimp [h, F]
    rw [mul_inv]
    have h2 : ζ * r (ζ ^ 2) = ζ⁻¹ * (ζ ^ 2 * r (ζ ^ 2)) := by field_simp [hζ0]
    rw [h2, h1]; ring
  have hg_inj : InjOn (fun ζ : ℂ => ζ⁻¹ + h ζ) (Metric.ball 0 1 \ {0}) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    dsimp only at heq
    rw [hg_eq_Finv ζ₁ hζ₁, hg_eq_Finv ζ₂ hζ₂] at heq
    exact hF_inj hζ₁.1 hζ₂.1 (inv_injective heq)
  have hb1 : ‖deriv h 0‖ ≤ 1 := gronwall_area_b1_le_one hh_diff hg_inj
  -- Compute `deriv h 0 = r 0 = -deriv s 0 = -(1/2) * deriv q 0 = -(1/4) * deriv (deriv f) 0`!
  have hh_d0 : deriv h 0 = r 0 := by
    have hpow : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) (0 : ℂ) := differentiableAt_id.pow 2
    have hr0 : DifferentiableAt ℂ (fun ζ => r (ζ ^ 2)) 0 :=
      DifferentiableAt.comp (g := r) (f := fun z : ℂ => z ^ 2) (0 : ℂ)
        (hr_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp : (0 : ℂ) ^ 2 ∈ Metric.ball 0 1))) hpow
    simpa [h] using ((hasDerivAt_id' (0 : ℂ)).fun_mul hr0.hasDerivAt).deriv
  have hr0_eq : r 0 = -deriv s 0 := by
    dsimp [r]; rw [dslope_same]
    have hs_at : HasDerivAt s (deriv s 0) 0 :=
      (hs_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have h1 := hs_at.fun_inv (by rw [hs0]; exact one_ne_zero)
    simpa [hs0] using h1.deriv
  have hq'_eq : deriv q 0 = 2 * deriv s 0 := by
    have hs_at : HasDerivAt s (deriv s 0) 0 :=
      (hs_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hev : q =ᶠ[𝓝 (0 : ℂ)] fun z => s z ^ 2 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (fun z hz => (hs_sq z hz).symm)
    rw [hev.deriv_eq]
    simpa [hs0] using (hs_at.fun_pow 2).deriv
  have hf''_eq : deriv (deriv f) 0 = 2 * deriv q 0 := by
    have hq_at : DifferentiableOn ℂ q (Metric.ball 0 1) := hq_diff
    have hf'_ev : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z => q z + z * deriv q z := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      have hq_z : HasDerivAt q (deriv q z) z := (hq_at.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have hev : f =ᶠ[𝓝 z] fun w => w * q w := Eventually.of_forall (fun w => (hf_eq_zq w).symm)
      rw [hev.deriv_eq]
      simpa [one_mul] using ((hasDerivAt_id' z).fun_mul hq_z).deriv
    rw [hf'_ev.deriv_eq]
    have hq'_at : DifferentiableAt ℂ (deriv q) 0 :=
      (hq_diff.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have hq0_at : HasDerivAt q (deriv q 0) 0 :=
      (hq_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hd := hq0_at.fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul hq'_at.hasDerivAt)
    simpa [two_mul] using hd.deriv
  have hrel : deriv (deriv f) 0 = -4 * deriv h 0 := by
    rw [hf''_eq, hq'_eq, hh_d0, hr0_eq]; ring
  rw [hrel, norm_mul, norm_neg, norm_ofNat]
  linarith

/-! ### Part 4: Koebe 1/4 Theorem & First-Inverse Lower Bound `|c| ≥ 1/4` -/

/-- **Koebe 1/4 Theorem:** If `f : 𝔻 → ℂ` is injective holomorphic with `f 0 = 0`, `deriv f 0 = 1`,
    and `w₀ ∉ f '' 𝔻`, then `1 / 4 ≤ ‖w₀‖`. -/
theorem koebe_quarter {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    {w₀ : ℂ} (hw₀ : w₀ ∉ f '' Metric.ball 0 1) :
    1 / 4 ≤ ‖w₀‖ := by
  have hw₀_ne : w₀ ≠ 0 := fun h0 => hw₀ ⟨0, Metric.mem_ball_self zero_lt_one, hf0.trans h0.symm⟩
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, w₀ - f z ≠ 0 := fun z hz h0 =>
    hw₀ ⟨z, hz, (sub_eq_zero.mp h0).symm⟩
  let f₁ : ℂ → ℂ := fun z => w₀ * f z / (w₀ - f z)
  have hf₁_diff : DifferentiableOn ℂ f₁ (Metric.ball 0 1) :=
    ((differentiableOn_const w₀).mul hf).div ((differentiableOn_const w₀).sub hf) hden_ne
  have hf₁_inj : InjOn f₁ (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 := hden_ne z₁ hz₁
    have h2 := hden_ne z₂ hz₂
    have hcross : w₀ * f z₁ * (w₀ - f z₂) = w₀ * f z₂ * (w₀ - f z₁) := (div_eq_div_iff h1 h2).mp heq
    have h3 : w₀ ^ 2 * (f z₁ - f z₂) = 0 := by linear_combination hcross
    exact hinj hz₁ hz₂ (sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hw₀_ne)))
  have hf₁0 : f₁ 0 = 0 := by simp [f₁, hf0]
  have hf₁_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv f₁ z = w₀ ^ 2 * deriv f z / (w₀ - f z) ^ 2 := by
    intro z hz
    have hf_z : HasDerivAt f (deriv f z) z := (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    have hd := (hf_z.const_mul w₀).fun_div ((hasDerivAt_const z w₀).fun_sub hf_z) (hden_ne z hz)
    dsimp only [f₁]; rw [hd.deriv]; ring
  have hf₁'0 : deriv f₁ 0 = 1 := by
    rw [hf₁_deriv 0 (Metric.mem_ball_self zero_lt_one), hf'0, hf0, sub_zero, mul_one, div_self (pow_ne_zero 2 hw₀_ne)]
  have hf₁''0 : deriv (deriv f₁) 0 = deriv (deriv f) 0 + 2 * w₀⁻¹ := by
    have hev : deriv f₁ =ᶠ[𝓝 (0 : ℂ)] fun z => w₀ ^ 2 * deriv f z / (w₀ - f z) ^ 2 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hf₁_deriv
    rw [hev.deriv_eq]
    have hf_0 : HasDerivAt f 1 0 := by
      simpa [hf'0] using (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hf'_0 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
      ((hf.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hnum := hf'_0.const_mul (w₀ ^ 2)
    have hden := ((hasDerivAt_const (0 : ℂ) w₀).fun_sub hf_0).fun_pow 2
    have hquot := hnum.fun_div hden (by rw [hf0, sub_zero]; exact pow_ne_zero 2 hw₀_ne)
    rw [hquot.deriv, hf0, hf'0]
    field_simp [hw₀_ne]; ring
  have h1 := bieberbach_a2_le_two hf hinj hf0 hf'0
  have h2 := bieberbach_a2_le_two hf₁_diff hf₁_inj hf₁0 hf₁'0
  rw [hf₁''0] at h2
  have htri : ‖2 * w₀⁻¹‖ ≤ 8 := by
    calc ‖2 * w₀⁻¹‖ = ‖(deriv (deriv f) 0 + 2 * w₀⁻¹) - deriv (deriv f) 0‖ := by ring_nf
      _ ≤ ‖deriv (deriv f) 0 + 2 * w₀⁻¹‖ + ‖deriv (deriv f) 0‖ := norm_sub_le _ _
      _ ≤ 8 := by linarith
  rw [norm_mul, norm_ofNat, norm_inv] at htri
  have hpos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hinv_le : ‖w₀‖⁻¹ ≤ 4 := by linarith
  rw [inv_le_comm₀ hpos (by norm_num : (0 : ℝ) < 4)] at hinv_le
  linarith

/-- Koebe 1/4 ball inclusion: `ball 0 (1/4) ⊆ f '' ball 0 1`. -/
theorem koebe_quarter_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    Metric.ball (0 : ℂ) (1 / 4) ⊆ f '' Metric.ball 0 1 := by
  intro w hw
  by_contra hnot
  have hge := koebe_quarter hf hinj hf0 hf'0 hnot
  have hlt : ‖w‖ < 1 / 4 := mem_ball_zero_iff.mp hw
  linarith

/-- Scaled Koebe 1/4 theorem on any disc `ball z₀ R`: `ball (f z₀) (R * ‖deriv f z₀‖ / 4) ⊆ f '' ball z₀ R`. -/
theorem koebe_quarter_general {f : ℂ → ℂ} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hinj : InjOn f (Metric.ball z₀ R)) :
    Metric.ball (f z₀) (R * ‖deriv f z₀‖ / 4) ⊆ f '' Metric.ball z₀ R := by
  have hd_ne : deriv f z₀ ≠ 0 := deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj z₀ (Metric.mem_ball_self hR)
  have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR)
  let g : ℂ → ℂ := fun ζ => (f (z₀ + (R : ℂ) * ζ) - f z₀) / ((R : ℂ) * deriv f z₀)
  have hmaps : MapsTo (fun ζ : ℂ => z₀ + (R : ℂ) * ζ) (Metric.ball 0 1) (Metric.ball z₀ R) := fun ζ hζ => by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hR)]
    have : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    nlinarith
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    ((hf.comp ((differentiableOn_const z₀).add ((differentiableOn_const (R : ℂ)).mul differentiableOn_id))
      hmaps).sub (differentiableOn_const _)).div_const _
  have hg_inj : InjOn g (Metric.ball 0 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have h1 := div_left_inj' (mul_ne_zero hRc hd_ne) |>.mp heq
    have h2 : f (z₀ + (R : ℂ) * ζ₁) = f (z₀ + (R : ℂ) * ζ₂) := sub_left_inj.mp h1
    have h3 := hinj (hmaps hζ₁) (hmaps hζ₂) h2
    exact mul_left_cancel₀ hRc (add_left_cancel h3)
  have hg0 : g 0 = 0 := by simp [g]
  have hg'0 : deriv g 0 = 1 := by
    have hf_at : HasDerivAt f (deriv f z₀) (z₀ + (R : ℂ) * 0) := by
      simpa using (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).hasDerivAt
    have hlin : HasDerivAt (fun ζ : ℂ => z₀ + (R : ℂ) * ζ) (R : ℂ) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (R : ℂ)).const_add z₀
    have hcomp : HasDerivAt (fun ζ => f (z₀ + (R : ℂ) * ζ)) (deriv f z₀ * (R : ℂ)) 0 := by
      simpa [Function.comp_def] using hf_at.comp (0 : ℂ) hlin
    have h1 := (hcomp.sub_const (f z₀)).div_const ((R : ℂ) * deriv f z₀)
    dsimp only [g]; rw [h1.deriv, mul_comm, div_self (mul_ne_zero hRc hd_ne)]
  intro w hw
  have hscaled : (w - f z₀) / ((R : ℂ) * deriv f z₀) ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right, norm_div, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hR)]
    have hlt : ‖w - f z₀‖ < R * ‖deriv f z₀‖ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hpos : 0 < R * ‖deriv f z₀‖ := mul_pos hR (norm_pos_iff.mpr hd_ne)
    rw [div_lt_iff₀ hpos]; linarith
  obtain ⟨ζ, hζ_ball, hgζ⟩ := koebe_quarter_ball hg_diff hg_inj hg0 hg'0 hscaled
  refine ⟨z₀ + (R : ℂ) * ζ, hmaps hζ_ball, ?_⟩
  dsimp [g] at hgζ
  have h1 := (div_left_inj' (mul_ne_zero hRc hd_ne)).mp hgζ
  exact sub_left_inj.mp h1

/-- First-inverse Koebe quarter corollary (used in Proposition 3.2(a)): every critical point of a
    normalized polynomial `P` in first inverse units (`ρ = 1`) satisfies `1 / 4 ≤ ‖c‖`. -/
theorem first_inverse_crit_ge_quarter {d : ℕ} {P : ℂ[X]} (hP : IsNormalized d P)
    {f : ℂ → ℂ} (hinv : IsFirstInverseBranch P f 1)
    {c : ℂ} (hc : P.derivative.eval c = 0) :
    1 / 4 ≤ ‖c‖ := by
  have hf_inj : InjOn f (Metric.ball 0 1) := fun w₁ hw₁ w₂ hw₂ heq => by
    rw [← hinv.2.2.2.1 w₁ hw₁, ← hinv.2.2.2.1 w₂ hw₂, heq]
  have hf'0 : deriv f 0 = 1 := by
    have hf_at : HasDerivAt f (deriv f 0) 0 :=
      (hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hcomp : HasDerivAt (fun w => P.eval (f w)) (P.derivative.eval 0 * deriv f 0) 0 := by
      simpa [Function.comp_def, hinv.2.2.1] using (P.hasDerivAt (f 0)).comp 0 hf_at
    have hid : HasDerivAt (fun w => P.eval (f w)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (fun w hw => hinv.2.2.2.1 w hw))
    have h1 := hcomp.unique hid
    rwa [hP.2.2, one_mul] at h1
  have hc_not_img : c ∉ f '' Metric.ball 0 1 := by
    rintro ⟨w, hw, rfl⟩
    have hf_at : HasDerivAt f (deriv f w) w :=
      (hinv.2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hcomp : HasDerivAt (fun u => P.eval (f u)) (P.derivative.eval (f w) * deriv f w) w := by
      simpa [Function.comp_def] using (P.hasDerivAt (f w)).comp w hf_at
    have hid : HasDerivAt (fun u => P.eval (f u)) 1 w :=
      (hasDerivAt_id w).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) (fun u hu => hinv.2.2.2.1 u hu))
    have h1 := hcomp.unique hid
    rw [hc, zero_mul] at h1
    exact zero_ne_one h1
  exact koebe_quarter hinv.2.1 hf_inj hinv.2.2.1 hf'0 hc_not_img

/-! ### Part 5: Koebe Distortion & Growth Theorems -/

/-- **Koebe Distortion Theorem:** For any injective holomorphic `f : 𝔻 → ℂ` with `f 0 = 0`, `deriv f 0 = 1`,
    and any `z ∈ 𝔻` (`r = ‖z‖`),
    `(1 - r) / (1 + r)³ ≤ ‖deriv f z‖ ≤ (1 + r) / (1 - r)³`. -/
theorem koebe_distortion {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3 := by
  have hf'_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0 :=
    deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj
  -- Key Koebe-transform bound: `‖(1 - ‖w‖²) * (f'' w / f' w) - 2 * star w‖ ≤ 4` for all `w ∈ 𝔻`!
  have hkoebe_d2 : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      ‖((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (deriv (deriv f) w / deriv f w) - 2 * star w‖ ≤ 4 := by
    intro w hw
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h1mw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hfw'_ne : deriv f w ≠ 0 := hf'_ne w hw
    have hscale_ne : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv f w ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt h1mw2)) hfw'_ne
    let τ : ℂ → ℂ := fun ζ => (ζ + w) / (1 + star w * ζ)
    have hτ_den : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, 1 + star w * ζ ≠ 0 := fun ζ hζ => by
      have h1 := mobiusDisk_denom_ne_zero (a := -w) (z := ζ) (by simpa using hw1) (le_of_lt (mem_ball_zero_iff.mp hζ))
      simpa [sub_neg_eq_add] using h1
    have hτ_maps : MapsTo τ (Metric.ball 0 1) (Metric.ball 0 1) := fun ζ hζ => by
      have h1 := mobiusDisk_norm_lt_one (a := -w) (z := ζ) (by simpa using hw1) (mem_ball_zero_iff.mp hζ)
      exact mem_ball_zero_iff.mpr (by simpa [mobiusDisk, sub_neg_eq_add, τ] using h1)
    have hτ_diff : DifferentiableOn ℂ τ (Metric.ball 0 1) := fun ζ hζ =>
      ((differentiableAt_id.add (differentiableAt_const w)).div
        ((differentiableAt_const 1).add ((differentiableAt_const (star w)).mul differentiableAt_id))
        (hτ_den ζ hζ)).differentiableWithinAt
    have hτ_inj : InjOn τ (Metric.ball 0 1) := fun ζ₁ hζ₁ ζ₂ hζ₂ heq => by
      have h1 := mobiusDisk_inv (a := -w) (z := ζ₁) (by simpa using hw1) (mem_ball_zero_iff.mp hζ₁)
      have h2 := mobiusDisk_inv (a := -w) (z := ζ₂) (by simpa using hw1) (mem_ball_zero_iff.mp hζ₂)
      have heq' : mobiusDisk (-w) ζ₁ = mobiusDisk (-w) ζ₂ := by simpa [mobiusDisk, sub_neg_eq_add, τ] using heq
      rw [← h1, ← h2, heq']
    let F : ℂ → ℂ := fun ζ => (f (τ ζ) - f w) / (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv f w)
    have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
      ((hf.comp hτ_diff hτ_maps).sub (differentiableOn_const _)).div_const _
    have hF_inj : InjOn F (Metric.ball 0 1) := fun ζ₁ hζ₁ ζ₂ hζ₂ heq =>
      hτ_inj hζ₁ hζ₂ (hinj (hτ_maps hζ₁) (hτ_maps hζ₂)
        (sub_left_inj.mp ((div_left_inj' hscale_ne).mp heq)))
    have hF0 : F 0 = 0 := by simp [F, τ]
    have hτ_d : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        deriv τ ζ = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 + star w * ζ) ^ 2 := fun ζ hζ => by
      have hd := ((hasDerivAt_id' ζ).add_const w).fun_div
        (((hasDerivAt_id' ζ).const_mul (star w)).const_add 1) (hτ_den ζ hζ)
      dsimp only [τ]; rw [hd.deriv]
      have hws : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hnum : (1 : ℂ) * (1 + star w * ζ) - (ζ + w) * (star w * 1) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow] at hws
        push_cast; linear_combination -hws
      rw [hnum]
    have hF_d : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        deriv F ζ = (deriv f (τ ζ) / deriv f w) / (1 + star w * ζ) ^ 2 := fun ζ hζ => by
      have hτ_at : HasDerivAt τ (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 + star w * ζ) ^ 2) ζ := by
        rw [← hτ_d ζ hζ]
        exact (hτ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)).hasDerivAt
      have hf_at : HasDerivAt f (deriv f (τ ζ)) (τ ζ) :=
        (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hτ_maps hζ))).hasDerivAt
      have h1 : HasDerivAt F
          (deriv f (τ ζ) * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 + star w * ζ) ^ 2) /
            (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv f w)) ζ :=
        ((hf_at.comp ζ hτ_at).sub_const (f w)).div_const (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv f w)
      rw [h1.deriv]
      have h1c : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1mw2)
      field_simp [h1c, hfw'_ne, hτ_den ζ hζ]
    have hF'0 : deriv F 0 = 1 := by
      rw [hF_d 0 (Metric.mem_ball_self zero_lt_one)]; simp [τ, div_self hfw'_ne]
    have hF''0 : deriv (deriv F) 0 = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * (deriv (deriv f) w / deriv f w) - 2 * star w := by
      have hev : deriv F =ᶠ[𝓝 (0 : ℂ)] fun ζ => (deriv f (τ ζ) / deriv f w) / (1 + star w * ζ) ^ 2 :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hF_d
      rw [hev.deriv_eq]
      have hτ0 : HasDerivAt τ ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) 0 := by
        have h1 := hτ_d 0 (Metric.mem_ball_self zero_lt_one)
        simp only [mul_zero, add_zero, one_pow, div_one] at h1
        rw [← h1]
        exact (hτ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
      have hf'_at : HasDerivAt (deriv f) (deriv (deriv f) w) (τ 0) := by
        simpa [τ] using ((hf.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
      have hnum : HasDerivAt (fun ζ => deriv f (τ ζ) / deriv f w)
          (deriv (deriv f) w * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / deriv f w) 0 := by
        simpa [Function.comp_def] using (hf'_at.comp (0 : ℂ) hτ0).div_const (deriv f w)
      have hden : HasDerivAt (fun ζ => (1 + star w * ζ) ^ 2) (2 * star w) 0 := by
        have h1 := (((hasDerivAt_id' (0 : ℂ)).const_mul (star w)).const_add 1).fun_pow 2
        simpa using h1
      have hquot := hnum.fun_div hden (by simp)
      rw [hquot.deriv]; simp [τ, div_self hfw'_ne]; ring
    have hb := bieberbach_a2_le_two hF_diff hF_inj hF0 hF'0
    rwa [hF''0] at hb
  -- Integrate `t ↦ log ‖deriv f (t * e)‖` along `[0, ‖z‖]`!
  by_cases hz0 : z = 0
  · subst hz0; simp [hf'0]
  set r : ℝ := ‖z‖
  have hr0 : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  set e : ℂ := z / (r : ℂ)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0), div_self (ne_of_gt hr0)]
  have hze : (r : ℂ) * e = z := by dsimp [e]; exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (ne_of_gt hr0))
  let L : ℝ → ℝ := fun t => Real.log ‖deriv f ((t : ℂ) * e)‖
  have hL0 : L 0 = 0 := by simp [L, hf'0]
  have hL_deriv : ∀ t ∈ Icc 0 r,
      HasDerivAt L ((e * (deriv (deriv f) ((t : ℂ) * e) / deriv f ((t : ℂ) * e))).re) t := by
    intro t ht
    have hte_ball : (t : ℂ) * e ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, he_norm, mul_one]
      exact lt_of_le_of_lt ht.2 hr1
    have hne : deriv f ((t : ℂ) * e) ≠ 0 := hf'_ne _ hte_ball
    have hpath : HasDerivAt (fun s : ℝ => (s : ℂ) * e) e t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const e
    have hf'_at : HasDerivAt (fun s : ℝ => deriv f ((s : ℂ) * e)) (deriv (deriv f) ((t : ℂ) * e) * e) t := by
      have h1 := (((hf.deriv Metric.isOpen_ball).differentiableAt (Metric.isOpen_ball.mem_nhds hte_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hpath
      exact h1.congr_deriv (by change e * deriv (deriv f) ((t : ℂ) * e) = deriv (deriv f) ((t : ℂ) * e) * e; ring)
    have hns_d : HasDerivAt (fun s : ℝ => ‖deriv f ((s : ℂ) * e)‖ ^ 2)
        (2 * (star (deriv f ((t : ℂ) * e)) * (deriv (deriv f) ((t : ℂ) * e) * e)).re) t := by
      have hstar : HasDerivAt (fun s : ℝ => star (deriv f ((s : ℂ) * e))) (star (deriv (deriv f) ((t : ℂ) * e) * e)) t := by
        simpa [Function.comp_def, Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hf'_at
      have hprod := hstar.fun_mul hf'_at
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
      have heq_fn : (fun s : ℝ => (star (deriv f ((s : ℂ) * e)) * deriv f ((s : ℂ) * e)).re) =
          fun s : ℝ => ‖deriv f ((s : ℂ) * e)‖ ^ 2 := by
        ext s; rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      change HasDerivAt (fun s : ℝ => (star (deriv f ((s : ℂ) * e)) * deriv f ((s : ℂ) * e)).re) _ t at hre
      rw [heq_fn] at hre
      convert hre using 1
      have h1 : (star (deriv (deriv f) ((t : ℂ) * e) * e) * deriv f ((t : ℂ) * e)).re =
          (star (deriv f ((t : ℂ) * e)) * (deriv (deriv f) ((t : ℂ) * e) * e)).re := by
        rw [← Complex.conj_re, ← Complex.star_def, star_mul', star_star, mul_comm]
      rw [Complex.reCLM_apply, Complex.add_re, h1]; ring
    have hlog_sq := hns_d.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))
    have hhalf := hlog_sq.const_mul (1 / 2 : ℝ)
    have heq_L : (fun s : ℝ => (1 / 2 : ℝ) * Real.log (‖deriv f ((s : ℂ) * e)‖ ^ 2)) = L := by
      ext s; dsimp [L]; rw [Real.log_pow]; ring
    rw [heq_L] at hhalf
    convert hhalf using 1
    have hdiv_eq : star (deriv f ((t : ℂ) * e)) / ((‖deriv f ((t : ℂ) * e)‖ ^ 2 : ℝ) : ℂ) =
        (deriv f ((t : ℂ) * e))⁻¹ := by
      have h1 : star (deriv f ((t : ℂ) * e)) * deriv f ((t : ℂ) * e) = ((‖deriv f ((t : ℂ) * e)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [← h1, div_mul_eq_div_div, div_self (star_ne_zero.mpr hne), one_div]
    have hre_div : (star (deriv f ((t : ℂ) * e)) * (deriv (deriv f) ((t : ℂ) * e) * e)).re / ‖deriv f ((t : ℂ) * e)‖ ^ 2 =
        (e * (deriv (deriv f) ((t : ℂ) * e) / deriv f ((t : ℂ) * e))).re := by
      have h1 : (star (deriv f ((t : ℂ) * e)) * (deriv (deriv f) ((t : ℂ) * e) * e) /
          ((‖deriv f ((t : ℂ) * e)‖ ^ 2 : ℝ) : ℂ)).re =
          (star (deriv f ((t : ℂ) * e)) * (deriv (deriv f) ((t : ℂ) * e) * e)).re / ‖deriv f ((t : ℂ) * e)‖ ^ 2 := by
        rw [Complex.div_ofReal_re]
      rw [← h1]
      congr 1
      calc star (deriv f ((t : ℂ) * e)) * (deriv (deriv f) ((t : ℂ) * e) * e) / ((‖deriv f ((t : ℂ) * e)‖ ^ 2 : ℝ) : ℂ)
          = (star (deriv f ((t : ℂ) * e)) / ((‖deriv f ((t : ℂ) * e)‖ ^ 2 : ℝ) : ℂ)) * (deriv (deriv f) ((t : ℂ) * e) * e) := by ring
        _ = (deriv f ((t : ℂ) * e))⁻¹ * (deriv (deriv f) ((t : ℂ) * e) * e) := by rw [hdiv_eq]
        _ = e * (deriv (deriv f) ((t : ℂ) * e) / deriv f ((t : ℂ) * e)) := by ring
    rw [← hre_div]; ring
  have hL'_bounds : ∀ t ∈ Icc 0 r,
      (2 * t - 4) / (1 - t ^ 2) ≤ (e * (deriv (deriv f) ((t : ℂ) * e) / deriv f ((t : ℂ) * e))).re ∧
      (e * (deriv (deriv f) ((t : ℂ) * e) / deriv f ((t : ℂ) * e))).re ≤ (2 * t + 4) / (1 - t ^ 2) := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr1
    have hte_norm : ‖(t : ℂ) * e‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, he_norm, mul_one]
    have hte_ball : (t : ℂ) * e ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hte_norm]; exact ht1
    have hk := hkoebe_d2 ((t : ℂ) * e) hte_ball
    rw [hte_norm] at hk
    have hmul_e : ‖e * (((1 - t ^ 2 : ℝ) : ℂ) * (deriv (deriv f) ((t : ℂ) * e) / deriv f ((t : ℂ) * e)) -
        2 * star ((t : ℂ) * e))‖ ≤ 4 := by
      rw [norm_mul, he_norm, one_mul]; exact hk
    have he_star : e * star ((t : ℂ) * e) = (t : ℂ) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      have h1 : e * starRingEnd ℂ e = 1 := by
        rw [mul_comm, Complex.conj_mul', he_norm, Complex.ofReal_one, one_pow]
      calc e * ((t : ℂ) * starRingEnd ℂ e) = (e * starRingEnd ℂ e) * (t : ℂ) := by ring
        _ = (t : ℂ) := by rw [h1, one_mul]
    have hre_bound := le_trans (Complex.abs_re_le_norm _) hmul_e
    have hre_eq : (e * (((1 - t ^ 2 : ℝ) : ℂ) * (deriv (deriv f) ((t : ℂ) * e) / deriv f ((t : ℂ) * e)) -
        2 * star ((t : ℂ) * e))).re =
        (1 - t ^ 2) * (e * (deriv (deriv f) ((t : ℂ) * e) / deriv f ((t : ℂ) * e))).re - 2 * t := by
      have h1 : e * (((1 - t ^ 2 : ℝ) : ℂ) * (deriv (deriv f) ((t : ℂ) * e) / deriv f ((t : ℂ) * e)) -
          2 * star ((t : ℂ) * e)) =
          ((1 - t ^ 2 : ℝ) : ℂ) * (e * (deriv (deriv f) ((t : ℂ) * e) / deriv f ((t : ℂ) * e))) - 2 * (t : ℂ) := by
        linear_combination -2 * he_star
      rw [h1, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp
    rw [hre_eq, abs_le] at hre_bound
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
    constructor
    · rw [div_le_iff₀ h1mt2]; linarith [hre_bound.1]
    · rw [le_div_iff₀ h1mt2]; linarith [hre_bound.2]
  -- Compare with exact antiderivatives `lo(t) = log((1 - t) / (1 + t)³)` and `hi(t) = log((1 + t) / (1 - t)³)`!
  let lo : ℝ → ℝ := fun t => Real.log ((1 - t) / (1 + t) ^ 3)
  let hi : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t) ^ 3)
  have hlo_d : ∀ t ∈ Icc 0 r, HasDerivAt lo ((2 * t - 4) / (1 - t ^ 2)) t := fun t ht => by
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log (ne_of_gt h1mt)
    have h2 := (((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log (ne_of_gt h1pt)).const_mul 3
    have hev : lo =ᶠ[𝓝 t] fun s => Real.log (1 - s) - 3 * Real.log (1 + s) := by
      filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -1 < t) (lt_of_le_of_lt ht.2 hr1)] with s hs
      have h1ps : 0 < 1 + s := by linarith [hs.1]
      dsimp [lo]; rw [Real.log_div (by linarith [hs.2]) (by positivity), Real.log_pow]; ring
    refine (h1.fun_sub h2).congr_of_eventuallyEq hev |> fun hd => ?_
    convert hd using 1
    field_simp [ne_of_gt h1mt, ne_of_gt h1pt, show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith [ht.1, ht.2]]
    ring
  have hhi_d : ∀ t ∈ Icc 0 r, HasDerivAt hi ((2 * t + 4) / (1 - t ^ 2)) t := fun t ht => by
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1 := ((hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id' t)).log (ne_of_gt h1pt)
    have h2 := (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log (ne_of_gt h1mt)).const_mul 3
    have hev : hi =ᶠ[𝓝 t] fun s => Real.log (1 + s) - 3 * Real.log (1 - s) := by
      filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : -1 < t) (lt_of_le_of_lt ht.2 hr1)] with s hs
      have h1ms : 0 < 1 - s := by linarith [hs.2]
      dsimp [hi]; rw [Real.log_div (by linarith [hs.1]) (by positivity), Real.log_pow]; ring
    refine (h1.fun_sub h2).congr_of_eventuallyEq hev |> fun hd => ?_
    convert hd using 1
    field_simp [ne_of_gt h1mt, ne_of_gt h1pt, show (1 - t ^ 2 : ℝ) ≠ 0 by nlinarith [ht.1, ht.2]]
    ring
  have hL_ge_lo : lo r ≤ L r := by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun t ht => ((hL_deriv t ht).sub (hlo_d t ht)).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact ((hL_deriv t (Ioo_subset_Icc_self ht)).sub (hlo_d t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [((hL_deriv t (Ioo_subset_Icc_self ht)).sub (hlo_d t (Ioo_subset_Icc_self ht))).deriv]
        linarith [(hL'_bounds t (Ioo_subset_Icc_self ht)).1])
    have h0r := hmono (left_mem_Icc.mpr (le_of_lt hr0)) (right_mem_Icc.mpr (le_of_lt hr0)) (le_of_lt hr0)
    have hlo0 : lo 0 = 0 := by simp [lo]
    simp only [Pi.sub_apply] at h0r
    linarith [hL0, hlo0]
  have hL_le_hi : L r ≤ hi r := by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun t ht => ((hhi_d t ht).sub (hL_deriv t ht)).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact ((hhi_d t (Ioo_subset_Icc_self ht)).sub (hL_deriv t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [((hhi_d t (Ioo_subset_Icc_self ht)).sub (hL_deriv t (Ioo_subset_Icc_self ht))).deriv]
        linarith [(hL'_bounds t (Ioo_subset_Icc_self ht)).2])
    have h0r := hmono (left_mem_Icc.mpr (le_of_lt hr0)) (right_mem_Icc.mpr (le_of_lt hr0)) (le_of_lt hr0)
    have hhi0 : hi 0 = 0 := by simp [hi]
    simp only [Pi.sub_apply] at h0r
    linarith [hL0, hhi0]
  have hLr : L r = Real.log ‖deriv f z‖ := by dsimp [L]; rw [hze]
  have hfz'_pos : 0 < ‖deriv f z‖ := norm_pos_iff.mpr (hf'_ne z hz)
  rw [hLr] at hL_ge_lo hL_le_hi
  constructor
  · have hpos : 0 < (1 - r) / (1 + r) ^ 3 := div_pos (by linarith) (by positivity)
    exact (Real.log_le_log_iff hpos hfz'_pos).mp hL_ge_lo
  · have hpos : 0 < (1 + r) / (1 - r) ^ 3 := div_pos (by linarith) (by positivity)
    exact (Real.log_le_log_iff hfz'_pos hpos).mp hL_le_hi

/-- **Koebe Growth Theorem:** For any injective holomorphic `f : 𝔻 → ℂ` with `f 0 = 0`, `deriv f 0 = 1`,
    and any `z ∈ 𝔻` (`r = ‖z‖`),
    `r / (1 + r)² ≤ ‖f z‖ ≤ r / (1 - r)²`. -/
theorem koebe_growth {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hf0]
  set r : ℝ := ‖z‖
  have hr0 : 0 < r := norm_pos_iff.mpr hz0
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  set e : ℂ := z / (r : ℂ)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr0), div_self (ne_of_gt hr0)]
  have hze : (r : ℂ) * e = z := by dsimp [e]; exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (ne_of_gt hr0))
  constructor
  · -- Lower bound `r / (1 + r)² ≤ ‖f z‖`: if `‖f z‖ ≥ 1/4`, trivial since `r / (1 + r)² < 1/4`;
    -- otherwise `[0, f z] ⊆ ball 0 (1/4) ⊆ f '' 𝔻` by `koebe_quarter_ball`, pull back via `f⁻¹`!
    by_cases h14 : 1 / 4 ≤ ‖f z‖
    · have hlt : r / (1 + r) ^ 2 < 1 / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    · push Not at h14
      have himg_open : IsOpen (f '' Metric.ball 0 1) := by
        have han := hf.analyticOnNhd Metric.isOpen_ball
        have hnc : ¬ (∃ c : ℂ, ∀ w ∈ Metric.ball (0 : ℂ) 1, f w = c) := by
          rintro ⟨c, hc⟩
          have hev : f =ᶠ[𝓝 (0 : ℂ)] fun _ => c := Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hc
          exact one_ne_zero (by rw [← hf'0, hev.deriv_eq, deriv_const])
        exact (han.is_constant_or_isOpen (convex_ball 0 1).isPreconnected).resolve_left hnc
          (Metric.ball 0 1) Subset.rfl Metric.isOpen_ball
      have hbij : BijOn f (Metric.ball 0 1) (f '' Metric.ball 0 1) :=
        ⟨mapsTo_image f _, hinj, surjOn_image f _⟩
      obtain ⟨hfinv_diff, hfinv_left, hfinv_right, hfinv_mem⟩ :=
        differentiableOn_invFunOn_of_bijOn Metric.isOpen_ball himg_open hf hbij
      set g := Function.invFunOn f (Metric.ball 0 1)
      let γ : ℝ → ℂ := fun t => g ((t : ℂ) * f z)
      have hseg_sub : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * f z ∈ f '' Metric.ball 0 1 := fun t ht =>
        koebe_quarter_ball hf hinj hf0 hf'0 (by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg (f z)])
      have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball (0 : ℂ) 1 := fun t ht =>
        hfinv_mem _ (hseg_sub t ht)
      have hγ0 : γ 0 = 0 := by
        dsimp [γ]; rw [zero_mul]
        conv_lhs => rw [← hf0]
        exact hfinv_left 0 (Metric.mem_ball_self zero_lt_one)
      have hγ1 : γ 1 = z := by
        dsimp [γ]; rw [one_mul, hfinv_left z hz]
      have hγ_ne0 : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ≠ 0 := fun t ht h0 => by
        have h1 : f (γ t) = (t : ℂ) * f z := hfinv_right _ (hseg_sub t ⟨le_of_lt ht.1, ht.2⟩)
        rw [h0, hf0] at h1
        have hfz_ne : f z ≠ 0 := fun hf0' => hz0 (hinj hz (Metric.mem_ball_self zero_lt_one) (hf0'.trans hf0.symm))
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1)) hfz_ne h1.symm
      have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt γ (f z / deriv f (γ t)) t := fun t ht => by
        have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * f z) (f z) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (f z)
        have hg_at : HasDerivAt g (deriv g ((t : ℂ) * f z)) ((t : ℂ) * f z) :=
          (hfinv_diff.differentiableAt (himg_open.mem_nhds (hseg_sub t ht))).hasDerivAt
        have hf_at : HasDerivAt f (deriv f (γ t)) (γ t) :=
          (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hγ_ball t ht))).hasDerivAt
        have hcomp_id : HasDerivAt (fun w => f (g w)) 1 ((t : ℂ) * f z) :=
          (hasDerivAt_id _).congr_of_eventuallyEq
            (Filter.eventually_of_mem (himg_open.mem_nhds (hseg_sub t ht)) (fun w hw => hfinv_right w hw))
        have hmul : deriv f (γ t) * deriv g ((t : ℂ) * f z) = 1 :=
          (hf_at.comp ((t : ℂ) * f z) hg_at).unique hcomp_id
        have hdg : deriv g ((t : ℂ) * f z) = (deriv f (γ t))⁻¹ := eq_inv_of_mul_eq_one_right hmul
        have hcomp := (hg_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        rw [hdg] at hcomp
        simpa [γ, Function.comp_def, div_eq_mul_inv] using hcomp
      -- On `[ε, 1]` (`0 < ε < 1`), `d/dt [‖γ t‖ / (1 + ‖γ t‖)²] ≤ ‖f z‖`!
      have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 →
          r / (1 + r) ^ 2 - ‖γ ε‖ / (1 + ‖γ ε‖) ^ 2 ≤ (1 - ε) * ‖f z‖ := by
        intro ε hε0 hε1
        let Φ : ℝ → ℝ := fun t => ‖γ t‖ / (1 + ‖γ t‖) ^ 2
        have hΦ_deriv : ∀ t ∈ Icc ε 1, ∃ dΦ : ℝ, HasDerivAt Φ dΦ t ∧ dΦ ≤ ‖f z‖ := by
          intro t ht
          have ht_oc : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε0 ht.1, ht.2⟩
          have hγt_ne : γ t ≠ 0 := hγ_ne0 t ht_oc
          have hγt_d := hγ_deriv t ⟨le_of_lt ht_oc.1, ht_oc.2⟩
          have hnorm_d : HasDerivAt (fun s : ℝ => ‖γ s‖)
              (‖γ t‖⁻¹ * (star (γ t) * (f z / deriv f (γ t))).re) t := by
            have h1 := (s6_hasFDerivAt_norm_complex hγt_ne).comp_hasDerivAt t hγt_d
            simpa [Function.comp_def, smul_eq_mul] using h1
          set u := ‖γ t‖
          have hu1 : u < 1 := mem_ball_zero_iff.mp (hγ_ball t ⟨le_of_lt ht_oc.1, ht_oc.2⟩)
          have h1pu : 0 < 1 + u := by positivity
          have hq_d : HasDerivAt (fun x : ℝ => x / (1 + x) ^ 2) ((1 - u) / (1 + u) ^ 3) u := by
            have h1 := (hasDerivAt_id' u).fun_div (((hasDerivAt_id' u).const_add 1).fun_pow 2) (pow_ne_zero 2 (ne_of_gt h1pu))
            convert h1 using 1
            field_simp [ne_of_gt h1pu]; ring
          have hΦ_d : HasDerivAt Φ (((1 - u) / (1 + u) ^ 3) * (u⁻¹ * (star (γ t) * (f z / deriv f (γ t))).re)) t := by
            simpa [Φ, Function.comp_def] using hq_d.comp t hnorm_d
          refine ⟨((1 - u) / (1 + u) ^ 3) * (‖γ t‖⁻¹ * (star (γ t) * (f z / deriv f (γ t))).re),
            hΦ_d, ?_⟩
          have hnorm_slope_le : ‖γ t‖⁻¹ * (star (γ t) * (f z / deriv f (γ t))).re ≤ ‖f z‖ / ‖deriv f (γ t)‖ := by
            have h1 := Complex.re_le_norm (star (γ t) * (f z / deriv f (γ t)))
            rw [norm_mul, norm_star, norm_div] at h1
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (norm_nonneg (γ t)))
            rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hγt_ne), one_mul] at h2
            exact h2
          have hdist := (koebe_distortion hf hinj hf0 hf'0 (hγ_ball t ⟨le_of_lt ht_oc.1, ht_oc.2⟩)).1
          have hcoef_nn : 0 ≤ (1 - u) / (1 + u) ^ 3 := div_nonneg (by linarith) (by positivity)
          have hfz'_pos : 0 < ‖deriv f (γ t)‖ := norm_pos_iff.mpr (deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj _ (hγ_ball t ⟨le_of_lt ht_oc.1, ht_oc.2⟩))
          calc ((1 - u) / (1 + u) ^ 3) * (‖γ t‖⁻¹ * (star (γ t) * (f z / deriv f (γ t))).re)
              ≤ ((1 - u) / (1 + u) ^ 3) * (‖f z‖ / ‖deriv f (γ t)‖) := mul_le_mul_of_nonneg_left hnorm_slope_le hcoef_nn
            _ ≤ ‖deriv f (γ t)‖ * (‖f z‖ / ‖deriv f (γ t)‖) :=
                mul_le_mul_of_nonneg_right hdist (div_nonneg (norm_nonneg _) (le_of_lt hfz'_pos))
            _ = ‖f z‖ := mul_div_cancel₀ _ (ne_of_gt hfz'_pos)
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc ε 1)
          (fun t ht => ((hasDerivAt_const t (‖f z‖)).mul_const t |> fun _ =>
            (((hasDerivAt_id t).const_mul ‖f z‖).sub (hΦ_deriv t ht).choose_spec.1).continuousAt.continuousWithinAt))
          (fun t ht => by
            rw [interior_Icc] at ht
            exact ((((hasDerivAt_id t).const_mul ‖f z‖).sub
              (hΦ_deriv t (Ioo_subset_Icc_self ht)).choose_spec.1).differentiableAt.differentiableWithinAt))
          (fun t ht => by
            rw [interior_Icc] at ht
            have hd := (((hasDerivAt_id t).const_mul ‖f z‖).sub
              (hΦ_deriv t (Ioo_subset_Icc_self ht)).choose_spec.1).deriv
            rw [hd]; linarith [(hΦ_deriv t (Ioo_subset_Icc_self ht)).choose_spec.2])
        have hle := hmono (left_mem_Icc.mpr (le_of_lt hε1)) (right_mem_Icc.mpr (le_of_lt hε1)) (le_of_lt hε1)
        dsimp [Φ] at hle
        rw [hγ1] at hle
        linarith
      have hγ_cont0 : ContinuousAt γ 0 := (hγ_deriv 0 ⟨le_rfl, zero_le_one⟩).continuousAt
      have hlimL : Tendsto (fun ε : ℝ => r / (1 + r) ^ 2 - ‖γ ε‖ / (1 + ‖γ ε‖) ^ 2) (𝓝[>] 0)
          (𝓝 (r / (1 + r) ^ 2)) := by
        have hc : ContinuousAt (fun t : ℝ => r / (1 + r) ^ 2 - ‖γ t‖ / (1 + ‖γ t‖) ^ 2) 0 :=
          continuousAt_const.sub (hγ_cont0.norm.div ((continuousAt_const.add hγ_cont0.norm).pow 2)
            (by rw [hγ0, norm_zero]; norm_num))
        simpa [hγ0] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hlimR : Tendsto (fun ε : ℝ => (1 - ε) * ‖f z‖) (𝓝[>] 0) (𝓝 ‖f z‖) := by
        have hc : Continuous (fun ε : ℝ => (1 - ε) * ‖f z‖) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hlimL hlimR
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε => hstep ε hε.1 hε.2)
  · -- Upper bound `‖f z‖ ≤ r / (1 - r)²`: integrate `‖deriv f (t e)‖ ≤ (1 + t) / (1 - t)³` on `[0, r]`!
    have hpath_d : ∀ t ∈ Icc 0 r, HasDerivAt (fun s : ℝ => f ((s : ℂ) * e)) (deriv f ((t : ℂ) * e) * e) t := by
      intro t ht
      have hte_ball : (t : ℂ) * e ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, he_norm, mul_one]
        exact lt_of_le_of_lt ht.2 hr1
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * e) e t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const e
      have h1 := ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hte_ball)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
      exact h1.congr_deriv (by change e * deriv f ((t : ℂ) * e) = deriv f ((t : ℂ) * e) * e; ring)
    have hcont_d : ContinuousOn (fun t : ℝ => deriv f ((t : ℂ) * e) * e) (Icc 0 r) :=
      ((hf.deriv Metric.isOpen_ball).continuousOn.comp
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) (fun t ht => by
          change (t : ℂ) * e ∈ Metric.ball (0 : ℂ) 1
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, he_norm, mul_one]
          exact lt_of_le_of_lt ht.2 hr1)).mul continuousOn_const
    have hftc : f z = ∫ t in (0 : ℝ)..r, deriv f ((t : ℂ) * e) * e := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => hpath_d t (by rwa [Set.uIcc_of_le (le_of_lt hr0)] at ht))
        (hcont_d.intervalIntegrable_of_Icc (le_of_lt hr0))
      rw [hze, Complex.ofReal_zero, zero_mul, hf0, sub_zero] at h1
      exact h1.symm
    have hnorm_le : ‖f z‖ ≤ ∫ t in (0 : ℝ)..r, (1 + t) / (1 - t) ^ 3 := by
      rw [hftc]
      refine le_trans (intervalIntegral.norm_integral_le_integral_norm (le_of_lt hr0)) ?_
      refine intervalIntegral.integral_mono_on (le_of_lt hr0)
        (hcont_d.norm.intervalIntegrable_of_Icc (le_of_lt hr0))
        ((((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).div
          (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).pow 3)
          (fun t ht => pow_ne_zero 3 (by change 1 - t ≠ 0; linarith [ht.2]))).intervalIntegrable_of_Icc (le_of_lt hr0)) ?_
      intro t ht
      have hte_ball : (t : ℂ) * e ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, he_norm, mul_one]
        exact lt_of_le_of_lt ht.2 hr1
      rw [norm_mul, he_norm, mul_one]
      have hd := (koebe_distortion hf hinj hf0 hf'0 hte_ball).2
      rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, he_norm, mul_one] at hd
    have hint_eq : ∫ t in (0 : ℝ)..r, (1 + t) / (1 - t) ^ 3 = r / (1 - r) ^ 2 := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) r,
          HasDerivAt (fun s : ℝ => s / (1 - s) ^ 2) ((1 + t) / (1 - t) ^ 3) t := fun t ht => by
        rw [Set.uIcc_of_le (le_of_lt hr0)] at ht
        have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
        have h1 := (hasDerivAt_id' t).fun_div (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_pow 2)
          (pow_ne_zero 2 h1mt)
        convert h1 using 1; field_simp [h1mt]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((((continuousOn_const (c := (1 : ℝ))).add continuousOn_id).div (((continuousOn_const (c := (1 : ℝ))).sub continuousOn_id).pow 3)
          (fun t ht => pow_ne_zero 3 (by change 1 - t ≠ 0; linarith [ht.2]))).intervalIntegrable_of_Icc (le_of_lt hr0))]
      simp
    linarith

/-- Stolz-cone distortion comparison: for any injective holomorphic `f : 𝔻 → ℂ` and any two points
    `z, w ∈ 𝔻` with pseudohyperbolic distance `‖(z - w) / (1 - star w * z)‖ ≤ θ < 1`,
    `(1 - θ) / (1 + θ)³ * ((1 - ‖w‖²) * ‖deriv f w‖) ≤ (1 - ‖z‖²) * ‖deriv f z‖`. -/
theorem koebe_hyperbolic_distortion {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hinj : InjOn f (Metric.ball 0 1))
    {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    let ζ := mobiusDisk w z
    ((1 - ‖ζ‖) ^ 2 / (1 + ‖ζ‖) ^ 2) * ((1 - ‖w‖ ^ 2) * ‖deriv f w‖) ≤
      (1 - ‖z‖ ^ 2) * ‖deriv f z‖ := by
  intro ζ
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1mw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hfw'_ne : deriv f w ≠ 0 := deriv_ne_zero_of_injOn Metric.isOpen_ball hf hinj w hw
  have hscale_ne : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv f w ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt h1mw2)) hfw'_ne
  let τ : ℂ → ℂ := fun u => (u + w) / (1 + star w * u)
  have hτ_den : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 + star w * u ≠ 0 := fun u hu => by
    simpa [sub_neg_eq_add] using mobiusDisk_denom_ne_zero (a := -w) (z := u) (by simpa using hw1) (le_of_lt (mem_ball_zero_iff.mp hu))
  have hτ_maps : MapsTo τ (Metric.ball 0 1) (Metric.ball 0 1) := fun u hu =>
    mem_ball_zero_iff.mpr (by simpa [mobiusDisk, sub_neg_eq_add, τ] using mobiusDisk_norm_lt_one (a := -w) (z := u) (by simpa using hw1) (mem_ball_zero_iff.mp hu))
  have hτ_diff : DifferentiableOn ℂ τ (Metric.ball 0 1) := fun u hu =>
    ((differentiableAt_id.add (differentiableAt_const w)).div
      ((differentiableAt_const 1).add ((differentiableAt_const (star w)).mul differentiableAt_id))
      (hτ_den u hu)).differentiableWithinAt
  have hτ_inj : InjOn τ (Metric.ball 0 1) := fun u₁ hu₁ u₂ hu₂ heq => by
    have h1 := mobiusDisk_inv (a := -w) (z := u₁) (by simpa using hw1) (mem_ball_zero_iff.mp hu₁)
    have h2 := mobiusDisk_inv (a := -w) (z := u₂) (by simpa using hw1) (mem_ball_zero_iff.mp hu₂)
    have heq' : mobiusDisk (-w) u₁ = mobiusDisk (-w) u₂ := by simpa [mobiusDisk, sub_neg_eq_add, τ] using heq
    rw [← h1, ← h2, heq']
  let F : ℂ → ℂ := fun u => (f (τ u) - f w) / (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv f w)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    ((hf.comp hτ_diff hτ_maps).sub (differentiableOn_const _)).div_const _
  have hF_inj : InjOn F (Metric.ball 0 1) := fun u₁ hu₁ u₂ hu₂ heq =>
    hτ_inj hu₁ hu₂ (hinj (hτ_maps hu₁) (hτ_maps hu₂) (sub_left_inj.mp ((div_left_inj' hscale_ne).mp heq)))
  have hF0 : F 0 = 0 := by simp [F, τ]
  have hτ_d : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      deriv τ u = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 + star w * u) ^ 2 := fun u hu => by
    have hd := ((hasDerivAt_id' u).add_const w).fun_div
      (((hasDerivAt_id' u).const_mul (star w)).const_add 1) (hτ_den u hu)
    dsimp only [τ]; rw [hd.deriv]
    have hws : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have : (1 : ℂ) * (1 + star w * u) - (u + w) * (star w * 1) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow] at hws
      push_cast; linear_combination -hws
    rw [this]
  have hF_d : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      deriv F u = (deriv f (τ u) / deriv f w) / (1 + star w * u) ^ 2 := fun u hu => by
    have hτ_at : HasDerivAt τ (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 + star w * u) ^ 2) u := by
      rw [← hτ_d u hu]; exact (hτ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu)).hasDerivAt
    have hf_at : HasDerivAt f (deriv f (τ u)) (τ u) :=
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hτ_maps hu))).hasDerivAt
    have h1 : HasDerivAt F
        (deriv f (τ u) * (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) / (1 + star w * u) ^ 2) /
          (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv f w)) u :=
      ((hf_at.comp u hτ_at).sub_const (f w)).div_const (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) * deriv f w)
    rw [h1.deriv]
    have h1c : ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1mw2)
    rw [mul_div_assoc', div_div, mul_comm (deriv f (τ u)), mul_comm ((1 + star w * u) ^ 2),
      mul_assoc ((1 - ‖w‖ ^ 2 : ℝ) : ℂ), mul_div_mul_left _ _ h1c, ← div_div]
  have hF'0 : deriv F 0 = 1 := by
    rw [hF_d 0 (Metric.mem_ball_self zero_lt_one)]; simp [τ, div_self hfw'_ne]
  have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (mobiusDisk_norm_lt_one hw1 hz1)
  have hτζ : τ ζ = z := by
    have h1 := mobiusDisk_inv hw1 hz1
    simpa [mobiusDisk, sub_neg_eq_add, τ, ζ] using h1
  have hdist := (koebe_distortion hF_diff hF_inj hF0 hF'0 hζ_ball).1
  -- Identity `(1 - ‖z‖²) = (1 - ‖w‖²) * (1 - ‖ζ‖²) / ‖1 + star w * ζ‖²`!
  have h1mz2 : 1 - ‖z‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖ζ‖ ^ 2) / ‖1 + star w * ζ‖ ^ 2 := by
    have hd := hτ_den ζ hζ_ball
    rw [← hτζ]; dsimp [τ]
    rw [norm_div, div_pow, one_sub_div (sq_pos_of_pos (norm_pos_iff.mpr (by simpa [Complex.star_def] using hd))).ne']
    congr 1
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hnorm_F' : (1 - ‖ζ‖ ^ 2) * ‖deriv F ζ‖ =
      ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) / ((1 - ‖w‖ ^ 2) * ‖deriv f w‖) := by
    rw [hF_d ζ hζ_ball, hτζ, norm_div, norm_div, norm_pow, h1mz2]
    have hd := (sq_pos_of_pos (norm_pos_iff.mpr (hτ_den ζ hζ_ball))).ne'
    field_simp [ne_of_gt h1mw2, norm_ne_zero_iff.mpr hfw'_ne, hd]
  have hstep1 : (1 - ‖ζ‖) ^ 2 / (1 + ‖ζ‖) ^ 2 ≤ (1 - ‖ζ‖ ^ 2) * ‖deriv F ζ‖ := by
    have h1 : (1 - ‖ζ‖ ^ 2) * ((1 - ‖ζ‖) / (1 + ‖ζ‖) ^ 3) = (1 - ‖ζ‖) ^ 2 / (1 + ‖ζ‖) ^ 2 := by
      have h1p : 1 + ‖ζ‖ ≠ 0 := by linarith [norm_nonneg ζ]
      field_simp [h1p]; ring
    rw [← h1]
    exact mul_le_mul_of_nonneg_left hdist (by nlinarith [mem_ball_zero_iff.mp hζ_ball, norm_nonneg ζ])
  rw [hnorm_F', le_div_iff₀ (mul_pos h1mw2 (norm_pos_iff.mpr hfw'_ne))] at hstep1
  exact hstep1

/-! ### Part 6: Compactness of the Schlicht Class `𝒮` -/

/-- Local uniform convergence of derivatives for a locally uniformly convergent sequence of
    holomorphic functions on an open set `U ⊆ ℂ` (via Cauchy's integral formula on circles). -/
theorem tendstoLocallyUniformlyOn_deriv {U : Set ℂ} (hU : IsOpen U)
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hlim : TendstoLocallyUniformlyOn f g atTop U) :
    TendstoLocallyUniformlyOn (fun n => deriv (f n)) (deriv g) atTop U := by
  have hg : DifferentiableOn ℂ g U := hlim.differentiableOn (Eventually.of_forall hf) hU
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hKcomp
  -- Cover compact `K` by finitely many balls `ball z (r_z)` with `closedBall z (2 r_z) ⊆ U`!
  have hex_r : ∀ z ∈ K, ∃ r > 0, Metric.closedBall z (2 * r) ⊆ U := by
    intro z hz
    obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hKU hz))
    exact ⟨R / 3, by positivity, Metric.closedBall_subset_ball (by linarith) |>.trans hball⟩
  choose r hr_pos hr_sub using fun z (hz : z ∈ K) => hex_r z hz
  let r0 : ℂ → ℝ := fun z => if hz : z ∈ K then r z hz else 1
  have hr0_eq : ∀ z (hz : z ∈ K), r0 z = r z hz := fun z hz => dif_pos hz
  have hcov : K ⊆ ⋃ z ∈ K, Metric.ball z (r0 z) := fun z hz =>
    mem_biUnion hz (by rw [hr0_eq z hz]; exact Metric.mem_ball_self (hr_pos z hz))
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := hKcomp.elim_finite_subcover_image (fun z _ => Metric.isOpen_ball) hcov
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- On each ball `ball z (r z hz)`, Cauchy's estimate on `sphere w (r z hz)` gives `‖f_n' w - g' w‖ ≤ (1 / r) * sup_{closedBall z (2 r)} ‖f_n - g‖`!
  have hball_ev : ∀ z ∈ S,
      ∀ᶠ n in atTop, ∀ w ∈ Metric.ball z (r0 z), dist (deriv g w) (deriv (f n) w) < ε := by
    intro z hzS
    have hz : z ∈ K := hS_sub hzS
    rw [hr0_eq z hz]
    set ρ := r z hz
    have hρ : 0 < ρ := hr_pos z hz
    have hcb_sub : Metric.closedBall z (2 * ρ) ⊆ U := hr_sub z hz
    have huni := Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim _ hcb_sub (isCompact_closedBall z (2 * ρ)))
      (ε * ρ / 2) (by positivity)
    filter_upwards [huni] with n hn w hw
    have hw_cb : Metric.closedBall w ρ ⊆ Metric.closedBall z (2 * ρ) := by
      intro u hu
      rw [Metric.mem_closedBall] at hu ⊢
      have h1 : dist w z < ρ := Metric.mem_ball.mp hw
      linarith [dist_triangle u w z]
    have hcauchy : deriv (f n - g) w =
        (2 * Real.pi * Complex.I)⁻¹ * ∮ u in C(w, ρ), (u - w) ^ (-(2 : ℤ)) • (f n u - g u) := by
      have h1 := Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
        hU (hw_cb.trans hcb_sub) ((hf n).sub hg) (Metric.mem_ball_self hρ)
      simpa [zpow_neg, zpow_two, smul_eq_mul] using h1.symm
    have hderiv_sub : deriv (f n - g) w = deriv (f n) w - deriv g w :=
      ((hf n).differentiableAt (hU.mem_nhds (hcb_sub (hw_cb (Metric.mem_closedBall_self hρ.le))))).hasDerivAt.sub
        (hg.differentiableAt (hU.mem_nhds (hcb_sub (hw_cb (Metric.mem_closedBall_self hρ.le))))).hasDerivAt |>.deriv
    rw [dist_eq_norm, norm_sub_rev, ← hderiv_sub, hcauchy, norm_mul, norm_inv, norm_mul,
      norm_mul, norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos),
      Complex.norm_I, mul_one]
    have hci_le : ‖∮ u in C(w, ρ), (u - w) ^ (-(2 : ℤ)) • (f n u - g u)‖ ≤
        2 * Real.pi * ρ * (ρ⁻¹ ^ 2 * (ε * ρ / 2)) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hρ) (fun u hu => ?_)
      have hu_norm : ‖u - w‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hu
      have hu_cb : u ∈ Metric.closedBall z (2 * ρ) := hw_cb (Metric.sphere_subset_closedBall hu)
      have hfg_lt : ‖f n u - g u‖ < ε * ρ / 2 := by
        simpa [dist_eq_norm, norm_sub_rev] using hn u hu_cb
      rw [smul_eq_mul, norm_mul, norm_zpow, hu_norm, zpow_neg, zpow_two, ← sq, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (le_of_lt hfg_lt) (by positivity)
    have hstep := mul_le_mul_of_nonneg_left hci_le (inv_nonneg.mpr (by positivity : 0 ≤ 2 * Real.pi))
    have halg : (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (ρ⁻¹ ^ 2 * (ε * ρ / 2))) = ε / 2 := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hρ]
    linarith
  have hall : ∀ᶠ n in atTop, ∀ z ∈ hS_fin.toFinset,
      ∀ w ∈ Metric.ball z (r0 z), dist (deriv g w) (deriv (f n) w) < ε :=
    (Filter.eventually_all_finset hS_fin.toFinset).mpr fun z hz =>
      hball_ev z (hS_fin.mem_toFinset.mp hz)
  filter_upwards [hall] with n hn w hwK
  obtain ⟨z, hzS, hwB⟩ := mem_iUnion₂.mp (hS_cov hwK)
  exact hn z (hS_fin.mem_toFinset.mpr hzS) w hwB

/-- **Compactness of the Schlicht Class `𝒮`:** Every sequence `f_n : 𝔻 → ℂ` of injective
    holomorphic functions with `f_n 0 = 0` and `deriv (f_n) 0 = 1` admits a subsequence converging
    locally uniformly (together with derivatives) to an injective holomorphic `f : 𝔻 → ℂ` with
    `f 0 = 0` and `deriv f 0 = 1`. -/
theorem schlicht_compactness (f : ℕ → ℂ → ℂ)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (Metric.ball 0 1))
    (hinj : ∀ n, InjOn (f n) (Metric.ball 0 1))
    (hf0 : ∀ n, f n 0 = 0) (hf'0 : ∀ n, deriv (f n) 0 = 1) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ),
      StrictMono φ ∧
      DifferentiableOn ℂ g (Metric.ball 0 1) ∧
      InjOn g (Metric.ball 0 1) ∧
      g 0 = 0 ∧ deriv g 0 = 1 ∧
      TendstoLocallyUniformlyOn (fun k => f (φ k)) g atTop (Metric.ball 0 1) ∧
      TendstoLocallyUniformlyOn (fun k => deriv (f (φ k))) (deriv g) atTop (Metric.ball 0 1) := by
  -- Diagonal Montel extraction over the exhausting discs `ball 0 (1 - 1 / (m + 2))` using `koebe_growth`!
  let rad : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 2)
  have hrad_pos : ∀ m, 0 < rad m := fun m => by
    dsimp [rad]
    have : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hrad_lt1 : ∀ m, rad m < 1 := fun m => by dsimp [rad]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
  have hrad_mono : ∀ m, rad m ≤ rad (m + 1) := fun m => by
    dsimp [rad]
    have : 1 / (((m + 1 : ℕ) : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    linarith
  have hbound_rad : ∀ m n, ∀ z ∈ Metric.ball (0 : ℂ) (rad m), ‖f n z‖ ≤ rad m / (1 - rad m) ^ 2 := by
    intro m n z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (le_of_lt (hrad_lt1 m)) hz
    have hgr := (koebe_growth (hf n) (hinj n) (hf0 n) (hf'0 n) hz1).2
    have hzn : ‖z‖ ≤ rad m := le_of_lt (mem_ball_zero_iff.mp hz)
    have h1mr : 0 < 1 - rad m := by linarith [hrad_lt1 m]
    have h1mz : 0 < 1 - ‖z‖ := by linarith [hzn]
    refine le_trans hgr (div_le_div₀ (le_of_lt (hrad_pos m)) hzn (sq_pos_of_pos h1mr)
      (pow_le_pow_left₀ (le_of_lt h1mr) (by linarith) 2))
  -- Build nested subsequences `sub m` on `ball 0 (rad m)` via `montel_subseq`!
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (g_m : ℂ → ℂ), StrictMono τ ∧ DifferentiableOn ℂ g_m (Metric.ball 0 (rad m)) ∧
        TendstoLocallyUniformlyOn (fun k => f (ψ (τ k))) g_m atTop (Metric.ball 0 (rad m)) := by
    intro m ψ _
    obtain ⟨τ, g_m, hτ, hg_m, _, hloc⟩ := montel_subseq Metric.isOpen_ball
      (div_nonneg (le_of_lt (hrad_pos m)) (sq_nonneg _)) (fun k => f (ψ k))
      (fun k => (hf (ψ k)).mono (Metric.ball_subset_ball (le_of_lt (hrad_lt1 m))))
      (fun k z hz => hbound_rad m (ψ k) z hz)
    exact ⟨τ, g_m, hτ, hg_m, hloc⟩
  -- Define the exact recursive extraction tower `T : ℕ → ...`!
  let T : ∀ m : ℕ, {p : (ℕ → ℕ) × (ℂ → ℂ) // StrictMono p.1 ∧ DifferentiableOn ℂ p.2 (Metric.ball 0 (rad m)) ∧
      TendstoLocallyUniformlyOn (fun k => f (p.1 k)) p.2 atTop (Metric.ball 0 (rad m))} :=
    Nat.rec
      (let h := hstep 0 id strictMono_id
       ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1,
        h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2⟩)
      (fun m prev =>
        let h := hstep (m + 1) prev.1.1 prev.2.1
        ⟨(prev.1.1 ∘ h.choose, h.choose_spec.choose), prev.2.1.comp h.choose_spec.choose_spec.1,
         h.choose_spec.choose_spec.2.1, h.choose_spec.choose_spec.2.2⟩)
  have hT_sub : ∀ m n, m ≤ n → ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ k, (T n).1.1 k = (T m).1.1 (τ k) := by
    intro m n hmn
    induction hmn with
    | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | @step n' _ ih =>
      rcases ih with ⟨τ₁, hτ₁, heq₁⟩
      let h := hstep (n' + 1) (T n').1.1 (T n').2.1
      refine ⟨τ₁ ∘ h.choose, hτ₁.comp h.choose_spec.choose_spec.1, fun k => ?_⟩
      change (T n').1.1 (h.choose k) = (T m).1.1 (τ₁ (h.choose k))
      exact heq₁ (h.choose k)
  let φ : ℕ → ℕ := fun n => (T n).1.1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨τ, hτ, heq⟩ := hT_sub n (n + 1) (Nat.le_succ n)
    have h1 : φ (n + 1) = (T n).1.1 (τ (n + 1)) := heq (n + 1)
    rw [h1]
    exact (T n).2.1 (lt_of_lt_of_le (Nat.lt_succ_self n) (hτ.id_le (n + 1)))
  have hdiag_lim : ∀ m, TendstoLocallyUniformlyOn (fun k => f (φ k)) (T m).1.2 atTop (Metric.ball 0 (rad m)) := by
    intro m
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK hKcomp
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hm := Metric.tendstoUniformlyOn_iff.mp
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp (T m).2.2.2 K hK hKcomp) ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hm
    filter_upwards [Filter.eventually_ge_atTop (max m N)] with k hk z hz
    have hmk : m ≤ k := le_trans (le_max_left m N) hk
    have hNk : N ≤ k := le_trans (le_max_right m N) hk
    obtain ⟨τ, hτ, heq⟩ := hT_sub m k hmk
    have hφk : φ k = (T m).1.1 (τ k) := heq k
    rw [hφk]
    exact hN (τ k) (le_trans hNk (hτ.id_le k)) z hz
  have hcover_D : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∃ m : ℕ, z ∈ Metric.ball (0 : ℂ) (rad m) := by
    intro z hz
    have h1mz : 0 < 1 - ‖z‖ := by linarith [mem_ball_zero_iff.mp hz]
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt h1mz
    refine ⟨m, mem_ball_zero_iff.mpr ?_⟩
    dsimp [rad]
    have : 1 / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith
  let g : ℂ → ℂ := fun z => if hz : z ∈ Metric.ball (0 : ℂ) 1 then (T (hcover_D z hz).choose).1.2 z else 0
  have hg_eq : ∀ m, ∀ z ∈ Metric.ball (0 : ℂ) (rad m), g z = (T m).1.2 z := by
    intro m z hz
    have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (le_of_lt (hrad_lt1 m)) hz
    let m' := (hcover_D z hz1).choose
    have hzm' : z ∈ Metric.ball (0 : ℂ) (rad m') := (hcover_D z hz1).choose_spec
    have h1 := (hdiag_lim m).tendsto_at hz
    have h2 := (hdiag_lim m').tendsto_at hzm'
    simp only [g, hz1, ↓reduceDIte]
    exact tendsto_nhds_unique h2 h1
  have hloc : TendstoLocallyUniformlyOn (fun k => f (φ k)) g atTop (Metric.ball 0 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball]
    intro K hK hKcomp
    have hcov : K ⊆ ⋃ m, Metric.ball (0 : ℂ) (rad m) := fun z hz => mem_iUnion.mpr (hcover_D z (hK hz))
    obtain ⟨S, hS⟩ := hKcomp.elim_finite_subcover (fun m => Metric.ball (0 : ℂ) (rad m))
      (fun _ => Metric.isOpen_ball) hcov
    let mmax : ℕ := S.sup id
    have hK_sub : K ⊆ Metric.ball (0 : ℂ) (rad mmax) := by
      intro z hz
      obtain ⟨m, hmS, hzm⟩ := mem_iUnion₂.mp (hS hz)
      have hle : m ≤ mmax := Finset.le_sup (f := id) hmS
      have hrad_le : rad m ≤ rad mmax := monotone_nat_of_le_succ hrad_mono hle
      exact Metric.ball_subset_ball hrad_le hzm
    have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp
      (hdiag_lim mmax) K hK_sub hKcomp
    exact huni.congr_right fun z hz => (hg_eq mmax z (hK_sub hz)).symm
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hloc.differentiableOn (Eventually.of_forall fun k => hf (φ k)) Metric.isOpen_ball
  have hloc_deriv : TendstoLocallyUniformlyOn (fun k => deriv (f (φ k))) (deriv g) atTop (Metric.ball 0 1) :=
    tendstoLocallyUniformlyOn_deriv Metric.isOpen_ball (fun k => hf (φ k)) hloc
  have hg0 : g 0 = 0 := by
    have h1 := hloc.tendsto_at (Metric.mem_ball_self zero_lt_one)
    have h2 : Tendsto (fun k => f (φ k) 0) atTop (𝓝 0) := by simp [hf0]
    exact tendsto_nhds_unique h1 h2
  have hg'0 : deriv g 0 = 1 := by
    have h1 := hloc_deriv.tendsto_at (Metric.mem_ball_self zero_lt_one)
    have h2 : Tendsto (fun k => deriv (f (φ k)) 0) atTop (𝓝 1) := by simp [hf'0]
    exact tendsto_nhds_unique h1 h2
  have hg_nc : ∃ z₁ ∈ Metric.ball (0 : ℂ) 1, ∃ z₂ ∈ Metric.ball (0 : ℂ) 1, g z₁ ≠ g z₂ := by
    by_contra hall; push Not at hall
    have hev : g =ᶠ[𝓝 (0 : ℂ)] fun _ => g 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one)
        (fun z hz => hall z hz 0 (Metric.mem_ball_self zero_lt_one))
    exact one_ne_zero (by rw [← hg'0, hev.deriv_eq, deriv_const])
  have hg_inj : InjOn g (Metric.ball 0 1) :=
    hurwitz_injOn Metric.isOpen_ball (convex_ball 0 1).isPreconnected (fun k => f (φ k)) g
      (fun k => hf (φ k)) (fun k => hinj (φ k)) hloc hg_nc
  exact ⟨φ, g, hφ_mono, hg_diff, hg_inj, hg0, hg'0, hloc, hloc_deriv⟩

/-! ### Part 7: Proposition 4.2 (`prop:escape`, Nontangential Escape at Boundary Singularities) -/

/-- A boundary point `A ∈ 𝕋` is a singularity of `f` on `𝔻` if `f` admits no holomorphic
    continuation to `𝔻 ∪ ball A ε` for any `ε > 0`. -/
def IsBoundarySingularity (f : ℂ → ℂ) (A : ℂ) : Prop :=
  ‖A‖ = 1 ∧ ∀ (ε : ℝ) (g : ℂ → ℂ), 0 < ε →
    DifferentiableOn ℂ g (Metric.ball 0 1 ∪ Metric.ball A ε) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, g z = f z) → False

set_option maxHeartbeats 1200000 in
/-- **Proposition 4.2 (`prop:escape`, Nontangential Escape at Boundary Singularities):**
    Along any normalized first-inverse-unit sequence `P_k` of degrees `d_k → ∞` with
    `d_k * D(P_k) ≤ J` and local inverse branches `f_k → f` locally uniformly on `𝔻`:
    1. Every boundary singularity `A` of `f` obeys `(1 - t) * ‖deriv f (t A)‖ ≥ 3 / (25 J)` on `(0, 1)`;
    2. For every boundary singularity `A` and every Stolz cone `{z ∈ 𝔻 | ‖z - A‖ ≤ M (1 - ‖z‖)}`,
       `‖f z‖ → ∞` as `z → A` within the Stolz cone;
    3. Every cluster point `A ∈ 𝕋` of first singular targets `v_k` of `f_k` is a boundary
       singularity of `f` (in particular, the singular set of `f` is nonempty!). -/
theorem prop_4_2_nontangential_escape
    (d : ℕ → ℕ) (P : ℕ → ℂ[X]) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) (J : ℝ)
    (hJ : 0 < J)
    (hd2 : ∀ k, 2 ≤ d k)
    (hd_inf : Tendsto (fun k => (d k : ℝ)) atTop atTop)
    (hnorm : ∀ k, IsNormalized (d k) (P k))
    (hinv : ∀ k, IsFirstInverseBranch (P k) (f k) 1)
    (hD_le : ∀ k, (d k : ℝ) * dualSmaleD0 (P k) ≤ J)
    (hlim : TendstoLocallyUniformlyOn f g atTop (Metric.ball 0 1)) :
    (∀ A : ℂ, IsBoundarySingularity g A → ∀ t : ℝ, 0 < t → t < 1 →
      3 / (25 * J) ≤ (1 - t) * ‖deriv g ((t : ℂ) * A)‖) ∧
    (∀ A : ℂ, IsBoundarySingularity g A → ∀ M : ℝ, 1 ≤ M →
      Tendsto (fun z => ‖g z‖)
        (𝓝[{z ∈ Metric.ball (0 : ℂ) 1 | ‖z - A‖ ≤ M * (1 - ‖z‖)}] A) atTop) ∧
    (∀ (v c₁ : ℕ → ℂ) (A : ℂ),
      (∀ k, IsFirstSingularTarget (P k) (f k) 1 (v k) (c₁ k)) →
      Tendsto v atTop (𝓝 A) → IsBoundarySingularity g A) := by
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    hlim.differentiableOn (Eventually.of_forall fun k => (hinv k).2.1) Metric.isOpen_ball
  have hlim_d : TendstoLocallyUniformlyOn (fun k => deriv (f k)) (deriv g) atTop (Metric.ball 0 1) :=
    tendstoLocallyUniformlyOn_deriv Metric.isOpen_ball (fun k => (hinv k).2.1) hlim
  have hf_inj : ∀ k, InjOn (f k) (Metric.ball 0 1) := fun k w₁ hw₁ w₂ hw₂ heq => by
    rw [← (hinv k).2.2.2.1 w₁ hw₁, ← (hinv k).2.2.2.1 w₂ hw₂, heq]
  have hf'0 : ∀ k, deriv (f k) 0 = 1 := fun k => by
    have hf_at : HasDerivAt (f k) (deriv (f k) 0) 0 :=
      ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
    have hcomp : HasDerivAt (fun w => (P k).eval (f k w)) ((P k).derivative.eval 0 * deriv (f k) 0) 0 := by
      have h1 := ((P k).hasDerivAt (f k 0)).comp (0 : ℂ) hf_at
      rw [(hinv k).2.2.1] at h1
      exact h1
    have hid : HasDerivAt (fun w => (P k).eval (f k w)) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (fun w hw => (hinv k).2.2.2.1 w hw))
    have h1 := hcomp.unique hid; rwa [(hnorm k).2.2, one_mul] at h1
  have hg0 : g 0 = 0 := tendsto_nhds_unique (hlim.tendsto_at (Metric.mem_ball_self zero_lt_one))
    (by simp [fun k => (hinv k).2.2.1])
  have hg'0 : deriv g 0 = 1 := tendsto_nhds_unique (hlim_d.tendsto_at (Metric.mem_ball_self zero_lt_one))
    (by simp [hf'0])
  have hg_inj : InjOn g (Metric.ball 0 1) := by
    refine hurwitz_injOn Metric.isOpen_ball (convex_ball 0 1).isPreconnected f g
      (fun k => (hinv k).2.1) hf_inj hlim ?_
    by_contra hall; push Not at hall
    have hev : g =ᶠ[𝓝 (0 : ℂ)] fun _ => g 0 :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one)
        (fun z hz => hall z hz 0 (Metric.mem_ball_self zero_lt_one))
    exact one_ne_zero (by rw [← hg'0, hev.deriv_eq, deriv_const])
  -- Shared local-mass lower bound lemma: if at `w = t A` (`t ∈ (0, 1)`, `‖A‖ = 1`), the recentered
  -- first inverse radii `r_k` of `P_k` at `b_k = f_k(t A)` satisfy `r_k → 1 - t`, then `(1 - t) ‖g'(t A)‖ ≥ 3 / (25 J)`!
  have hlocal_mass_step : ∀ (A : ℂ) (_hA : ‖A‖ = 1) (t : ℝ) (_ht0 : 0 < t) (_ht1 : t < 1),
      (∀ k, ∃ (h_k : ℂ → ℂ) (r_k : ℝ) (v_k c_k : ℂ),
        IsFirstInverseBranch (normalizePoly (P k) (f k ((t : ℂ) * A))) h_k r_k ∧
        IsFirstSingularTarget (normalizePoly (P k) (f k ((t : ℂ) * A))) h_k r_k v_k c_k) →
      (∀ (r : ℕ → ℝ),
        (∀ k, ∃ (h_k : ℂ → ℂ), IsFirstInverseBranch (normalizePoly (P k) (f k ((t : ℂ) * A))) h_k (r k)) →
        Tendsto (fun k => r k / ‖deriv (f k) ((t : ℂ) * A)‖) atTop (𝓝 (1 - t))) →
      3 / (25 * J) ≤ (1 - t) * ‖deriv g ((t : ℂ) * A)‖ := by
    intro A hA t ht0 ht1 hrec hr_lim
    set w : ℂ := (t : ℂ) * A
    set τ : ℝ := 1 - t
    have hτ0 : 0 < τ := by dsimp [τ]; linarith
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), hA, mul_one]; exact ht1
    choose h_k r_k v_k c_k hinv_k hsing_k using hrec
    have hrad_lim : Tendsto (fun k => r_k k / ‖deriv (f k) w‖) atTop (𝓝 τ) :=
      hr_lim r_k (fun k => ⟨h_k k, hinv_k k⟩)
    -- Relate `r_k / ‖f_k' w‖ = R_k` (target radius in `P_k`-plane) to `prop_2_4_local_mass_unconditional`!
    have hfk'_ne : ∀ k, deriv (f k) w ≠ 0 := fun k =>
      deriv_ne_zero_of_injOn Metric.isOpen_ball (hinv k).2.1 (hf_inj k) w hw_ball
    have hPk'_ne : ∀ k, (P k).derivative.eval (f k w) ≠ 0 := fun k => by
      have hf_at : HasDerivAt (f k) (deriv (f k) w) w :=
        ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)).hasDerivAt
      have hcomp := ((P k).hasDerivAt (f k w)).comp w hf_at
      have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 w :=
        (hasDerivAt_id w).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_ball) (fun u hu => (hinv k).2.2.2.1 u hu))
      exact left_ne_zero_of_mul_eq_one (hcomp.unique hid)
    have hPk'_eq : ∀ k, ((P k).derivative.eval (f k w))⁻¹ = deriv (f k) w := fun k => by
      have hf_at : HasDerivAt (f k) (deriv (f k) w) w :=
        ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)).hasDerivAt
      have hcomp := ((P k).hasDerivAt (f k w)).comp w hf_at
      have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 w :=
        (hasDerivAt_id w).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_ball) (fun u hu => (hinv k).2.2.2.1 u hu))
      exact eq_inv_of_mul_eq_one_right (hcomp.unique hid) |>.symm
    -- For every `k`, apply `prop_2_4_local_mass_unconditional` at `δ = 1/4` to `Q_k := normalizePoly (P k) (f k w)`!
    have hmass_k : ∀ k,
        1 / (25 * (d k : ℝ)) < localMassSum (normalizePoly (P k) (f k w)) (v_k k) (c_k k) (1 / 4) := fun k =>
      (prop_2_4_local_mass_unconditional (d k) (hd2 k) (normalizePoly (P k) (f k w))
        (affine_invariance (d k) (hd2 k) (P k) (hnorm k).1 (f k w) (hPk'_ne k)).1
        (h_k k) (r_k k) (v_k k) (c_k k) (hinv_k k) (hsing_k k)).2
    -- Note `P_k(b_k + z) - w = P_k'(b_k) * Q_k(z)`, and every critical point `z` of `Q_k` in `V_{1/4}` gives
    -- `c = b_k + z` critical for `P_k` with `‖P_k(c) - (w + P_k'(b_k) v_k)‖ < R_k / 4`, where `R_k = r_k / ‖f_k' w‖`!
    -- Wait: `w + P_k'(b_k) v_k ∉ ball 0 1`! Why? Because `f_k` is univalent on `ball 0 1`, so `h_k` extends
    -- `f_k` on `ball w τ` (`R_k ≥ τ`), and `ṽ_k := w + P_k'(b_k) v_k` is a singular value of `f_k` (so `‖ṽ_k‖ ≥ 1`!)!
    have hvk_ge1 : ∀ k, 1 ≤ ‖w + (P k).derivative.eval (f k w) * v_k k‖ := by
      intro k
      by_contra hlt; push Not at hlt
      set vt : ℂ := w + (P k).derivative.eval (f k w) * v_k k
      have hvt_ball : vt ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      -- On `[0, 1)`, `f_k(w + t (vt - w)) = f_k w + h_k (t v_k)` by uniqueness of right inverse!
      have hseg_ball : ∀ s ∈ Icc (0 : ℝ) 1, w + (s : ℂ) * (vt - w) ∈ Metric.ball (0 : ℂ) 1 := fun s hs => by
        have hm := (convex_ball (0 : ℂ) 1) hw_ball hvt_ball (a := 1 - s) (b := s) (by linarith [hs.2]) hs.1 (by ring)
        have heq : (1 - s) • w + s • vt = w + (s : ℂ) * (vt - w) := by
          simp only [Complex.real_smul]; push_cast; ring
        rwa [heq] at hm
      -- By analytic identity on a small ball around `0`, `h_k u = f_k(w + P_k'(b_k) u) - f_k w` for `u = s v_k` (`0 ≤ s < 1`)!
      have hQ_eval : ∀ z : ℂ, (normalizePoly (P k) (f k w)).eval z =
          ((P k).derivative.eval (f k w))⁻¹ * ((P k).eval (z + f k w) - w) := fun z => by
        simp [normalizePoly, (hinv k).2.2.2.1 w hw_ball]
      have hQ_h : ∀ s ∈ Ico (0 : ℝ) 1,
          (P k).eval (h_k k ((s : ℂ) * v_k k) + f k w) = w + (s : ℂ) * (vt - w) := fun s hs => by
        have hmem : (s : ℂ) * v_k k ∈ Metric.ball (0 : ℂ) (r_k k) := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hs.1, (hsing_k k).1]; nlinarith [hs.2, (hinv_k k).1]
        have h1 := (hinv_k k).2.2.2.1 _ hmem
        rw [hQ_eval] at h1
        have h2 := congrArg (fun x => (P k).derivative.eval (f k w) * x) h1
        rw [← mul_assoc, mul_inv_cancel₀ (hPk'_ne k), one_mul] at h2
        dsimp [vt]; linear_combination h2
      have hloc_eq : ∀ s ∈ Ico (0 : ℝ) 1, h_k k ((s : ℂ) * v_k k) + f k w = f k (w + (s : ℂ) * (vt - w)) := by
        -- Connectedness on `[0, 1)`: both sides are continuous, satisfy `P_k(lhs) = P_k(rhs) = w + s (vt - w)`,
        -- agree at `s = 0`, and `P_k'(rhs) ≠ 0` everywhere on `[0, 1]`!
        let S_eq : Set ℝ := {s ∈ Ico (0 : ℝ) 1 | h_k k ((s : ℂ) * v_k k) + f k w = f k (w + (s : ℂ) * (vt - w))}
        have hcont1 : ContinuousOn (fun s : ℝ => h_k k ((s : ℂ) * v_k k) + f k w) (Ico 0 1) :=
          ((hinv_k k).2.1.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
            (fun s hs => by
              change (s : ℂ) * v_k k ∈ Metric.ball (0 : ℂ) (r_k k)
              rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hs.1, (hsing_k k).1]; nlinarith [hs.2, (hinv_k k).1])).add continuousOn_const
        have hcont2 : ContinuousOn (fun s : ℝ => f k (w + (s : ℂ) * (vt - w))) (Ico 0 1) :=
          (hinv k).2.1.continuousOn.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            (fun s hs => hseg_ball s ⟨hs.1, le_of_lt hs.2⟩)
        have hcont1' : Continuous (fun u : Ico (0 : ℝ) 1 => h_k k ((u.1 : ℂ) * v_k k) + f k w) := hcont1.restrict
        have hcont2' : Continuous (fun u : Ico (0 : ℝ) 1 => f k (w + (u.1 : ℂ) * (vt - w))) := hcont2.restrict
        have hcl_S : IsClosed {s : Ico (0 : ℝ) 1 | h_k k ((s.1 : ℂ) * v_k k) + f k w = f k (w + (s.1 : ℂ) * (vt - w))} :=
          isClosed_eq hcont1' hcont2'
        have hop_S : IsOpen {s : Ico (0 : ℝ) 1 | h_k k ((s.1 : ℂ) * v_k k) + f k w = f k (w + (s.1 : ℂ) * (vt - w))} := by
          rw [isOpen_iff_mem_nhds]
          rintro ⟨s, hs⟩ heq
          have hz_in : w + (s : ℂ) * (vt - w) ∈ Metric.ball (0 : ℂ) 1 := hseg_ball s ⟨hs.1, le_of_lt hs.2⟩
          set z₀ := f k (w + (s : ℂ) * (vt - w))
          have hPz₀'_ne : (P k).derivative.eval z₀ ≠ 0 := by
            have hf_at := ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hz_in)).hasDerivAt
            have hcomp := ((P k).hasDerivAt z₀).comp (w + (s : ℂ) * (vt - w)) hf_at
            have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 (w + (s : ℂ) * (vt - w)) :=
              (hasDerivAt_id _).congr_of_eventuallyEq
                (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz_in) (fun u hu => (hinv k).2.2.2.1 u hu))
            exact left_ne_zero_of_mul_eq_one (hcomp.unique hid)
          have hP_an : AnalyticAt ℂ (fun z => (P k).eval z) z₀ := (AnalyticOnNhd.eval_polynomial (P k)) z₀ (Set.mem_univ _)
          have hP'_d : deriv (fun z => (P k).eval z) z₀ ≠ 0 := by rwa [((P k).hasDerivAt z₀).deriv]
          set loc := hP_an.hasStrictDerivAt.localInverse _ _ _ hP'_d
          have hleft : ∀ᶠ z in 𝓝 z₀, loc ((P k).eval z) = z := HasStrictDerivAt.eventually_left_inverse ..
          have heq' : h_k k ((s : ℂ) * v_k k) + f k w = z₀ := heq
          have h1 : ∀ᶠ u : Ico (0 : ℝ) 1 in 𝓝 ⟨s, hs⟩, loc ((P k).eval (h_k k ((u.1 : ℂ) * v_k k) + f k w)) =
              h_k k ((u.1 : ℂ) * v_k k) + f k w :=
            ((hcont1'.continuousAt (x := ⟨s, hs⟩)).tendsto.mono_right (by rw [heq'])).eventually hleft
          have h2 : ∀ᶠ u : Ico (0 : ℝ) 1 in 𝓝 ⟨s, hs⟩, loc ((P k).eval (f k (w + (u.1 : ℂ) * (vt - w)))) =
              f k (w + (u.1 : ℂ) * (vt - w)) :=
            (hcont2'.continuousAt (x := ⟨s, hs⟩)).tendsto.eventually hleft
          filter_upwards [h1, h2] with u hu1 hu2
          rw [← hu1, ← hu2, hQ_h u.1 u.2, (hinv k).2.2.2.1 _ (hseg_ball u.1 ⟨u.2.1, le_of_lt u.2.2⟩)]
        haveI : PreconnectedSpace (Ico (0 : ℝ) 1) :=
          isPreconnected_iff_preconnectedSpace.mp (convex_Ico (0 : ℝ) 1).isPreconnected
        have h0_mem : (⟨0, ⟨le_rfl, zero_lt_one⟩⟩ : Ico (0 : ℝ) 1) ∈
            {s : Ico (0 : ℝ) 1 | h_k k ((s.1 : ℂ) * v_k k) + f k w = f k (w + (s.1 : ℂ) * (vt - w))} := by
          simp [(hinv_k k).2.2.1]
        have hall := (isClopen_iff.mp ⟨hcl_S, hop_S⟩).resolve_left (Set.nonempty_of_mem h0_mem).ne_empty
        intro s hs
        have : (⟨s, hs⟩ : Ico (0 : ℝ) 1) ∈ univ := trivial
        rw [← hall] at this
        exact this
      -- Letting `s → 1⁻`, `c_k k + f k w = f k vt`, contradicting `(P k)' (c_k k + f k w) = 0` vs `(P k)' (f k vt) ≠ 0`!
      have hlim1 : Tendsto (fun s : ℝ => h_k k ((s : ℂ) * v_k k) + f k w) (𝓝[<] 1) (𝓝 (c_k k + f k w)) :=
        (hsing_k k).2.2.2.add tendsto_const_nhds
      have hlim2 : Tendsto (fun s : ℝ => f k (w + (s : ℂ) * (vt - w))) (𝓝[<] 1) (𝓝 (f k vt)) := by
        have hpt1 : w + ((1 : ℝ) : ℂ) * (vt - w) = vt := by simp
        have hfa : ContinuousAt (f k) (w + ((1 : ℝ) : ℂ) * (vt - w)) := by
          rw [hpt1]; exact ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hvt_ball)).continuousAt
        have hc : ContinuousAt (fun s : ℝ => f k (w + (s : ℂ) * (vt - w))) 1 :=
          ContinuousAt.comp (g := f k) (f := fun s : ℝ => w + (s : ℂ) * (vt - w)) hfa
            (continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
        simpa [hpt1] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have heq_end : c_k k + f k w = f k vt :=
        tendsto_nhds_unique hlim1 (hlim2.congr' (Filter.eventually_of_mem (Ico_mem_nhdsLT zero_lt_one) fun s hs => (hloc_eq s hs).symm))
      have hcrit_end : (P k).derivative.eval (c_k k + f k w) = 0 := by
        have h1 := (hsing_k k).2.1
        simp only [normalizePoly, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
          Polynomial.derivative_sub, Polynomial.derivative_comp, Polynomial.derivative_add,
          Polynomial.derivative_X, add_zero, sub_zero, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one, one_mul] at h1
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (hPk'_ne k))
      rw [heq_end] at hcrit_end
      have hf_at := ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hvt_ball)).hasDerivAt
      have hcomp := ((P k).hasDerivAt (f k vt)).comp vt hf_at
      have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 vt :=
        (hasDerivAt_id vt).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hvt_ball) (fun u hu => (hinv k).2.2.2.1 u hu))
      have h1 := hcomp.unique hid
      rw [hcrit_end, zero_mul] at h1
      exact zero_ne_one h1
    -- Now bound every single summand of `localMassSum (normalizePoly (P k) (f k w)) (v_k k) (c_k k) (1 / 4)`!
    have hlim_fk : Tendsto (fun k => f k w) atTop (𝓝 (g w)) := hlim.tendsto_at hw_ball
    have hlim_fk' : Tendsto (fun k => ‖deriv (f k) w‖) atTop (𝓝 ‖deriv g w‖) :=
      (continuous_norm.tendsto _).comp (hlim_d.tendsto_at hw_ball)
    have hlim_bd : Tendsto (fun k => ‖f k w‖ / (d k : ℝ)) atTop (𝓝 0) :=
      (hlim_fk.norm).div_atTop hd_inf
    -- For every small `ε ∈ (0, min (1/4) (1 / (4 * J)))`, eventually `R_k < τ + ε`, `‖f k w‖ / d k < ε`,
    -- and every summand of `localMassSum` is bounded uniformly!
    have heps : ∀ ε : ℝ, 0 < ε → ε < min (1 / 4) (1 / (4 * J)) →
        (1 / 25 : ℝ) ≤ ‖deriv g w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 * (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2 := by
      intro ε hε0 hε_lt
      have hε14 : ε < 1 / 4 := lt_of_lt_of_le hε_lt (min_le_left _ _)
      have hεJ : J * ε < 1 / 4 := by
        have h1 : ε < 1 / (4 * J) := lt_of_lt_of_le hε_lt (min_le_right _ _)
        have h2 := mul_lt_mul_of_pos_left h1 hJ
        have h3 : J * (1 / (4 * J)) = 1 / 4 := by field_simp [ne_of_gt hJ]
        linarith
      have hdenom_pos : 0 < 1 - (τ + ε) / 4 - J * ε := by dsimp [τ]; linarith
      have hR_ev : ∀ᶠ k in atTop, r_k k / ‖deriv (f k) w‖ < τ + ε :=
        hrad_lim.eventually (Iio_mem_nhds (by linarith))
      have hbd_ev : ∀ᶠ k in atTop, ‖f k w‖ / (d k : ℝ) < ε :=
        hlim_bd.eventually (Iio_mem_nhds hε0)
      have hbound_ev : ∀ᶠ k in atTop,
          (1 / 25 : ℝ) ≤ ‖deriv (f k) w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 *
            (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2 := by
        filter_upwards [hR_ev, hbd_ev] with k hRk hbk
        set Q := normalizePoly (P k) (f k w)
        set b := f k w
        set R_k := r_k k / ‖deriv (f k) w‖
        have hfk'_pos : 0 < ‖deriv (f k) w‖ := norm_pos_iff.mpr (hfk'_ne k)
        have hPk'_norm : ‖(P k).derivative.eval b‖ = ‖deriv (f k) w‖⁻¹ := by
          rw [← hPk'_eq k, norm_inv, inv_inv]
        have hRk_eq : ‖(P k).derivative.eval b‖ * r_k k = R_k := by
          dsimp [R_k]; rw [hPk'_norm, inv_mul_eq_div]
        have hQ_eval : ∀ z : ℂ, Q.eval z = ((P k).derivative.eval b)⁻¹ * ((P k).eval (z + b) - w) := fun z => by
          simp [Q, b, normalizePoly, (hinv k).2.2.2.1 w hw_ball]
        have hQ_norm_deg : Q.natDegree = d k :=
          (affine_invariance (d k) (hd2 k) (P k) (hnorm k).1 b (hPk'_ne k)).1.1
        have hQ'_ne : Q.derivative ≠ 0 := by
          intro h0
          have h1 := (affine_invariance (d k) (hd2 k) (P k) (hnorm k).1 b (hPk'_ne k)).1.2.2
          rw [show normalizePoly (P k) b = Q from rfl, h0, Polynomial.eval_zero] at h1
          exact zero_ne_one h1
        have hcard_le : ((criticalCopies Q).filter (fun z => z ∈ localMassDomain Q (v_k k) (c_k k) (1 / 4))).card ≤ d k := by
          have h1 : ((criticalCopies Q).filter (fun z => z ∈ localMassDomain Q (v_k k) (c_k k) (1 / 4))).card ≤
              (criticalCopies Q).card := Multiset.card_le_card (Multiset.filter_le _ _)
          have h2 : (criticalCopies Q).card = d k - 1 := by
            dsimp [criticalCopies]
            have hdeg' : Q.derivative.natDegree = d k - 1 := by rw [Polynomial.natDegree_derivative, hQ_norm_deg]
            rw [← hdeg']; exact (IsAlgClosed.splits Q.derivative).natDegree_eq_card_roots.symm
          have := hd2 k; omega
        have heach : ∀ z ∈ (criticalCopies Q).filter (fun z => z ∈ localMassDomain Q (v_k k) (c_k k) (1 / 4)),
            ‖Q.eval z / z‖ ^ 2 ≤
              (‖deriv (f k) w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 * (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2) / (d k : ℝ) ^ 2 := by
          intro z hz
          have hz_mem := Multiset.mem_filter.mp hz
          have hz_crit_Q : Q.derivative.eval z = 0 := (Polynomial.mem_roots hQ'_ne).mp hz_mem.1
          have hz_crit_P : (P k).derivative.eval (z + b) = 0 := by
            simp only [Q, b, normalizePoly, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
              Polynomial.derivative_sub, Polynomial.derivative_comp, Polynomial.derivative_add,
              Polynomial.derivative_X, add_zero, sub_zero, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
              Polynomial.eval_one, one_mul] at hz_crit_Q
            exact (mul_eq_zero.mp hz_crit_Q).resolve_left (inv_ne_zero (hPk'_ne k))
          have hz_ball_Q : ‖Q.eval z - v_k k‖ < (1 / 4) * ‖v_k k‖ :=
            connectedComponentIn_subset {u : ℂ | ‖Q.eval u - v_k k‖ < (1 / 4) * ‖v_k k‖} (c_k k) hz_mem.2
          rw [(hsing_k k).1] at hz_ball_Q
          have hQz_le : ‖Q.eval z‖ ≤ (5 / 4) * r_k k := by
            have htri : ‖Q.eval z‖ ≤ ‖Q.eval z - v_k k‖ + ‖v_k k‖ := by
              calc ‖Q.eval z‖ = ‖(Q.eval z - v_k k) + v_k k‖ := by ring_nf
                _ ≤ ‖Q.eval z - v_k k‖ + ‖v_k k‖ := norm_add_le _ _
            rw [(hsing_k k).1] at htri; linarith
          have hQz_num : ‖Q.eval z‖ ≤ ‖deriv (f k) w‖ * ((5 / 4) * (τ + ε)) := by
            have h1 : r_k k < (τ + ε) * ‖deriv (f k) w‖ := (div_lt_iff₀ hfk'_pos).mp hRk
            nlinarith [hfk'_pos]
          -- Lower bound on `‖P_k(z + b)‖`: `‖P_k(z + b) - ṽ_k‖ < R_k / 4` and `‖ṽ_k‖ ≥ 1`!
          set vt := w + (P k).derivative.eval b * v_k k
          have hP_dist : ‖(P k).eval (z + b) - vt‖ < R_k / 4 := by
            have heq : (P k).eval (z + b) - vt = (P k).derivative.eval b * (Q.eval z - v_k k) := by
              rw [hQ_eval z]; dsimp [vt]
              rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (hPk'_ne k), one_mul]; ring
            rw [heq, norm_mul]
            have hmul := mul_lt_mul_of_pos_left hz_ball_Q (norm_pos_iff.mpr (hPk'_ne k))
            rw [← mul_assoc, mul_comm ‖(P k).derivative.eval b‖ (1 / 4), mul_assoc, hRk_eq] at hmul
            linarith
          have hP_ge : 1 - (τ + ε) / 4 ≤ ‖(P k).eval (z + b)‖ := by
            have htri : ‖vt‖ - ‖(P k).eval (z + b)‖ ≤ ‖(P k).eval (z + b) - vt‖ := by
              simpa [norm_sub_rev] using norm_sub_norm_le vt ((P k).eval (z + b))
            linarith [hvk_ge1 k, hP_dist, hRk]
          -- By `d_k * D(P_k) ≤ J`, `‖P_k(z + b)‖ / ‖z + b‖ ≤ J / d_k`, so `‖z + b‖ ≥ (d_k / J) * (1 - (τ + ε) / 4)`!
          have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
          have hzb_ne : z + b ≠ 0 := fun h0 => by
            rw [h0] at hz_crit_P; have := (hnorm k).2.2; rw [hz_crit_P] at this; exact zero_ne_one this
          have hsec_le : ‖(P k).eval (z + b)‖ / ‖z + b‖ ≤ J / (d k : ℝ) := by
            have hatt := (dualSmaleD_attained (d k) (hd2 k) (P k) (hnorm k).1 0 (by simp [(hnorm k).2.2])).2.2.2.2 (z + b) hz_crit_P
            have hsec_eq : secantRatio (P k) 0 (z + b) = ‖(P k).eval (z + b)‖ / ‖z + b‖ := by
              simp [secantRatio, (hnorm k).2.1, (hnorm k).2.2, norm_div]
            rw [hsec_eq] at hatt
            have hD_le' : dualSmaleD0 (P k) ≤ J / (d k : ℝ) := (le_div_iff₀ hd_pos).mpr (by linarith [hD_le k])
            exact le_trans hatt hD_le'
          have hzb_ge : (d k : ℝ) * (1 - (τ + ε) / 4) / J ≤ ‖z + b‖ := by
            have h1 : ‖(P k).eval (z + b)‖ ≤ (J / (d k : ℝ)) * ‖z + b‖ :=
              (div_le_iff₀ (norm_pos_iff.mpr hzb_ne)).mp hsec_le
            rw [div_le_iff₀ hJ]
            have h2 : (d k : ℝ) * ‖(P k).eval (z + b)‖ ≤ J * ‖z + b‖ := by
              have := mul_le_mul_of_nonneg_left h1 (le_of_lt hd_pos)
              rwa [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hd_pos)] at this
            nlinarith [hd_pos, hP_ge]
          have hz_ge : (d k : ℝ) * (1 - (τ + ε) / 4 - J * ε) / J ≤ ‖z‖ := by
            have htri : ‖z + b‖ - ‖b‖ ≤ ‖z‖ := by linarith [norm_add_le z b]
            have hb_lt : ‖b‖ < (d k : ℝ) * ε := by
              have h1 := (div_lt_iff₀ hd_pos).mp hbk; linarith
            have halg : (d k : ℝ) * (1 - (τ + ε) / 4 - J * ε) / J =
                (d k : ℝ) * (1 - (τ + ε) / 4) / J - (d k : ℝ) * ε := by
              field_simp [ne_of_gt hJ]
            linarith
          have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz_ge
          rw [norm_div, div_pow]
          have hnum_sq : ‖Q.eval z‖ ^ 2 ≤ (‖deriv (f k) w‖ * ((5 / 4) * (τ + ε))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hQz_num 2
          have hden_sq : ((d k : ℝ) * (1 - (τ + ε) / 4 - J * ε) / J) ^ 2 ≤ ‖z‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hz_ge 2
          have hstep1 := div_le_div₀ (by positivity) hnum_sq (by positivity) hden_sq
          have halg : (‖deriv (f k) w‖ * (5 / 4 * (τ + ε))) ^ 2 /
              ((d k : ℝ) * (1 - (τ + ε) / 4 - J * ε) / J) ^ 2 =
              (‖deriv (f k) w‖ ^ 2 * (5 / 4 * (τ + ε)) ^ 2 * (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2) / (d k : ℝ) ^ 2 := by
            field_simp [ne_of_gt hd_pos, ne_of_gt hJ, ne_of_gt hdenom_pos]
          linarith
        -- Sum `heach` over the `≤ d k` filtered copies!
        have hsum_le : localMassSum Q (v_k k) (c_k k) (1 / 4) ≤
            (d k : ℝ) * ((‖deriv (f k) w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 *
              (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2) / (d k : ℝ) ^ 2) := by
          set S := (criticalCopies Q).filter (fun z => z ∈ localMassDomain Q (v_k k) (c_k k) (1 / 4))
          have hgen : ∀ T : Multiset ℂ,
              (∀ z ∈ T, ‖Q.eval z / z‖ ^ 2 ≤
                (‖deriv (f k) w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 *
                  (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2) / (d k : ℝ) ^ 2) →
              (T.map (fun z => ‖Q.eval z / z‖ ^ 2)).sum ≤
                (T.card : ℝ) * ((‖deriv (f k) w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 *
                  (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2) / (d k : ℝ) ^ 2) := by
            intro T
            induction T using Multiset.induction_on with
            | empty => intro _; simp
            | cons a M ih =>
              intro hT
              simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
              have ha := hT a (Multiset.mem_cons_self a M)
              have hrest := ih (fun x hx => hT x (Multiset.mem_cons_of_mem hx))
              linarith
          have h1 := hgen S heach
          have hcard_r : (S.card : ℝ) ≤ (d k : ℝ) := by exact_mod_cast hcard_le
          have hrhs_nn : 0 ≤ (‖deriv (f k) w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 *
              (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2) / (d k : ℝ) ^ 2 := by positivity
          exact le_trans h1 (mul_le_mul_of_nonneg_right hcard_r hrhs_nn)
        have hlt_mass := hmass_k k
        have hd_pos : (0 : ℝ) < (d k : ℝ) := Nat.cast_pos.mpr (by have := hd2 k; omega)
        have hmul_d := mul_lt_mul_of_pos_left (lt_of_lt_of_le hlt_mass hsum_le) hd_pos
        have hlhs_d : (d k : ℝ) * (1 / (25 * (d k : ℝ))) = 1 / 25 := by field_simp [ne_of_gt hd_pos]
        have hrhs_d : (d k : ℝ) * ((d k : ℝ) * ((‖deriv (f k) w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 *
            (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2) / (d k : ℝ) ^ 2)) =
            ‖deriv (f k) w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 * (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2 := by
          field_simp [ne_of_gt hd_pos]
        linarith
      have hlim_rhs : Tendsto (fun k => ‖deriv (f k) w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 *
          (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2) atTop
          (𝓝 (‖deriv g w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 * (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2)) :=
        ((hlim_fk'.pow 2).mul tendsto_const_nhds).mul tendsto_const_nhds
      exact ge_of_tendsto hlim_rhs hbound_ev
    -- Let `ε ↓ 0` in `heps`!
    have hlim0 : Tendsto (fun ε : ℝ => ‖deriv g w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 *
        (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2) (𝓝[>] 0)
        (𝓝 (‖deriv g w‖ ^ 2 * ((5 / 4) * τ) ^ 2 * (J / (1 - τ / 4)) ^ 2)) := by
      have hc : ContinuousAt (fun ε : ℝ => ‖deriv g w‖ ^ 2 * ((5 / 4) * (τ + ε)) ^ 2 *
          (J / (1 - (τ + ε) / 4 - J * ε)) ^ 2) 0 := by
        refine (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).pow 2)).mul ?_
        exact (continuousAt_const.div ((continuousAt_const.sub ((continuousAt_const.add continuousAt_id).div_const 4)).sub
          (continuousAt_const.mul continuousAt_id)) (by dsimp [τ]; linarith)).pow 2
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hsq_ge : (1 / 25 : ℝ) ≤ ‖deriv g w‖ ^ 2 * ((5 / 4) * τ) ^ 2 * (J / (1 - τ / 4)) ^ 2 :=
      ge_of_tendsto hlim0 (Filter.eventually_of_mem (Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (by positivity))) fun ε hε => heps ε hε.1 hε.2)
    have h1mτ4 : 3 / 4 < 1 - τ / 4 := by dsimp [τ]; linarith
    have hJ_le : J / (1 - τ / 4) ≤ 4 * J / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have hsq_le : ‖deriv g w‖ ^ 2 * ((5 / 4) * τ) ^ 2 * (J / (1 - τ / 4)) ^ 2 ≤
        ((5 * J / 3) * (τ * ‖deriv g w‖)) ^ 2 := by
      have h1 : (J / (1 - τ / 4)) ^ 2 ≤ (4 * J / 3) ^ 2 := pow_le_pow_left₀ (by positivity) hJ_le 2
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ‖deriv g w‖ ^ 2 * ((5 / 4) * τ) ^ 2)
      have halg : ‖deriv g w‖ ^ 2 * ((5 / 4) * τ) ^ 2 * (4 * J / 3) ^ 2 = ((5 * J / 3) * (τ * ‖deriv g w‖)) ^ 2 := by ring
      linarith
    have hsq_final : (1 / 5 : ℝ) ^ 2 ≤ ((5 * J / 3) * (τ * ‖deriv g w‖)) ^ 2 := by linarith
    have hlin : 1 / 5 ≤ (5 * J / 3) * (τ * ‖deriv g w‖) := by
      have hpos_r : 0 ≤ (5 * J / 3) * (τ * ‖deriv g w‖) := by positivity
      nlinarith [hsq_final]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 25 * J)]
    nlinarith
  -- Claim 1: For any boundary singularity `A` of `g`, `r_k / ‖f_k'(t A)‖ → 1 - t`, hence `3/(25 J) ≤ (1 - t) ‖g'(t A)‖`!
  have hclaim1 : ∀ A : ℂ, IsBoundarySingularity g A → ∀ t : ℝ, 0 < t → t < 1 →
      3 / (25 * J) ≤ (1 - t) * ‖deriv g ((t : ℂ) * A)‖ := by
    intro A hA t ht0 ht1
    set w : ℂ := (t : ℂ) * A
    set τ : ℝ := 1 - t
    have hτ0 : 0 < τ := by dsimp [τ]; linarith
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), hA.1, mul_one]; exact ht1
    have hPk'_ne : ∀ k, (P k).derivative.eval (f k w) ≠ 0 := fun k => by
      have hf_at := ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)).hasDerivAt
      have hcomp := ((P k).hasDerivAt (f k w)).comp w hf_at
      have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 w :=
        (hasDerivAt_id w).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_ball) (fun u hu => (hinv k).2.2.2.1 u hu))
      exact left_ne_zero_of_mul_eq_one (hcomp.unique hid)
    have hPk'_eq : ∀ k, ((P k).derivative.eval (f k w))⁻¹ = deriv (f k) w := fun k => by
      have hf_at := ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)).hasDerivAt
      have hcomp := ((P k).hasDerivAt (f k w)).comp w hf_at
      have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 w :=
        (hasDerivAt_id w).congr_of_eventuallyEq
          (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_ball) (fun u hu => (hinv k).2.2.2.1 u hu))
      exact (eq_inv_of_mul_eq_one_right (hcomp.unique hid)).symm
    refine hlocal_mass_step A hA.1 t ht0 ht1
      (fun k => exists_first_inverse_branch_and_singular_target (d k) (hd2 k) _
        (affine_invariance (d k) (hd2 k) (P k) (hnorm k).1 (f k w) (hPk'_ne k)).1) ?_
    intro r hrb
    choose h_k hinv_k using hrb
    -- First show `τ ≤ r k / ‖deriv (f k) w‖` for every `k` (since `ball w τ ⊆ ball 0 1`!)
    have hge_τ : ∀ k, τ ≤ r k / ‖deriv (f k) w‖ := by
      intro k
      by_contra hlt; push Not at hlt
      have hfk'_pos : 0 < ‖deriv (f k) w‖ :=
        norm_pos_iff.mpr (deriv_ne_zero_of_injOn Metric.isOpen_ball (hinv k).2.1 (hf_inj k) w hw_ball)
      have hr_lt : r k < τ * ‖deriv (f k) w‖ := (div_lt_iff₀ hfk'_pos).mp hlt
      let g_ext : ℂ → ℂ := fun u => f k (w + (P k).derivative.eval (f k w) * u) - f k w
      have hmaps : MapsTo (fun u : ℂ => w + (P k).derivative.eval (f k w) * u)
          (Metric.ball 0 (τ * ‖deriv (f k) w‖)) (Metric.ball 0 1) := fun u hu => by
        have hun : ‖u‖ < τ * ‖deriv (f k) w‖ := mem_ball_zero_iff.mp hu
        have hPkn : ‖(P k).derivative.eval (f k w)‖ = ‖deriv (f k) w‖⁻¹ := by rw [← hPk'_eq k, norm_inv, inv_inv]
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖w + (P k).derivative.eval (f k w) * u‖ ≤ ‖w‖ + ‖(P k).derivative.eval (f k w)‖ * ‖u‖ := by
              rw [← norm_mul]; exact norm_add_le _ _
          _ < t + ‖deriv (f k) w‖⁻¹ * (τ * ‖deriv (f k) w‖) := by
              rw [hPkn, show ‖w‖ = t by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), hA.1, mul_one]]
              have := mul_lt_mul_of_pos_left hun (inv_pos.mpr hfk'_pos); linarith
          _ = 1 := by field_simp [ne_of_gt hfk'_pos]; dsimp [τ]; ring
      exact (hinv_k k).2.2.2.2 (τ * ‖deriv (f k) w‖) g_ext hr_lt
        (((hinv k).2.1.comp ((differentiableOn_const w).add ((differentiableOn_const _).mul differentiableOn_id))
          hmaps).sub (differentiableOn_const _))
        (by simp [g_ext])
        (fun u hu => by
          simp only [normalizePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, g_ext]
          change ((P k).derivative.eval (f k w))⁻¹ *
            ((P k).eval (f k (w + (P k).derivative.eval (f k w) * u) - f k w + f k w) - (P k).eval (f k w)) = u
          rw [sub_add_cancel, (hinv k).2.2.2.1 _ (hmaps hu), (hinv k).2.2.2.1 w hw_ball, add_sub_cancel_left,
            ← mul_assoc, inv_mul_cancel₀ (hPk'_ne k), one_mul])
    -- Next show `r k / ‖deriv (f k) w‖ → τ`: otherwise a subsequence has `≥ τ + ε`, giving a conformal continuation across `A`!
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot; push Not at hnot
    have hex_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, τ + ε ≤ r (φ m) / ‖deriv (f (φ m)) w‖ := by
      have hstep_m : ∀ N : ℕ, ∃ k ≥ N, τ + ε ≤ r k / ‖deriv (f k) w‖ := by
        intro N
        obtain ⟨k, hkN, hdist⟩ := hnot N
        have hge := hge_τ k
        rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdist
        exact ⟨k, hkN, by linarith⟩
      let φ : ℕ → ℕ := Nat.rec (hstep_m 0).choose (fun _ prev => (hstep_m (prev + 1)).choose)
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun m => (hstep_m (φ m + 1)).choose_spec.1
      have hφ_ge : ∀ m, τ + ε ≤ r (φ m) / ‖deriv (f (φ m)) w‖ := fun m => by
        cases m with
        | zero => exact (hstep_m 0).choose_spec.2
        | succ m => exact (hstep_m (φ m + 1)).choose_spec.2
      exact ⟨φ, hφ_mono, hφ_ge⟩
    rcases hex_sub with ⟨φ, hφ_mono, hφ_ge⟩
    -- Define normalized univalent functions `F_m : 𝔻 → ℂ` over `ball w (τ + ε)` and apply `schlicht_compactness`!
    set R := τ + ε
    have hR_pos : 0 < R := by linarith
    have hRc_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hR_pos)
    let F_m : ℕ → ℂ → ℂ := fun m ζ =>
      (h_k (φ m) (((R : ℂ) * deriv (f (φ m)) w) * ζ)) / (R : ℂ)
    have hF_in_r : ∀ m, ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        ((R : ℂ) * deriv (f (φ m)) w) * ζ ∈ Metric.ball (0 : ℂ) (r (φ m)) := fun m ζ hζ => by
      have hfk'_pos : 0 < ‖deriv (f (φ m)) w‖ :=
        norm_pos_iff.mpr (deriv_ne_zero_of_injOn Metric.isOpen_ball (hinv (φ m)).2.1 (hf_inj (φ m)) w hw_ball)
      have hle := hφ_ge m
      rw [le_div_iff₀ hfk'_pos] at hle
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hR_pos)]
      have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
      have hprod_pos : 0 < R * ‖deriv (f (φ m)) w‖ := mul_pos hR_pos hfk'_pos
      nlinarith
    have hF_diff : ∀ m, DifferentiableOn ℂ (F_m m) (Metric.ball 0 1) := fun m =>
      ((hinv_k (φ m)).2.1.comp ((differentiableOn_const _).mul differentiableOn_id)
        (hF_in_r m)).div_const (R : ℂ)
    have hF_inj : ∀ m, InjOn (F_m m) (Metric.ball 0 1) := fun m ζ₁ hζ₁ ζ₂ hζ₂ heq => by
      have h1 := (div_left_inj' hRc_ne).mp heq
      have h2 := congrArg (normalizePoly (P (φ m)) (f (φ m) w)).eval h1
      rw [(hinv_k (φ m)).2.2.2.1 _ (hF_in_r m ζ₁ hζ₁), (hinv_k (φ m)).2.2.2.1 _ (hF_in_r m ζ₂ hζ₂)] at h2
      have hfk'_ne := deriv_ne_zero_of_injOn Metric.isOpen_ball (hinv (φ m)).2.1 (hf_inj (φ m)) w hw_ball
      exact mul_left_cancel₀ (mul_ne_zero hRc_ne hfk'_ne) h2
    have hF0 : ∀ m, F_m m 0 = 0 := fun m => by simp [F_m, (hinv_k (φ m)).2.2.1]
    have hF'0 : ∀ m, deriv (F_m m) 0 = deriv (f (φ m)) w := fun m => by
      -- Since `Q_m (h_k u) = u` and `Q_m'(0) = 1`, `deriv (h_k) 0 = 1`!
      have hhk'0 : deriv (h_k (φ m)) 0 = 1 := by
        have hQnorm := (affine_invariance (d (φ m)) (hd2 (φ m)) (P (φ m)) (hnorm (φ m)).1 (f (φ m) w) (hPk'_ne (φ m))).1
        have hh_at := ((hinv_k (φ m)).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hinv_k (φ m)).1))).hasDerivAt
        have hcomp : HasDerivAt (fun u => (normalizePoly (P (φ m)) (f (φ m) w)).eval (h_k (φ m) u))
            ((normalizePoly (P (φ m)) (f (φ m) w)).derivative.eval 0 * deriv (h_k (φ m)) 0) 0 := by
          have h1 := ((normalizePoly (P (φ m)) (f (φ m) w)).hasDerivAt (h_k (φ m) 0)).comp (0 : ℂ) hh_at
          rw [(hinv_k (φ m)).2.2.1] at h1
          exact h1
        have hid : HasDerivAt (fun u => (normalizePoly (P (φ m)) (f (φ m) w)).eval (h_k (φ m) u)) 1 0 :=
          (hasDerivAt_id 0).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (hinv_k (φ m)).1) (fun u hu => (hinv_k (φ m)).2.2.2.1 u hu))
        have h1 := hcomp.unique hid; rwa [hQnorm.2.2, one_mul] at h1
      have hlin : HasDerivAt (fun ζ : ℂ => ((R : ℂ) * deriv (f (φ m)) w) * ζ) ((R : ℂ) * deriv (f (φ m)) w) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul ((R : ℂ) * deriv (f (φ m)) w)
      have hh_at : HasDerivAt (h_k (φ m)) 1 (((R : ℂ) * deriv (f (φ m)) w) * 0) := by
        rw [mul_zero, ← hhk'0]
        exact ((hinv_k (φ m)).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hinv_k (φ m)).1))).hasDerivAt
      have h1 : HasDerivAt (F_m m) (1 * ((R : ℂ) * deriv (f (φ m)) w) / (R : ℂ)) 0 :=
        (hh_at.comp (0 : ℂ) hlin).div_const (R : ℂ)
      rw [h1.deriv]; field_simp [hRc_ne]
    -- Normalize `F_m` by multiplying by `(deriv (f (φ m)) w)⁻¹` so derivative at `0` is `1`, then apply `schlicht_compactness`!
    let G_m : ℕ → ℂ → ℂ := fun m ζ => (deriv (f (φ m)) w)⁻¹ * F_m m ζ
    have hG_diff : ∀ m, DifferentiableOn ℂ (G_m m) (Metric.ball 0 1) := fun m =>
      (differentiableOn_const _).mul (hF_diff m)
    have hG_inj : ∀ m, InjOn (G_m m) (Metric.ball 0 1) := fun m ζ₁ hζ₁ ζ₂ hζ₂ heq =>
      hF_inj m hζ₁ hζ₂ (mul_left_cancel₀ (inv_ne_zero (deriv_ne_zero_of_injOn Metric.isOpen_ball (hinv (φ m)).2.1 (hf_inj (φ m)) w hw_ball)) heq)
    have hG0 : ∀ m, G_m m 0 = 0 := fun m => by simp [G_m, hF0 m]
    have hG'0 : ∀ m, deriv (G_m m) 0 = 1 := fun m => by
      have hF_at := ((hF_diff m).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
      rw [(hF_at.const_mul _).deriv, hF'0 m]
      exact inv_mul_cancel₀ (deriv_ne_zero_of_injOn Metric.isOpen_ball (hinv (φ m)).2.1 (hf_inj (φ m)) w hw_ball)
    obtain ⟨ψ, G_lim, hψ_mono, hGlim_diff, _, _, _, hG_loc, _⟩ :=
      schlicht_compactness G_m hG_diff hG_inj hG0 hG'0
    -- Glue `g` on `𝔻` with `g_ball(u) := g w + (R * deriv g w) * G_lim ((u - w) / R)` on `ball w R`!
    have hg'_ne : deriv g w ≠ 0 := deriv_ne_zero_of_injOn Metric.isOpen_ball hg_diff hg_inj w hw_ball
    let g_ball : ℂ → ℂ := fun u => g w + ((R : ℂ) * deriv g w) * G_lim ((u - w) / (R : ℂ))
    have hg_ball_diff : DifferentiableOn ℂ g_ball (Metric.ball w R) := by
      intro u hu
      have hu' : (u - w) / (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hR_pos), div_lt_one hR_pos]
        simpa [Metric.mem_ball, dist_eq_norm] using hu
      exact ((differentiableAt_const _).add ((differentiableAt_const _).mul
        ((hGlim_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu')).comp u
          ((differentiableAt_id.sub (differentiableAt_const w)).div_const _)))).differentiableWithinAt
    -- On `ball w τ ⊆ 𝔻 ∩ ball w R`, `g_ball u = g u`!
    have hagree_τ : ∀ u ∈ Metric.ball w τ, g_ball u = g u := by
      intro u hu
      have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖u - w‖ < τ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        calc ‖u‖ = ‖w + (u - w)‖ := by ring_nf
          _ ≤ ‖w‖ + ‖u - w‖ := norm_add_le _ _
          _ < t + τ := by
              rw [show ‖w‖ = t by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), hA.1, mul_one]]
              linarith
          _ = 1 := by dsimp [τ]; ring
      -- For every `m`, on `ball w τ`, `f (φ m) y = f (φ m) w + h_k (φ m) ((y - w) * deriv (f (φ m)) w)`!
      have hmatch_m : ∀ m, ∀ y ∈ Metric.ball w τ,
          f (φ m) y = f (φ m) w + h_k (φ m) ((y - w) * deriv (f (φ m)) w) := by
        intro m
        have hsub : Metric.ball w τ ⊆ Metric.ball (0 : ℂ) 1 := fun y hy => by
          rw [Metric.mem_ball, dist_zero_right]
          have h1 : ‖y - w‖ < τ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          calc ‖y‖ = ‖w + (y - w)‖ := by ring_nf
            _ ≤ ‖w‖ + ‖y - w‖ := norm_add_le _ _
            _ < 1 := by
                rw [show ‖w‖ = t by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), hA.1, mul_one]]
                have hτ_eq : τ = 1 - t := rfl
                linarith
        have hmaps_r : MapsTo (fun y => (y - w) * deriv (f (φ m)) w) (Metric.ball w τ) (Metric.ball 0 (r (φ m))) := fun y hy => by
          have h1 := hF_in_r m ((y - w) / (R : ℂ)) (by
            rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hR_pos), div_lt_one hR_pos]
            exact lt_trans (by simpa [Metric.mem_ball, dist_eq_norm] using hy) (by dsimp [R]; linarith))
          have heq_arg : ((R : ℂ) * deriv (f (φ m)) w) * ((y - w) / (R : ℂ)) = (y - w) * deriv (f (φ m)) w := by
            field_simp [hRc_ne]
          rwa [heq_arg] at h1
        have hg1_diff : DifferentiableOn ℂ (f (φ m)) (Metric.ball w τ) := (hinv (φ m)).2.1.mono hsub
        have hg2_diff : DifferentiableOn ℂ (fun y => f (φ m) w + h_k (φ m) ((y - w) * deriv (f (φ m)) w)) (Metric.ball w τ) :=
          (differentiableOn_const _).add ((hinv_k (φ m)).2.1.comp ((differentiableOn_id.sub (differentiableOn_const w)).mul (differentiableOn_const _)) hmaps_r)
        have hg2_inv : ∀ y ∈ Metric.ball w τ, (P (φ m)).eval (f (φ m) w + h_k (φ m) ((y - w) * deriv (f (φ m)) w)) = y := by
          intro y hy
          have h1 := (hinv_k (φ m)).2.2.2.1 _ (hmaps_r hy)
          simp only [normalizePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] at h1
          change ((P (φ m)).derivative.eval (f (φ m) w))⁻¹ *
            ((P (φ m)).eval (h_k (φ m) ((y - w) * deriv (f (φ m)) w) + f (φ m) w) - (P (φ m)).eval (f (φ m) w)) =
            (y - w) * deriv (f (φ m)) w at h1
          rw [(hinv (φ m)).2.2.2.1 w hw_ball, ← hPk'_eq (φ m)] at h1
          have h2 := congrArg (fun x => (P (φ m)).derivative.eval (f (φ m) w) * x) h1
          rw [← mul_assoc, mul_inv_cancel₀ (hPk'_ne (φ m)), one_mul,
            mul_comm ((P (φ m)).derivative.eval (f (φ m) w)), mul_assoc,
            inv_mul_cancel₀ (hPk'_ne (φ m)), mul_one, add_comm (h_k (φ m) _), hPk'_eq (φ m)] at h2
          linear_combination h2
        -- Local inverse of `P (φ m)` at `f (φ m) w` gives `g₁ =ᶠ[𝓝 w] g₂`, hence on connected `ball w τ`!
        have hP_an : AnalyticAt ℂ (fun z => (P (φ m)).eval z) (f (φ m) w) :=
          (AnalyticOnNhd.eval_polynomial (P (φ m))) _ (Set.mem_univ _)
        have hP'_d : deriv (fun z => (P (φ m)).eval z) (f (φ m) w) ≠ 0 := by
          rw [((P (φ m)).hasDerivAt _).deriv]; exact hPk'_ne (φ m)
        set loc := hP_an.hasStrictDerivAt.localInverse _ _ _ hP'_d
        have hleft : ∀ᶠ z in 𝓝 (f (φ m) w), loc ((P (φ m)).eval z) = z := HasStrictDerivAt.eventually_left_inverse ..
        have hc1 : ContinuousAt (f (φ m)) w := (hg1_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hτ0))).continuousAt
        have hc2 : ContinuousAt (fun y => f (φ m) w + h_k (φ m) ((y - w) * deriv (f (φ m)) w)) w :=
          (hg2_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hτ0))).continuousAt
        have hev : f (φ m) =ᶠ[𝓝 w] fun y => f (φ m) w + h_k (φ m) ((y - w) * deriv (f (φ m)) w) := by
          filter_upwards [hc1.eventually hleft,
            (hc2.tendsto.mono_right (by simp [(hinv_k (φ m)).2.2.1])).eventually hleft,
            Metric.ball_mem_nhds w hτ0] with y hy1 hy2 hyB
          rw [← hy1, ← hy2, (hinv (φ m)).2.2.2.1 y (hsub hyB), hg2_inv y hyB]
        exact (hg1_diff.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
          (hg2_diff.analyticOnNhd Metric.isOpen_ball) (convex_ball w τ).isPreconnected (Metric.mem_ball_self hτ0) hev
      have hu_ζ : (u - w) / (R : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR_pos), div_lt_one hR_pos]
        exact lt_trans (by simpa [Metric.mem_ball, dist_eq_norm] using hu) (by dsimp [R]; linarith)
      have hlim1 : Tendsto (fun j => f (φ (ψ j)) u) atTop (𝓝 (g u)) :=
        (hlim.tendsto_at hu_ball).comp (hφ_mono.comp hψ_mono).tendsto_atTop
      have hlim2 : Tendsto (fun j => f (φ (ψ j)) u) atTop (𝓝 (g_ball u)) := by
        have h1 := ((hlim.tendsto_at hw_ball).comp (hφ_mono.comp hψ_mono).tendsto_atTop).add
          (((tendsto_const_nhds (x := (R : ℂ))).mul ((hlim_d.tendsto_at hw_ball).comp (hφ_mono.comp hψ_mono).tendsto_atTop)).mul
            (hG_loc.tendsto_at hu_ζ))
        refine h1.congr (fun j => ?_)
        rw [hmatch_m (ψ j) u hu]
        dsimp [G_m, F_m]
        have hfk'_ne := deriv_ne_zero_of_injOn Metric.isOpen_ball (hinv (φ (ψ j))).2.1 (hf_inj (φ (ψ j))) w hw_ball
        have heq_arg : ((R : ℂ) * deriv (f (φ (ψ j))) w) * ((u - w) / (R : ℂ)) = (u - w) * deriv (f (φ (ψ j))) w := by
          field_simp [hRc_ne]
        rw [heq_arg]
        congr 1; field_simp [hfk'_ne, hRc_ne]
      exact tendsto_nhds_unique hlim2 hlim1
    -- By identity theorem on connected `𝔻 ∩ ball w R`, `g_ball = g` on `𝔻 ∩ ball w R`!
    have hagree_inter : ∀ u ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball w R, g_ball u = g u := by
      have hconv : IsPreconnected (Metric.ball (0 : ℂ) 1 ∩ Metric.ball w R) :=
        ((convex_ball (0 : ℂ) 1).inter (convex_ball w R)).isPreconnected
      have hopen : IsOpen (Metric.ball (0 : ℂ) 1 ∩ Metric.ball w R) := Metric.isOpen_ball.inter Metric.isOpen_ball
      have hev : g_ball =ᶠ[𝓝 w] g := Filter.eventually_of_mem (Metric.ball_mem_nhds w hτ0) hagree_τ
      exact (hg_ball_diff.mono inter_subset_right |>.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
        (hg_diff.mono inter_subset_left |>.analyticOnNhd hopen) hconv ⟨hw_ball, Metric.mem_ball_self hR_pos⟩ hev
    -- Notice `ball A (ε / 2) ⊆ ball w R`! So gluing `g` and `g_ball` contradicts `IsBoundarySingularity g A`!
    have hballA_sub : Metric.ball A (ε / 2) ⊆ Metric.ball w R := by
      intro u hu
      rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      have hwA : ‖A - w‖ = τ := by
        have heq : A - w = ((1 - t : ℝ) : ℂ) * A := by dsimp [w]; push_cast; ring
        rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ0), hA.1, mul_one]
      calc ‖u - w‖ = ‖(u - A) + (A - w)‖ := by ring_nf
        _ ≤ ‖u - A‖ + ‖A - w‖ := norm_add_le _ _
        _ < R := by dsimp [R]; linarith
    let g_ext : ℂ → ℂ := fun u => if u ∈ Metric.ball (0 : ℂ) 1 then g u else g_ball u
    have hg_ext_diff : DifferentiableOn ℂ g_ext (Metric.ball 0 1 ∪ Metric.ball A (ε / 2)) := by
      intro u hu
      rcases hu with huD | huA
      · have hev : g_ext =ᶠ[𝓝 u] g :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds huD) (fun y hy => by dsimp [g_ext]; rw [if_pos hy])
        exact ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds huD)).congr_of_eventuallyEq hev).differentiableWithinAt
      · have hev : g_ext =ᶠ[𝓝 u] g_ball := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (hballA_sub huA)] with y hy
          dsimp [g_ext]; split_ifs with hyD
          · exact (hagree_inter y ⟨hyD, hy⟩).symm
          · rfl
        exact ((hg_ball_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hballA_sub huA))).congr_of_eventuallyEq hev).differentiableWithinAt
    exact hA.2 (ε / 2) g_ext (half_pos hε) hg_ext_diff (fun z hz => by dsimp [g_ext]; rw [if_pos hz])
  -- Claim 2: Nontangential escape `‖g z‖ → ∞` in any Stolz cone `{z ∈ 𝔻 | ‖z - A‖ ≤ M (1 - ‖z‖)}`!
  have hclaim2 : ∀ A : ℂ, IsBoundarySingularity g A → ∀ M : ℝ, 1 ≤ M →
      Tendsto (fun z => ‖g z‖)
        (𝓝[{z ∈ Metric.ball (0 : ℂ) 1 | ‖z - A‖ ≤ M * (1 - ‖z‖)}] A) atTop := by
    intro A hA M hM
    set Cone : Set ℂ := {z ∈ Metric.ball (0 : ℂ) 1 | ‖z - A‖ ≤ M * (1 - ‖z‖)}
    -- For every `z ∈ Cone` with `1 / 2 ≤ ‖z‖`, compare `z` to `w = ‖z‖ * A`:
    -- `‖mobiusDisk w z‖ ≤ θ_M < 1` uniformly!
    set θ : ℝ := 2 * M / Real.sqrt (1 + 4 * M ^ 2)
    have hθ_lt1 : θ < 1 := by
      dsimp [θ]; rw [div_lt_one (Real.sqrt_pos.mpr (by positivity))]
      calc 2 * M = Real.sqrt ((2 * M) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt (1 + 4 * M ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    have hθ_nn : 0 ≤ θ := by dsimp [θ]; positivity
    set c_stolz : ℝ := ((1 - θ) ^ 2 / (1 + θ) ^ 2) * (3 / (25 * J)) / 8
    have hc_stolz_pos : 0 < c_stolz := by
      dsimp [c_stolz]
      have : 0 < 1 - θ := by linarith
      have : 0 < 1 + θ := by linarith
      positivity
    have hkoebe_cone : ∀ z ∈ Cone, 1 / 2 ≤ ‖z‖ → Metric.ball (g z) c_stolz ⊆ g '' Metric.ball 0 1 := by
      intro z hz hz_half
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz.1
      have h1mz : 0 < 1 - ‖z‖ := by linarith
      set w : ℂ := (‖z‖ : ℂ) * A
      have hw_norm : ‖w‖ = ‖z‖ := by
        dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), hA.1, mul_one]
      have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hw_norm ▸ hz1)
      have hzw_le : ‖z - w‖ ≤ 2 * M * (1 - ‖z‖) := by
        have hAw : ‖A - w‖ = 1 - ‖z‖ := by
          have : A - w = ((1 - ‖z‖ : ℝ) : ℂ) * A := by dsimp [w]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt h1mz), hA.1, mul_one]
        calc ‖z - w‖ = ‖(z - A) + (A - w)‖ := by ring_nf
          _ ≤ ‖z - A‖ + ‖A - w‖ := norm_add_le _ _
          _ ≤ M * (1 - ‖z‖) + (1 - ‖z‖) := add_le_add hz.2 (le_of_eq hAw)
          _ ≤ 2 * M * (1 - ‖z‖) := by nlinarith [hM, h1mz]
      have hmob_le : ‖mobiusDisk w z‖ ≤ θ := by
        have hden_ne : 1 - star w * z ≠ 0 := mobiusDisk_denom_ne_zero (hw_norm ▸ hz1) (le_of_lt hz1)
        have hdiff : ‖1 - star w * z‖ ^ 2 - ‖z - w‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
          simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
        have hprod_ge : (1 - ‖z‖) ^ 2 ≤ (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
          rw [hw_norm]; nlinarith [norm_nonneg z]
        have hrat_sq : ‖mobiusDisk w z‖ ^ 2 ≤ θ ^ 2 := by
          rw [mobiusDisk, norm_div, div_pow]
          have hθsq : θ ^ 2 = (2 * M) ^ 2 / (1 + 4 * M ^ 2) := by
            dsimp [θ]; rw [div_pow, Real.sq_sqrt (by positivity)]
          rw [hθsq, div_le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hden_ne)) (by positivity)]
          have hzw_sq : ‖z - w‖ ^ 2 ≤ (2 * M) ^ 2 * (1 - ‖z‖) ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg _) hzw_le 2; linarith [show (2 * M * (1 - ‖z‖)) ^ 2 = (2 * M) ^ 2 * (1 - ‖z‖) ^ 2 by ring]
          nlinarith [hdiff, hprod_ge]
        nlinarith [norm_nonneg (mobiusDisk w z), hθ_nn]
      have hdist := koebe_hyperbolic_distortion hg_diff hg_inj hz.1 hw_ball
      have hmono_fac : (1 - θ) ^ 2 / (1 + θ) ^ 2 ≤
          (1 - ‖mobiusDisk w z‖) ^ 2 / (1 + ‖mobiusDisk w z‖) ^ 2 := by
        refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
          (by positivity) (pow_le_pow_left₀ (by linarith [norm_nonneg (mobiusDisk w z)]) (by linarith) 2)
      have hrad_ge := hclaim1 A hA ‖z‖ (by linarith) hz1
      have h1mw2_ge : (1 - ‖z‖) ≤ 1 - ‖w‖ ^ 2 := by rw [hw_norm]; nlinarith [norm_nonneg z]
      have hder_ge : ((1 - θ) ^ 2 / (1 + θ) ^ 2) * (3 / (25 * J)) ≤ (1 - ‖z‖ ^ 2) * ‖deriv g z‖ := by
        have h1 : 3 / (25 * J) ≤ (1 - ‖w‖ ^ 2) * ‖deriv g w‖ :=
          le_trans hrad_ge (mul_le_mul_of_nonneg_right h1mw2_ge (norm_nonneg _))
        have h2 : ((1 - θ) ^ 2 / (1 + θ) ^ 2) * (3 / (25 * J)) ≤
            ((1 - ‖mobiusDisk w z‖) ^ 2 / (1 + ‖mobiusDisk w z‖) ^ 2) * ((1 - ‖w‖ ^ 2) * ‖deriv g w‖) :=
          mul_le_mul hmono_fac h1 (by positivity) (by positivity)
        exact le_trans h2 hdist
      have hrad_koebe : c_stolz ≤ (1 - ‖z‖) * ‖deriv g z‖ / 4 := by
        have h1 : (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ≤ 2 * ((1 - ‖z‖) * ‖deriv g z‖) := by
          have : 1 - ‖z‖ ^ 2 = (1 + ‖z‖) * (1 - ‖z‖) := by ring
          rw [this]
          have hnn := mul_nonneg (le_of_lt h1mz) (norm_nonneg (deriv g z))
          nlinarith
        dsimp [c_stolz]; linarith
      have hball_sub_D : Metric.ball z (1 - ‖z‖) ⊆ Metric.ball (0 : ℂ) 1 := fun u hu => by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖u - z‖ < 1 - ‖z‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
        calc ‖u‖ = ‖z + (u - z)‖ := by ring_nf
          _ ≤ ‖z‖ + ‖u - z‖ := norm_add_le _ _
          _ < 1 := by linarith
      exact (Metric.ball_subset_ball hrad_koebe).trans
        ((koebe_quarter_general h1mz (hg_diff.mono hball_sub_D) (hg_inj.mono hball_sub_D)).trans
          (image_mono hball_sub_D))
    -- Now prove `‖g z‖ → ∞` along `𝓝[Cone] A` by compactness + inverse continuity on `g '' 𝔻`!
    rw [Filter.tendsto_atTop]
    intro B
    by_contra hnot
    have hex_seq : ∀ n : ℕ, ∃ z ∈ Cone, dist z A < 1 / ((n : ℝ) + 3) ∧ ‖g z‖ < B := by
      intro n
      by_contra hall; push Not at hall
      apply hnot
      refine Filter.eventually_of_mem
        (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds A (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 3)))) ?_
      rintro z ⟨hzC, hzB⟩
      exact hall z hzC (by simpa [Metric.mem_ball] using hzB)
    choose z hzC hz_dist hgz_lt using hex_seq
    have hz_lim : Tendsto z atTop (𝓝 A) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
      refine ⟨N, fun n hn => lt_trans (hz_dist n) (lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)) hN)⟩
    have hgz_cb : ∀ n, g (z n) ∈ Metric.closedBall (0 : ℂ) (max B 1) := fun n =>
      mem_closedBall_zero_iff.mpr (le_trans (le_of_lt (hgz_lt n)) (le_max_left _ _))
    obtain ⟨w_lim, _, φ, hφ_mono, hw_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) (max B 1)).tendsto_subseq hgz_cb
    -- For large `k`, `‖z (φ k)‖ ≥ 1/2` and `w_lim ∈ ball (g (z (φ k))) c_stolz ⊆ g '' 𝔻`!
    have hbig : ∀ᶠ k in atTop, 1 / 2 ≤ ‖z (φ k)‖ ∧ dist (g (z (φ k))) w_lim < c_stolz := by
      have h1 : ∀ᶠ k in atTop, 1 / 2 < ‖z (φ k)‖ :=
        ((hz_lim.comp hφ_mono.tendsto_atTop).norm).eventually (Ioi_mem_nhds (by rw [hA.1]; norm_num))
      have h2 := (Metric.tendsto_atTop.mp hw_lim c_stolz hc_stolz_pos)
      filter_upwards [h1, Filter.eventually_ge_atTop h2.choose] with k hk1 hk2
      exact ⟨le_of_lt hk1, h2.choose_spec k hk2⟩
    obtain ⟨k₀, hk₀_half, hk₀_dist⟩ := hbig.exists
    have hw_in_img : w_lim ∈ g '' Metric.ball 0 1 :=
      hkoebe_cone (z (φ k₀)) (hzC (φ k₀)) hk₀_half (by simpa [Metric.mem_ball, dist_comm] using hk₀_dist)
    -- By continuity of `g⁻¹` on open `g '' 𝔻`, `z (φ k) = g⁻¹ (g (z (φ k))) → g⁻¹ w_lim ∈ 𝔻`, contradicting `‖z (φ k)‖ → 1`!
    have himg_open : IsOpen (g '' Metric.ball 0 1) := by
      have han := hg_diff.analyticOnNhd Metric.isOpen_ball
      have hnc : ¬ (∃ c : ℂ, ∀ u ∈ Metric.ball (0 : ℂ) 1, g u = c) := by
        rintro ⟨c, hc⟩
        have hev : g =ᶠ[𝓝 (0 : ℂ)] fun _ => c := Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hc
        exact one_ne_zero (by rw [← hg'0, hev.deriv_eq, deriv_const])
      exact (han.is_constant_or_isOpen (convex_ball 0 1).isPreconnected).resolve_left hnc
        (Metric.ball 0 1) Subset.rfl Metric.isOpen_ball
    obtain ⟨hginv_diff, hginv_left, _, hginv_mem⟩ :=
      differentiableOn_invFunOn_of_bijOn Metric.isOpen_ball himg_open hg_diff ⟨mapsTo_image g _, hg_inj, surjOn_image g _⟩
    have hz_lim2 : Tendsto (fun k => z (φ k)) atTop (𝓝 (Function.invFunOn g (Metric.ball 0 1) w_lim)) := by
      have hc := (hginv_diff.differentiableAt (himg_open.mem_nhds hw_in_img)).continuousAt
      refine (hc.tendsto.comp hw_lim).congr (fun k => hginv_left _ (hzC (φ k)).1)
    have hA_eq : A = Function.invFunOn g (Metric.ball 0 1) w_lim :=
      tendsto_nhds_unique (hz_lim.comp hφ_mono.tendsto_atTop) hz_lim2
    have hlt1 : ‖A‖ < 1 := mem_ball_zero_iff.mp (hA_eq ▸ hginv_mem w_lim hw_in_img)
    linarith [hA.1]
  -- Claim 3: Any limit `A` of first singular targets `v_k` of `f_k` is a boundary singularity of `g`!
  have hclaim3 : ∀ (v c₁ : ℕ → ℂ) (A : ℂ),
      (∀ k, IsFirstSingularTarget (P k) (f k) 1 (v k) (c₁ k)) →
      Tendsto v atTop (𝓝 A) → IsBoundarySingularity g A := by
    intro v c₁ A hsing hv_lim
    have hA_norm : ‖A‖ = 1 :=
      tendsto_nhds_unique (hv_lim.norm) (by simp [fun k => (hsing k).1])
    refine ⟨hA_norm, fun ε g_ext hε hg_ext_diff hg_ext_eq => ?_⟩
    -- At every `t ∈ (0, 1)`, show `r_k / ‖f_k'(t A)‖ → 1 - t` because `v_k → A` is a singular value of `f_k`!
    have hrad_ge : ∀ t ∈ Ioo (0 : ℝ) 1, 3 / (25 * J) ≤ (1 - t) * ‖deriv g ((t : ℂ) * A)‖ := by
      intro t ht
      set w : ℂ := (t : ℂ) * A
      set τ : ℝ := 1 - t
      have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1), hA_norm, mul_one]; exact ht.2
      have hPk'_ne : ∀ k, (P k).derivative.eval (f k w) ≠ 0 := fun k => by
        have hf_at := ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)).hasDerivAt
        have hcomp := ((P k).hasDerivAt (f k w)).comp w hf_at
        have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 w :=
          (hasDerivAt_id w).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_ball) (fun u hu => (hinv k).2.2.2.1 u hu))
        exact left_ne_zero_of_mul_eq_one (hcomp.unique hid)
      have hPk'_eq : ∀ k, ((P k).derivative.eval (f k w))⁻¹ = deriv (f k) w := fun k => by
        have hf_at := ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)).hasDerivAt
        have hcomp := ((P k).hasDerivAt (f k w)).comp w hf_at
        have hid : HasDerivAt (fun u => (P k).eval (f k u)) 1 w :=
          (hasDerivAt_id w).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw_ball) (fun u hu => (hinv k).2.2.2.1 u hu))
        exact (eq_inv_of_mul_eq_one_right (hcomp.unique hid)).symm
      refine hlocal_mass_step A hA_norm t ht.1 ht.2
        (fun k => exists_first_inverse_branch_and_singular_target (d k) (hd2 k) _
          (affine_invariance (d k) (hd2 k) (P k) (hnorm k).1 (f k w) (hPk'_ne k)).1) ?_
      intro r hrb
      choose h_k hinv_k using hrb
      -- Sandwich `τ ≤ r k / ‖f_k' w‖ ≤ ‖v k - w‖` (since `v k` is singular for `f_k`, so `h_k` cannot cover `v k`!),
      -- and `‖v k - w‖ → ‖A - t A‖ = 1 - t = τ`!
      have hlo : ∀ k, τ ≤ r k / ‖deriv (f k) w‖ := fun k => by
        by_contra hlt; push Not at hlt
        have hfk'_pos : 0 < ‖deriv (f k) w‖ :=
          norm_pos_iff.mpr (deriv_ne_zero_of_injOn Metric.isOpen_ball (hinv k).2.1 (hf_inj k) w hw_ball)
        have hr_lt : r k < τ * ‖deriv (f k) w‖ := (div_lt_iff₀ hfk'_pos).mp hlt
        let g_loc : ℂ → ℂ := fun u => f k (w + (P k).derivative.eval (f k w) * u) - f k w
        have hmaps : MapsTo (fun u : ℂ => w + (P k).derivative.eval (f k w) * u)
            (Metric.ball 0 (τ * ‖deriv (f k) w‖)) (Metric.ball 0 1) := fun u hu => by
          have hun : ‖u‖ < τ * ‖deriv (f k) w‖ := mem_ball_zero_iff.mp hu
          have hPkn : ‖(P k).derivative.eval (f k w)‖ = ‖deriv (f k) w‖⁻¹ := by rw [← hPk'_eq k, norm_inv, inv_inv]
          rw [Metric.mem_ball, dist_zero_right]
          calc ‖w + (P k).derivative.eval (f k w) * u‖ ≤ ‖w‖ + ‖(P k).derivative.eval (f k w)‖ * ‖u‖ := by
                rw [← norm_mul]; exact norm_add_le _ _
            _ < 1 := by
                rw [hPkn, show ‖w‖ = t by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1), hA_norm, mul_one]]
                have := mul_lt_mul_of_pos_left hun (inv_pos.mpr hfk'_pos)
                rw [← mul_assoc, mul_comm ‖deriv (f k) w‖⁻¹ τ, mul_assoc, inv_mul_cancel₀ (ne_of_gt hfk'_pos), mul_one] at this
                have hτ_eq : τ = 1 - t := rfl
                linarith
        exact (hinv_k k).2.2.2.2 (τ * ‖deriv (f k) w‖) g_loc hr_lt
          (((hinv k).2.1.comp ((differentiableOn_const w).add ((differentiableOn_const _).mul differentiableOn_id))
            hmaps).sub (differentiableOn_const _))
          (by simp [g_loc])
          (fun u hu => by
            simp only [normalizePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
              Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, g_loc]
            change ((P k).derivative.eval (f k w))⁻¹ *
              ((P k).eval (f k (w + (P k).derivative.eval (f k w) * u) - f k w + f k w) - (P k).eval (f k w)) = u
            rw [sub_add_cancel, (hinv k).2.2.2.1 _ (hmaps hu), (hinv k).2.2.2.1 w hw_ball, add_sub_cancel_left,
              ← mul_assoc, inv_mul_cancel₀ (hPk'_ne k), one_mul])
      have hhi : ∀ k, r k / ‖deriv (f k) w‖ ≤ ‖v k - w‖ := fun k => by
        by_contra hgt; push Not at hgt
        have hfk'_pos : 0 < ‖deriv (f k) w‖ :=
          norm_pos_iff.mpr (deriv_ne_zero_of_injOn Metric.isOpen_ball (hinv k).2.1 (hf_inj k) w hw_ball)
        have hPkn : ‖(P k).derivative.eval (f k w)‖ = ‖deriv (f k) w‖⁻¹ := by rw [← hPk'_eq k, norm_inv, inv_inv]
        have hvk_in : (v k - w) / (P k).derivative.eval (f k w) ∈ Metric.ball (0 : ℂ) (r k) := by
          rw [Metric.mem_ball, dist_zero_right, norm_div, hPkn, div_inv_eq_mul]
          exact (lt_div_iff₀ hfk'_pos).mp hgt
        -- Along the segment from `w` to `v k` (Wait: `s ↦ s * v k` enters `ball w (r k / ‖f_k' w‖)` near `s = 1`,
        -- where `f k (s * v k) = f k w + h_k ((s * v k - w) / P_k'(f_k w))`!)
        -- Even simpler: `ball w (r k / ‖f_k' w‖) ∩ ball 0 1` is convex, contains `w`, and contains `s * v k` for `s` near `1⁻`!
        set R_k := r k / ‖deriv (f k) w‖
        have hvk_ball : v k ∈ Metric.ball w R_k := by simpa [Metric.mem_ball, dist_eq_norm] using hgt
        let g_w : ℂ → ℂ := fun u => f k w + h_k k ((u - w) / (P k).derivative.eval (f k w))
        have hg_w_maps : MapsTo (fun u => (u - w) / (P k).derivative.eval (f k w)) (Metric.ball w R_k) (Metric.ball 0 (r k)) := fun u hu => by
          rw [Metric.mem_ball, dist_zero_right, norm_div, hPkn, div_inv_eq_mul]
          exact (lt_div_iff₀ hfk'_pos).mp (by simpa [Metric.mem_ball, dist_eq_norm] using hu)
        have hg_w_diff : DifferentiableOn ℂ g_w (Metric.ball w R_k) :=
          (differentiableOn_const _).add ((hinv_k k).2.1.comp ((differentiableOn_id.sub (differentiableOn_const w)).div_const _) hg_w_maps)
        have hg_w_inv : ∀ u ∈ Metric.ball w R_k, (P k).eval (g_w u) = u := fun u hu => by
          have h1 := (hinv_k k).2.2.2.1 _ (hg_w_maps hu)
          simp only [normalizePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
            Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X] at h1
          change ((P k).derivative.eval (f k w))⁻¹ *
            ((P k).eval (h_k k ((u - w) / (P k).derivative.eval (f k w)) + f k w) - (P k).eval (f k w)) =
            (u - w) / (P k).derivative.eval (f k w) at h1
          rw [(hinv k).2.2.2.1 w hw_ball] at h1
          have h2 := congrArg (fun x => (P k).derivative.eval (f k w) * x) h1
          rw [← mul_assoc, mul_inv_cancel₀ (hPk'_ne k), one_mul, mul_div_cancel₀ _ (hPk'_ne k),
            add_comm (h_k k _)] at h2
          dsimp [g_w]; linear_combination h2
        -- On convex `ball 0 1 ∩ ball w R_k`, `g_w = f k`!
        have hagree : ∀ u ∈ Metric.ball (0 : ℂ) 1 ∩ Metric.ball w R_k, g_w u = f k u := by
          have hP_an : AnalyticAt ℂ (fun z => (P k).eval z) (f k w) := (AnalyticOnNhd.eval_polynomial (P k)) _ (Set.mem_univ _)
          have hP'_d : deriv (fun z => (P k).eval z) (f k w) ≠ 0 := by rw [((P k).hasDerivAt _).deriv]; exact hPk'_ne k
          set loc := hP_an.hasStrictDerivAt.localInverse _ _ _ hP'_d
          have hleft : ∀ᶠ z in 𝓝 (f k w), loc ((P k).eval z) = z := HasStrictDerivAt.eventually_left_inverse ..
          have hR_pos : 0 < R_k := lt_of_le_of_lt (norm_nonneg _) hgt
          have hc1 := (hg_w_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR_pos))).continuousAt
          have hc2 := ((hinv k).2.1.differentiableAt (Metric.isOpen_ball.mem_nhds hw_ball)).continuousAt
          have hev : g_w =ᶠ[𝓝 w] f k := by
            filter_upwards [(hc1.tendsto.mono_right (by simp [g_w, (hinv_k k).2.2.1])).eventually hleft,
              hc2.eventually hleft, Metric.isOpen_ball.mem_nhds hw_ball, Metric.ball_mem_nhds w hR_pos] with u hu1 hu2 huD huR
            rw [← hu1, ← hu2, hg_w_inv u huR, (hinv k).2.2.2.1 u huD]
          exact (hg_w_diff.mono inter_subset_right |>.analyticOnNhd (Metric.isOpen_ball.inter Metric.isOpen_ball)).eqOn_of_preconnected_of_eventuallyEq
            ((hinv k).2.1.mono inter_subset_left |>.analyticOnNhd (Metric.isOpen_ball.inter Metric.isOpen_ball))
            ((convex_ball (0 : ℂ) 1).inter (convex_ball w R_k)).isPreconnected ⟨hw_ball, Metric.mem_ball_self hR_pos⟩ hev
        -- Letting `s → 1⁻` along `s * v k`, `g_w (v k) = c₁ k`, contradicting `P_k'(g_w (v k)) ≠ 0` vs `P_k'(c₁ k) = 0`!
        have hlim1 : Tendsto (fun s : ℝ => g_w ((s : ℂ) * v k)) (𝓝[<] 1) (𝓝 (g_w (v k))) := by
          have hpt1 : ((1 : ℝ) : ℂ) * v k = v k := by simp
          have hga : ContinuousAt g_w (((1 : ℝ) : ℂ) * v k) := by
            rw [hpt1]; exact (hg_w_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hvk_ball)).continuousAt
          have hc : ContinuousAt (fun s : ℝ => g_w ((s : ℂ) * v k)) 1 :=
            ContinuousAt.comp (g := g_w) (f := fun s : ℝ => (s : ℂ) * v k) hga
              (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
          simpa [hpt1] using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hlim2 : Tendsto (fun s : ℝ => g_w ((s : ℂ) * v k)) (𝓝[<] 1) (𝓝 (c₁ k)) := by
          refine (hsing k).2.2.2.congr' ?_
          have hmem_ev : ∀ᶠ s : ℝ in 𝓝[<] 1, (s : ℂ) * v k ∈ Metric.ball w R_k := by
            have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * v k) 1 := Complex.continuous_ofReal.continuousAt.mul continuousAt_const
            have hmem : Metric.ball w R_k ∈ 𝓝 (((1 : ℝ) : ℂ) * v k) := by
              rw [Complex.ofReal_one, one_mul]; exact Metric.isOpen_ball.mem_nhds hvk_ball
            exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually hmem
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hmem_ev] with s hs hsR
          have hsD : (s : ℂ) * v k ∈ Metric.ball (0 : ℂ) 1 := by
            rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hs.1), (hsing k).1, mul_one]; exact hs.2
          exact (hagree _ ⟨hsD, hsR⟩).symm
        have heq_c : g_w (v k) = c₁ k := tendsto_nhds_unique hlim1 hlim2
        have hg_at := (hg_w_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hvk_ball)).hasDerivAt
        have hcomp := ((P k).hasDerivAt (g_w (v k))).comp (v k) hg_at
        have hid : HasDerivAt (fun u => (P k).eval (g_w u)) 1 (v k) :=
          (hasDerivAt_id (v k)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hvk_ball) (fun u hu => hg_w_inv u hu))
        have h1 := hcomp.unique hid
        rw [heq_c, (hsing k).2.1, zero_mul] at h1
        exact zero_ne_one h1
      have hhi_lim : Tendsto (fun k => ‖v k - w‖) atTop (𝓝 τ) := by
        have h1 : Tendsto (fun k => ‖v k - w‖) atTop (𝓝 ‖A - w‖) := (hv_lim.sub tendsto_const_nhds).norm
        have hAw : ‖A - w‖ = τ := by
          have : A - w = ((1 - t : ℝ) : ℂ) * A := by dsimp [w]; push_cast; ring
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.2]), hA_norm, mul_one]
        rwa [hAw] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_lim
        (Eventually.of_forall hlo) (Eventually.of_forall hhi)
    -- Contradict `hg_ext_diff`: `deriv g_ext` is continuous at `A`, so `(1 - t) ‖deriv g (t A)‖ → 0` as `t → 1⁻`!
    have hopen_u : IsOpen (Metric.ball (0 : ℂ) 1 ∪ Metric.ball A ε) := Metric.isOpen_ball.union Metric.isOpen_ball
    have hdg_cont : ContinuousAt (deriv g_ext) A :=
      ((hg_ext_diff.deriv hopen_u).differentiableAt (hopen_u.mem_nhds (Or.inr (Metric.mem_ball_self hε)))).continuousAt
    have hlim0 : Tendsto (fun t : ℝ => (1 - t) * ‖deriv g_ext ((t : ℂ) * A)‖) (𝓝[<] 1) (𝓝 0) := by
      have hpt1 : ((1 : ℝ) : ℂ) * A = A := by simp
      have hda : ContinuousAt (deriv g_ext) (((1 : ℝ) : ℂ) * A) := by rwa [hpt1]
      have hcomp_c : ContinuousAt (fun t : ℝ => deriv g_ext ((t : ℂ) * A)) 1 :=
        ContinuousAt.comp (g := deriv g_ext) (f := fun t : ℝ => (t : ℂ) * A) hda
          ((Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).mul continuousAt_const)
      have hc : ContinuousAt (fun t : ℝ => (1 - t) * ‖deriv g_ext ((t : ℂ) * A)‖) 1 :=
        (continuousAt_const.sub continuousAt_id).mul hcomp_c.norm
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hlim0_g : Tendsto (fun t : ℝ => (1 - t) * ‖deriv g ((t : ℂ) * A)‖) (𝓝[<] 1) (𝓝 0) := by
      refine hlim0.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      have ht_ball : (t : ℂ) * A ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht.1), hA_norm, mul_one]; exact ht.2
      have hev : g_ext =ᶠ[𝓝 ((t : ℂ) * A)] g :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht_ball) hg_ext_eq
      rw [hev.deriv_eq]
    have hge0 : 3 / (25 * J) ≤ 0 :=
      ge_of_tendsto hlim0_g (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => hrad_ge t ht)
    have hpos : 0 < 3 / (25 * J) := by positivity
    linarith
  exact ⟨hclaim1, hclaim2, hclaim3⟩

end DualSmale.Proofs
end
end




