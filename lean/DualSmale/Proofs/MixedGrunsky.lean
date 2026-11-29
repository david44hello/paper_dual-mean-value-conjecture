/-
DualSmale — mixed Grunsky area estimate (Lemma 2.1) and two-sided Green kernel-to-secant bound (Corollary 2.2).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.AffineAndEquality
public import DualSmale.Proofs.HomologicalCauchy
public import DualSmale.Proofs.RiemannMappingFull
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Filter Set MeasureTheory
open scoped Topology BigOperators Classical

/-! ### Part 1: Elementary Complex Area & Polar-Coordinate Change-of-Variables Helpers -/

private lemma det_complex_mul_eq_norm_sq (a : ℂ) :
    (a • (1 : ℂ →L[ℝ] ℂ)).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, smul_eq_mul]

private lemma integral_image_holomorphic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (h : ℂ → ℝ) :
    ∫ w in f '' U, h w = ∫ z in U, ‖deriv f z‖ ^ 2 * h (f z) := by
  have hfd : ∀ z ∈ U, HasFDerivWithinAt f ((deriv f z) • (1 : ℂ →L[ℝ] ℂ)) U z := fun z hz =>
    (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet hfd hinj h]
  refine MeasureTheory.setIntegral_congr_fun hU.measurableSet (fun z _ => ?_)
  rw [det_complex_mul_eq_norm_sq, abs_of_nonneg (sq_nonneg _), smul_eq_mul]

private lemma integral_image_holomorphic_complex {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (h : ℂ → ℂ) :
    ∫ w in f '' U, h w = ∫ z in U, ((‖deriv f z‖ ^ 2 : ℝ) : ℂ) * h (f z) := by
  have hfd : ∀ z ∈ U, HasFDerivWithinAt f ((deriv f z) • (1 : ℂ →L[ℝ] ℂ)) U z := fun z hz =>
    (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet hfd hinj h]
  refine MeasureTheory.setIntegral_congr_fun hU.measurableSet (fun z _ => ?_)
  rw [det_complex_mul_eq_norm_sq, abs_of_nonneg (sq_nonneg _), Complex.real_smul]

private lemma integral_square_eq_iterated (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) (h : ℂ → ℂ)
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
    refine MeasureTheory.setIntegral_congr_fun (by rw [hpre]; exact (isClosed_Icc.reProdIm isClosed_Icc).measurableSet)
      (fun z _ => ?_)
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

private lemma integral_annulus_polar {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (h : ℂ → ℂ) (hcont : ContinuousOn h {z : ℂ | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂}) :
    ∫ z in {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}, h z =
      ∫ ρ in r₁..r₂, ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((ρ : ℝ) : ℂ) * h ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let Φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  let S : Set (ℝ × ℝ) := Set.Ioo r₁ r₂ ×ˢ Set.Ioo 0 (2 * Real.pi)
  let A : Set ℂ := {z : ℂ | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  let ray : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.im = 0}
  have hS_open : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hΦ_inj : InjOn Φ S := by
    rintro ⟨ρ₁, θ₁⟩ h1 ⟨ρ₂, θ₂⟩ h2 heq
    have hρ₁ : 0 < ρ₁ := lt_trans hr₁ h1.1.1
    have hρ₂ : 0 < ρ₂ := lt_trans hr₁ h2.1.1
    have hnorm := congr_arg norm heq
    simp only [Φ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ₁),
      Real.norm_of_nonneg (le_of_lt hρ₂), Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    subst hnorm
    have hρ₁_ne : (ρ₁ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ₁
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
      mul_left_cancel₀ hρ₁_ne heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hk_real : θ₁ = θ₂ + (k : ℝ) * (2 * Real.pi) := by
      have him := congr_arg Complex.im hk
      simp [Complex.mul_im, Complex.I_re, Complex.I_im] at him
      linarith
    have hk0 : k = 0 := by
      have hlt1 : θ₁ - θ₂ < 2 * Real.pi := by linarith [h1.2.2, h2.2.1]
      have hgt1 : -(2 * Real.pi) < θ₁ - θ₂ := by linarith [h1.2.1, h2.2.2]
      have hpi : 0 < 2 * Real.pi := by positivity
      have hk_lt : (k : ℝ) < 1 := by nlinarith
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have hk1 : k < 1 := by exact_mod_cast hk_lt
      have hk2 : -1 < k := by exact_mod_cast hk_gt
      omega
    subst hk0
    simp at hk_real
    exact Prod.ext rfl hk_real
  have hΦ_img : Φ '' S = A \ ray := by
    ext z
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
      have hρ_pos : 0 < ρ := lt_trans hr₁ hρ1
      refine ⟨?_, ?_⟩
      · change r₁ < ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
          ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < r₂
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨hρ1, hρ2⟩
      · rintro ⟨hre, him⟩
        have him' : ρ * Real.sin θ = 0 := by
          simpa [Φ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him
        have hre' : 0 ≤ ρ * Real.cos θ := by
          simpa [Φ, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
        have hsin0 : Real.sin θ = 0 := (mul_eq_zero.mp him').resolve_left (ne_of_gt hρ_pos)
        have hcos_nn : 0 ≤ Real.cos θ := nonneg_of_mul_nonneg_right hre' hρ_pos
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
        have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, hθ1]
        have hk_lt : (k : ℝ) < 2 := by nlinarith [Real.pi_pos, hθ2]
        have hk1 : k = 1 := by
          have ha : 0 < k := by exact_mod_cast hk_gt
          have hb : k < 2 := by exact_mod_cast hk_lt
          omega
        subst hk1
        have hθpi : θ = Real.pi := by simp at hk; exact hk.symm
        rw [hθpi, Real.cos_pi] at hcos_nn
        linarith
    · rintro ⟨⟨hz1, hz2⟩, hzray⟩
      have hz_pos : 0 < ‖z‖ := lt_trans hr₁ hz1
      set ρ : ℝ := ‖z‖
      set θ : ℝ := if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi
      have harg_gt : -Real.pi < z.arg := Complex.neg_pi_lt_arg z
      have harg_le : z.arg ≤ Real.pi := Complex.arg_le_pi z
      have hθ_pos : 0 < θ := by
        dsimp [θ]
        split_ifs with h0
        · rcases lt_or_eq_of_le h0 with hlt | heq
          · exact hlt
          · exfalso
            apply hzray
            have h1 := Complex.arg_eq_zero_iff.mp heq.symm
            exact h1
        · linarith
      have hθ_lt : θ < 2 * Real.pi := by
        dsimp [θ]
        split_ifs with h0
        · linarith [Real.pi_pos]
        · linarith
      refine ⟨(ρ, θ), ⟨⟨hz1, hz2⟩, ⟨hθ_pos, hθ_lt⟩⟩, ?_⟩
      dsimp [Φ, θ, ρ]
      split_ifs with h0
      · exact Complex.norm_mul_exp_arg_mul_I z
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
        rw [h2pi, mul_one]
        exact Complex.norm_mul_exp_arg_mul_I z
  have hray_null : volume ray = 0 := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hpre : ray = Complex.measurableEquivRealProd ⁻¹' (Set.Ici (0 : ℝ) ×ˢ ({0} : Set ℝ)) := by
      ext z; simp [ray, Complex.measurableEquivRealProd_apply]
    rw [hpre, hmp.measure_preimage (MeasurableSet.prod measurableSet_Ici (measurableSet_singleton 0)).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have hAE : (A : Set ℂ) =ᵐ[volume] Φ '' S := by
    rw [hΦ_img]
    exact (MeasureTheory.ae_eq_set.mpr ⟨by
      have : A \ (A \ ray) ⊆ ray := fun z hz => by
        by_contra hn; exact hz.2 ⟨hz.1, hn⟩
      exact measure_mono_null this hray_null,
      by simp [Set.diff_subset]⟩)
  rw [MeasureTheory.setIntegral_congr_set hAE]
  -- Pull back via `Complex.measurableEquivRealProd` and Jacobian on `ℝ × ℝ`
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * Real.cos p.2, p.1 * Real.sin p.2)
  have hΨ_eq : ∀ p : ℝ × ℝ, Complex.measurableEquivRealProd (Φ p) = Ψ p := fun p => by
    simp [Φ, Ψ, Complex.measurableEquivRealProd_apply, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have hΨ_inj : InjOn Ψ S := fun p1 h1 p2 h2 heq => by
    apply hΦ_inj h1 h2
    apply Complex.measurableEquivRealProd.injective
    rw [hΨ_eq p1, hΨ_eq p2, heq]
  have hΨ_fderiv : ∀ p ∈ S,
      HasFDerivWithinAt Ψ
        (ContinuousLinearMap.prod
          ((p.1 * (-Real.sin p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
          ((p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ +
            Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)) S p := by
    intro p _
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.cos q.2)
        (Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.1 * (-Real.sin p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have ha : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hasFDerivAt_fst
      have hb : HasFDerivAt (fun q : ℝ × ℝ => Real.cos q.2)
          ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
          hasFDerivAt_snd
        exact ((Real.hasDerivAt_cos p.2).comp_hasFDerivAt p hsnd).congr_fderiv (by rw [neg_smul])
      have hm := ha.fun_mul hb
      convert hm using 1
      ext <;> simp <;> ring
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.1 * Real.sin q.2)
        (Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have ha : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
        hasFDerivAt_fst
      have hb : HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.2)
          ((Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
        have hsnd : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
          hasFDerivAt_snd
        simpa [Function.comp_def] using (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p hsnd
      have hm := ha.fun_mul hb
      convert hm using 1
      ext <;> simp <;> ring
    have hp := h1.prodMk h2
    convert hp.hasFDerivWithinAt using 1
    ext <;> simp <;> ring
  have hdet_Ψ : ∀ p : ℝ × ℝ,
      (ContinuousLinearMap.prod
        ((p.1 * (-Real.sin p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)).det = p.1 := by
    intro p
    let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
      Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hb0 : b 0 = (1, 0) := by simp [b, LinearEquiv.finTwoArrow]
    have hb1 : b 1 = (0, 1) := by simp [b, LinearEquiv.finTwoArrow]
    simp [LinearMap.toMatrix_apply, b, hb0, hb1]
    linear_combination p.1 * Real.cos_sq_add_sin_sq p.2
  have hmp := Complex.volume_preserving_equiv_real_prod
  have himg_eq : Complex.measurableEquivRealProd ⁻¹' (Ψ '' S) = Φ '' S := by
    ext z
    constructor
    · rintro ⟨p, hp, heq⟩
      exact ⟨p, hp, Complex.measurableEquivRealProd.injective (by rw [hΨ_eq p, heq])⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hΨ_eq p).symm⟩
  have hpull : ∫ x in Φ '' S, h x = ∫ q in Ψ '' S, h (Complex.measurableEquivRealProd.symm q) := by
    have heq_f : h = fun x => h (Complex.measurableEquivRealProd.symm (Complex.measurableEquivRealProd x)) :=
      funext fun x => by simp
    conv_lhs => rw [heq_f, ← himg_eq]
    exact hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
      (fun q => h (Complex.measurableEquivRealProd.symm q)) (Ψ '' S)
  rw [hpull]
  haveI : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hS_open.measurableSet hΨ_fderiv hΨ_inj (fun q => h (Complex.measurableEquivRealProd.symm q))
  rw [hchg]
  have hcongr_S : ∫ p in S,
      |(ContinuousLinearMap.prod
        ((p.1 * (-Real.sin p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)
        ((p.1 * Real.cos p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ)).det| •
        h (Complex.measurableEquivRealProd.symm (Ψ p)) =
      ∫ p in S, ((p.1 : ℝ) : ℂ) * h (Φ p) := by
    refine MeasureTheory.setIntegral_congr_fun hS_open.measurableSet (fun p hp => ?_)
    rw [hdet_Ψ p, abs_of_nonneg (le_of_lt (lt_trans hr₁ hp.1.1)), ← hΨ_eq p,
      MeasurableEquiv.symm_apply_apply, Complex.real_smul]
  rw [hcongr_S]
  have hint_S : IntegrableOn (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) * h (Φ p)) S volume := by
    have hcont_cl : ContinuousOn (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) * h (Φ p))
        (Set.Icc r₁ r₂ ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      refine (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul ?_
      refine hcont.comp ((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
          continuous_const))).continuousOn ?_
      rintro ⟨ρ, θ⟩ ⟨⟨hρ1, hρ2⟩, _⟩
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₁ hρ1
      change r₁ ≤ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
        ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ r₂
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨hρ1, hρ2⟩
    exact (hcont_cl.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
  have hinner_eq : ∀ ρ : ℝ,
      ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi), ((ρ : ℝ) : ℂ) * h (Φ (ρ, θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ((ρ : ℝ) : ℂ) * h (Φ (ρ, θ)) := fun ρ => by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity)]
  simp_rw [hinner_eq]
  rw [← intervalIntegral.integral_of_le (le_of_lt hr₁₂)]

/-! ### Part 2: Smooth Quintic Cutoff and Two-Piece Green Area Identity -/

/-- Globally `C²` transition function on `ℝ`: equals `1` on `(-∞, a]`, `0` on `[b, ∞)`, and
    `1 - (10 u³ - 15 u⁴ + 6 u⁵)` on `[a, b]` with `u = (r - a) / (b - a)`. -/
private def quinticCutoff (a b r : ℝ) : ℝ :=
  if r ≤ a then 1
  else if b ≤ r then 0
  else
    let u := (r - a) / (b - a)
    1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)

private def quinticCutoffDeriv (a b r : ℝ) : ℝ :=
  if r ≤ a then 0
  else if b ≤ r then 0
  else
    let u := (r - a) / (b - a);
    -(30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4) / (b - a)

private lemma quinticCutoff_hasDerivAt {a b : ℝ} (hab : a < b) (r : ℝ) :
    HasDerivAt (quinticCutoff a b) (quinticCutoffDeriv a b r) r := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hba_ne : b - a ≠ 0 := ne_of_gt hba
  let p : ℝ → ℝ := fun x =>
    let u := (x - a) / (b - a)
    1 - (10 * u ^ 3 - 15 * u ^ 4 + 6 * u ^ 5)
  let p' : ℝ → ℝ := fun x =>
    let u := (x - a) / (b - a);
    -(30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4) / (b - a)
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (p' x) x := fun x => by
    have hu : HasDerivAt (fun y : ℝ => (y - a) / (b - a)) (1 / (b - a)) x :=
      ((hasDerivAt_id' x).sub_const a).div_const (b - a)
    have h1 := (((hu.fun_pow 3).const_mul 10).fun_sub ((hu.fun_pow 4).const_mul 15)).fun_add ((hu.fun_pow 5).const_mul 6)
    have h2 := h1.const_sub (1 : ℝ)
    convert h2 using 1
    dsimp [p']
    field_simp [hba_ne]
    ring
  have hpa : p a = 1 := by simp [p]
  have hpb : p b = 0 := by simp [p, div_self hba_ne]; norm_num
  have hp'a : p' a = 0 := by simp [p']
  have hp'b : p' b = 0 := by dsimp [p']; rw [div_self hba_ne]; ring
  have hasDeriv_of_Iic_Ici : ∀ (f : ℝ → ℝ) (d x : ℝ),
      HasDerivWithinAt f d (Set.Iic x) x → HasDerivWithinAt f d (Set.Ici x) x → HasDerivAt f d x := by
    intro f d x hL hR
    rw [hasDerivAt_iff_tendsto_slope]
    rw [hasDerivWithinAt_iff_tendsto_slope] at hL hR
    have hunion : (Set.Iic x \ {x}) ∪ (Set.Ici x \ {x}) = ({x} : Set ℝ)ᶜ := by
      ext y; simp only [Set.mem_union, Set.mem_diff, Set.mem_Iic, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_compl_iff]
      constructor
      · rintro (⟨_, hne⟩ | ⟨_, hne⟩) <;> exact hne
      · intro hne; rcases le_total y x with h | h <;> [exact Or.inl ⟨h, hne⟩; exact Or.inr ⟨h, hne⟩]
    have hsup := hL.sup hR
    rw [← nhdsWithin_union, hunion] at hsup
    exact hsup
  rcases lt_trichotomy r a with hra | hreq | hra
  · have hev : quinticCutoff a b =ᶠ[𝓝 r] fun _ => 1 :=
      Filter.eventually_of_mem (Iio_mem_nhds hra) (fun x hx => by simp [quinticCutoff, le_of_lt hx])
    have hd : quinticCutoffDeriv a b r = 0 := by simp [quinticCutoffDeriv, le_of_lt hra]
    rw [hd]
    exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq hev
  · subst r
    have hd : quinticCutoffDeriv a b a = 0 := by simp [quinticCutoffDeriv]
    rw [hd]
    refine hasDeriv_of_Iic_Ici (quinticCutoff a b) 0 a ?_ ?_
    · have hev : quinticCutoff a b =ᶠ[𝓝[≤] a] fun _ => 1 :=
        Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => by simp [quinticCutoff, Set.mem_Iic.mp hx])
      exact (hasDerivAt_const a (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [quinticCutoff])
    · have hev : quinticCutoff a b =ᶠ[𝓝[≥] a] p := by
        filter_upwards [Ico_mem_nhdsGE hab] with x hx
        by_cases hxa : x = a
        · subst hxa; simp [quinticCutoff, hpa]
        · simp [quinticCutoff, not_le.mpr (lt_of_le_of_ne hx.1 (Ne.symm hxa)), not_le.mpr hx.2, p]
      have h1 : HasDerivWithinAt p 0 (Set.Ici a) a := by
        simpa [hp'a] using (hp_deriv a).hasDerivWithinAt
      exact h1.congr_of_eventuallyEq hev (by simp [quinticCutoff, hpa])
  · rcases lt_trichotomy r b with hrb | hreq | hrb
    · have hev : quinticCutoff a b =ᶠ[𝓝 r] p :=
        Filter.eventually_of_mem (Ioo_mem_nhds hra hrb) (fun x hx => by
          simp [quinticCutoff, not_le.mpr hx.1, not_le.mpr hx.2, p])
      have hd : quinticCutoffDeriv a b r = p' r := by
        simp [quinticCutoffDeriv, not_le.mpr hra, not_le.mpr hrb, p']
      rw [hd]
      exact (hp_deriv r).congr_of_eventuallyEq hev
    · subst r
      have hd : quinticCutoffDeriv a b b = 0 := by simp [quinticCutoffDeriv, not_le.mpr hab]
      rw [hd]
      refine hasDeriv_of_Iic_Ici (quinticCutoff a b) 0 b ?_ ?_
      · have hev : quinticCutoff a b =ᶠ[𝓝[≤] b] p := by
          filter_upwards [Ioc_mem_nhdsLE hab] with x hx
          by_cases hxb : x = b
          · subst hxb; simp [quinticCutoff, not_le.mpr hab, hpb]
          · simp [quinticCutoff, not_le.mpr hx.1, not_le.mpr (lt_of_le_of_ne hx.2 hxb), p]
        have h1 : HasDerivWithinAt p 0 (Set.Iic b) b := by
          simpa [hp'b] using (hp_deriv b).hasDerivWithinAt
        exact h1.congr_of_eventuallyEq hev (by simp [quinticCutoff, not_le.mpr hab, hpb])
      · have hev : quinticCutoff a b =ᶠ[𝓝[≥] b] fun _ => 0 :=
          Filter.eventually_of_mem self_mem_nhdsWithin (fun x hx => by
            simp [quinticCutoff, not_le.mpr (lt_of_lt_of_le hab (Set.mem_Ici.mp hx)), Set.mem_Ici.mp hx])
        exact (hasDerivAt_const b (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
          (by simp [quinticCutoff, not_le.mpr hab])
    · have hev : quinticCutoff a b =ᶠ[𝓝 r] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hrb) (fun x hx => by
          simp [quinticCutoff, not_le.mpr (lt_trans hab hx), le_of_lt hx])
      have hd : quinticCutoffDeriv a b r = 0 := by
        simp [quinticCutoffDeriv, not_le.mpr hra, le_of_lt hrb]
      rw [hd]
      exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev

private lemma quinticCutoffDeriv_continuous {a b : ℝ} (hab : a < b) :
    Continuous (quinticCutoffDeriv a b) := by
  have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
  let p' : ℝ → ℝ := fun x =>
    let u := (x - a) / (b - a);
    -(30 * u ^ 2 - 60 * u ^ 3 + 30 * u ^ 4) / (b - a)
  have hp'_cont : Continuous p' := by fun_prop
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r a with hra | hreq | hra
  · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Iio_mem_nhds hra) (fun x hx => by
      simp [quinticCutoffDeriv, le_of_lt hx]))
  · subst r
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hp'a : p' a = 0 := by simp [p']
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hp'_cont.continuousAt ε hε
    refine ⟨min δ (b - a), lt_min hδ (sub_pos.mpr hab), fun x hx => ?_⟩
    have hxa_δ : dist x a < δ := lt_of_lt_of_le hx (min_le_left _ _)
    have hxa_b : dist x a < b - a := lt_of_lt_of_le hx (min_le_right _ _)
    simp only [quinticCutoffDeriv, le_refl, ↓reduceIte]
    split_ifs with h1 h2
    · simpa using hε
    · simpa using hε
    · have := hball hxa_δ
      simpa [hp'a, p'] using this
  · rcases lt_trichotomy r b with hrb | hreq | hrb
    · exact hp'_cont.continuousAt.congr (Filter.eventually_of_mem (Ioo_mem_nhds hra hrb) (fun x hx => by
        simp [quinticCutoffDeriv, not_le.mpr hx.1, not_le.mpr hx.2, p']))
    · subst r
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hp'b : p' b = 0 := by dsimp [p']; rw [div_self hba]; ring
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hp'_cont.continuousAt ε hε
      refine ⟨min δ (b - a), lt_min hδ (sub_pos.mpr hab), fun x hx => ?_⟩
      have hxb_δ : dist x b < δ := lt_of_lt_of_le hx (min_le_left _ _)
      simp only [quinticCutoffDeriv, not_le.mpr hab, le_refl, ↓reduceIte]
      split_ifs with h1 h2
      · simpa using hε
      · simpa using hε
      · have hball' := hball hxb_δ
        rw [Real.dist_eq, hp'b, sub_zero] at hball'
        simpa [p', Real.dist_eq, abs_div] using hball'
    · exact (continuousAt_const (y := (0 : ℝ))).congr (Filter.eventually_of_mem (Ioi_mem_nhds hrb) (fun x hx => by
        simp [quinticCutoffDeriv, not_le.mpr (lt_trans hab hx), le_of_lt hx]))

/-- Rectangular Green-Cauchy identity on `[-R, R] × [-R, R]` for any `C¹` function `G : ℂ → ℂ`
    with continuous partial derivatives `G_x` and `G_y`:
    `∬_{[-R, R]²} (G_x + I * G_y) = ∫_{-R}^R (G(R + i y) - G(-R + i y)) dy + I * ∫_{-R}^R (G(x + i R) - G(x - i R)) dx`. -/
private lemma green_rectangle_div {R : ℝ} (hR : 0 < R) {G Gx Gy : ℂ → ℂ}
    (hGx : ∀ z ∈ Set.Icc (-R) R ×ℂ Set.Icc (-R) R,
      HasDerivAt (fun x : ℝ => G ((x : ℂ) + (z.im : ℂ) * Complex.I)) (Gx z) z.re)
    (hGy : ∀ z ∈ Set.Icc (-R) R ×ℂ Set.Icc (-R) R,
      HasDerivAt (fun y : ℝ => G ((z.re : ℂ) + (y : ℂ) * Complex.I)) (Gy z) z.im)
    (hGx_cont : ContinuousOn Gx (Set.Icc (-R) R ×ℂ Set.Icc (-R) R))
    (hGy_cont : ContinuousOn Gy (Set.Icc (-R) R ×ℂ Set.Icc (-R) R)) :
    ∫ z in Set.Icc (-R) R ×ℂ Set.Icc (-R) R, (Gx z + Complex.I * Gy z) =
      (∫ y in (-R)..R, (G ((R : ℂ) + (y : ℂ) * Complex.I) - G ((-R : ℂ) + (y : ℂ) * Complex.I))) +
      Complex.I * (∫ x in (-R)..R, (G ((x : ℂ) + (R : ℂ) * Complex.I) - G ((x : ℂ) + (-R : ℂ) * Complex.I))) := by
  have hcomp : IsCompact (Set.Icc (-R) R ×ℂ Set.Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hint_Gx : IntegrableOn Gx (Set.Icc (-R) R ×ℂ Set.Icc (-R) R) volume :=
    hGx_cont.integrableOn_compact hcomp
  have hint_Gy : IntegrableOn Gy (Set.Icc (-R) R ×ℂ Set.Icc (-R) R) volume :=
    hGy_cont.integrableOn_compact hcomp
  rw [MeasureTheory.integral_add hint_Gx (hint_Gy.const_mul Complex.I),
    MeasureTheory.integral_const_mul]
  have hle : -R ≤ R := by linarith
  -- Term 2: `∫_x ∫_y Gy(x + i y) dy dx`
  have hterm2 : ∫ z in Set.Icc (-R) R ×ℂ Set.Icc (-R) R, Gy z =
      ∫ x in (-R)..R, (G ((x : ℂ) + (R : ℂ) * Complex.I) - G ((x : ℂ) + (-R : ℂ) * Complex.I)) := by
    rw [integral_square_eq_iterated (-R) R (-R) R hle hle Gy hint_Gy]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le hle] at hx
    rw [← Complex.ofReal_neg]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) (fun y hy => ?_) ?_
    · rw [Set.uIcc_of_le hle] at hy
      have hz := hGy ((x : ℂ) + (y : ℂ) * Complex.I) ⟨by simpa using hx, by simpa using hy⟩
      simpa using hz
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact hGy_cont.comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        (fun y hy => ⟨by simpa using hx, by simpa using hy⟩)
  -- Term 1: `∫_y ∫_x Gx(x + i y) dx dy` (swap Fubini order!)
  have hterm1 : ∫ z in Set.Icc (-R) R ×ℂ Set.Icc (-R) R, Gx z =
      ∫ y in (-R)..R, (G ((R : ℂ) + (y : ℂ) * Complex.I) - G ((-R : ℂ) + (y : ℂ) * Complex.I)) := by
    rw [integral_square_eq_iterated (-R) R (-R) R hle hle Gx hint_Gx]
    have hswap :
        ∫ x in (-R)..R, ∫ y in (-R)..R, Gx ((x : ℂ) + (y : ℂ) * Complex.I) =
        ∫ y in (-R)..R, ∫ x in (-R)..R, Gx ((x : ℂ) + (y : ℂ) * Complex.I) := by
      have hint_prod : IntegrableOn (fun p : ℝ × ℝ => Gx ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
          (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) volume := by
        refine (hGx_cont.comp ((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
          (fun p hp => ⟨by simpa using hp.1, by simpa using hp.2⟩)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hint_swap : Integrable (Function.uncurry (fun x y : ℝ => Gx ((x : ℂ) + (y : ℂ) * Complex.I)))
          ((volume.restrict (Set.Icc (-R) R)).prod (volume.restrict (Set.Icc (-R) R))) := by
        rw [Measure.prod_restrict]
        rw [IntegrableOn, Measure.volume_eq_prod] at hint_prod
        exact hint_prod
      have h1 := MeasureTheory.integral_integral_swap hint_swap
      simp only [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hle] at h1
      exact h1
    rw [hswap]
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le hle] at hy
    rw [← Complex.ofReal_neg]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => G ((x : ℂ) + (y : ℂ) * Complex.I)) (fun x hx => ?_) ?_
    · rw [Set.uIcc_of_le hle] at hx
      have hz := hGx ((x : ℂ) + (y : ℂ) * Complex.I) ⟨by simpa using hx, by simpa using hy⟩
      simpa using hz
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle]
      exact hGx_cont.comp ((Complex.continuous_ofReal.continuousOn).add continuousOn_const)
        (fun x hx => ⟨by simpa using hx, by simpa using hy⟩)
  rw [hterm1, hterm2]

/-- Polar Green-Cauchy identity on a round annulus `{t < ‖ζ‖ < s}` for a `C¹` function `B : ℂ → ℂ`
    vanishing on `‖ζ‖ = s`:
    `∫_{t < ‖ζ‖ < s} (B_x + I * B_y) = - ∫_0^{2π} t e^{i θ} B(t e^{i θ}) dθ`. -/
private lemma green_annulus_polar {t s : ℝ} (ht : 0 < t) (hts : t < s) {B Bx By : ℂ → ℂ}
    (hBx : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasDerivAt (fun x : ℝ => B ((x : ℂ) + (ζ.im : ℂ) * Complex.I)) (Bx ζ) ζ.re)
    (hBy : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasDerivAt (fun y : ℝ => B ((ζ.re : ℂ) + (y : ℂ) * Complex.I)) (By ζ) ζ.im)
    (hB_fderiv : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasFDerivAt B (Complex.reCLM.smulRight (Bx ζ) + Complex.imCLM.smulRight (By ζ)) ζ)
    (hBx_cont : ContinuousOn Bx {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s})
    (hBy_cont : ContinuousOn By {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s})
    (hB_cont : ContinuousOn B {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s})
    (hBs : ∀ ζ : ℂ, ‖ζ‖ = s → B ζ = 0) :
    ∫ ζ in {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < s}, (Bx ζ + Complex.I * By ζ) =
      -∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * B ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have _ := hBx
  have _ := hBy
  rw [integral_annulus_polar ht hts _ (hBx_cont.fun_add (continuousOn_const.fun_mul hBy_cont))]
  let P : ℝ → ℝ → ℂ := fun ρ θ =>
    let e := Complex.exp ((θ : ℂ) * Complex.I)
    let ζ := (ρ : ℂ) * e
    e * B ζ + (ρ : ℂ) * e * ((Real.cos θ : ℂ) * Bx ζ + (Real.sin θ : ℂ) * By ζ)
  let Q : ℝ → ℝ → ℂ := fun ρ θ =>
    let e := Complex.exp ((θ : ℂ) * Complex.I);
    let ζ := (ρ : ℂ) * e;
    -e * B ζ + (ρ : ℂ) * e * ((-Complex.I * (Real.sin θ : ℂ)) * Bx ζ +
      (Complex.I * (Real.cos θ : ℂ)) * By ζ)
  have hsum_PQ : ∀ ρ θ : ℝ,
      P ρ θ + Q ρ θ =
        ((ρ : ℝ) : ℂ) * (Bx ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          Complex.I * By ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
    intro ρ θ
    dsimp [P, Q]
    have hexp_inv : Complex.exp ((θ : ℂ) * Complex.I) *
        ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) = 1 := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) *
        ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ)) = Complex.I := by
      calc
        Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sin θ : ℂ) + Complex.I * (Real.cos θ : ℂ))
            = Complex.I * (Complex.exp ((θ : ℂ) * Complex.I) *
                ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ))) := by ring_nf; simp [Complex.I_sq]
        _ = Complex.I * 1 := by rw [hexp_inv]
        _ = Complex.I := mul_one _
    linear_combination ((ρ : ℂ) * Bx ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * hexp_inv +
      ((ρ : ℂ) * By ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) * h1
  have hP_deriv : ∀ ρ ∈ Set.Icc t s, ∀ θ : ℝ,
      HasDerivAt (fun r : ℝ => ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        B ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) (P ρ θ) ρ := by
    intro ρ hρ θ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le ht hρ.1
    set e := Complex.exp ((θ : ℂ) * Complex.I)
    have hnorm : ‖(ρ : ℂ) * e‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) * e) e ρ := by
      simpa [one_mul] using (hasDerivAt_id ρ).ofReal_comp.mul_const e
    have hB_comp : HasDerivAt (fun r : ℝ => B ((r : ℂ) * e))
        ((Real.cos θ : ℂ) * Bx ((ρ : ℂ) * e) + (Real.sin θ : ℂ) * By ((ρ : ℂ) * e)) ρ := by
      have hfd := (hB_fderiv ((ρ : ℂ) * e) (by rw [hnorm]; exact hρ.1) (by rw [hnorm]; exact hρ.2)).comp_hasDerivAt ρ hlin
      refine hfd.congr_deriv ?_
      simp [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.real_smul]
    have hmul := hlin.fun_mul hB_comp
    exact hmul.congr_deriv (by dsimp [P, e]; try ring)
  have hQ_deriv : ∀ ρ ∈ Set.Icc t s, ∀ θ : ℝ,
      HasDerivAt (fun φ : ℝ => Complex.I * (Complex.exp ((φ : ℂ) * Complex.I) *
        B ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) (Q ρ θ) θ := by
    intro ρ hρ θ
    have hρ_pos : 0 < ρ := lt_of_lt_of_le ht hρ.1
    set e := Complex.exp ((θ : ℂ) * Complex.I)
    have hnorm : ‖(ρ : ℂ) * e‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hexp_d : HasDerivAt (fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I)) (Complex.I * e) θ := by
      have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ) * Complex.I) Complex.I θ := by
        simpa [one_mul] using (hasDerivAt_id' θ).ofReal_comp.mul_const Complex.I
      exact (h1.cexp).congr_deriv (by dsimp [e]; ring)
    have hζ_d : HasDerivAt (fun φ : ℝ => (ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
        ((ρ : ℂ) * (Complex.I * e)) θ := hexp_d.const_mul (ρ : ℂ)
    have hB_comp : HasDerivAt (fun φ : ℝ => B ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
        ((-(ρ * Real.sin θ) : ℂ) * Bx ((ρ : ℂ) * e) + ((ρ * Real.cos θ) : ℂ) * By ((ρ : ℂ) * e)) θ := by
      have hfd := (hB_fderiv ((ρ : ℂ) * e) (by rw [hnorm]; exact hρ.1) (by rw [hnorm]; exact hρ.2)).comp_hasDerivAt θ hζ_d
      refine hfd.congr_deriv ?_
      simp [e, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.real_smul, Complex.mul_re, Complex.mul_im]
    have hmul := (hexp_d.fun_mul hB_comp).const_mul Complex.I
    convert hmul using 1
    dsimp [Q, e]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hcont_P : ContinuousOn (fun p : ℝ × ℝ => P p.1 p.2)
      (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hζ_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      have hρ_pos : 0 < ρ := lt_of_lt_of_le ht h1
      change t ≤ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
        ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ s
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨h1, h2⟩
    have he_cont : Continuous (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (he_cont.continuousOn.mul (hB_cont.comp hζ_cont.continuousOn hmaps)).add
      (((Complex.continuous_ofReal.comp continuous_fst).mul he_cont).continuousOn.mul
        (((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).continuousOn.mul
          (hBx_cont.comp hζ_cont.continuousOn hmaps)).add
          ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).continuousOn.mul
            (hBy_cont.comp hζ_cont.continuousOn hmaps))))
  have hcont_Q : ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2)
      (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hζ_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} := by
      rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
      have hρ_pos : 0 < ρ := lt_of_lt_of_le ht h1
      change t ≤ ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ∧
        ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ s
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hρ_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨h1, h2⟩
    have he_cont : Continuous (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact ((he_cont.neg.continuousOn).mul (hB_cont.comp hζ_cont.continuousOn hmaps)).add
      (((Complex.continuous_ofReal.comp continuous_fst).mul he_cont).continuousOn.mul
        (((continuousOn_const.mul (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).continuousOn).mul
          (hBx_cont.comp hζ_cont.continuousOn hmaps)).add
          ((continuousOn_const.mul (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).continuousOn).mul
            (hBy_cont.comp hζ_cont.continuousOn hmaps))))
  have hQ_zero : ∀ ρ ∈ Set.Icc t s, (∫ θ in (0 : ℝ)..(2 * Real.pi), Q ρ θ) = 0 := by
    intro ρ hρ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun φ : ℝ => Complex.I * (Complex.exp ((φ : ℂ) * Complex.I) *
        B ((ρ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))))
      (f' := fun φ => Q ρ φ)
      (fun θ _ => hQ_deriv ρ hρ θ)
      (ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        exact hcont_Q.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hρ, hθ⟩)))
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
    rw [hftc, h2pi, Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_self]
  have hinner_eq : ∀ ρ ∈ Set.Icc t s,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((ρ : ℝ) : ℂ) * (Bx ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          Complex.I * By ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), P ρ θ := by
    intro ρ hρ
    have hciP : IntervalIntegrable (fun θ => P ρ θ) volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        exact hcont_P.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hρ, hθ⟩))
    have hciQ : IntervalIntegrable (fun θ => Q ρ θ) volume 0 (2 * Real.pi) :=
      ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        exact hcont_Q.comp (continuousOn_const.prodMk continuousOn_id) (fun θ hθ => ⟨hρ, hθ⟩))
    have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((ρ : ℝ) : ℂ) * (Bx ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          Complex.I * By ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (P ρ θ + Q ρ θ) :=
      intervalIntegral.integral_congr (fun θ _ => (hsum_PQ ρ θ).symm)
    rw [hcongr, intervalIntegral.integral_add hciP hciQ, hQ_zero ρ hρ, add_zero]
  rw [intervalIntegral.integral_congr (fun ρ hρ => hinner_eq ρ (by rwa [Set.uIcc_of_le (le_of_lt hts)] at hρ))]
  -- Swap `∫ ρ ∫ θ P ρ θ` via Fubini and evaluate `∫_t^s P ρ θ dρ`
  have hint_P : IntegrableOn (fun p : ℝ × ℝ => P p.1 p.2)
      (Set.Icc t s ×ˢ Set.Icc 0 (2 * Real.pi)) volume :=
    hcont_P.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hswap : (∫ ρ in t..s, ∫ θ in (0 : ℝ)..(2 * Real.pi), P ρ θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ ρ in t..s, P ρ θ := by
    have hint_swap : Integrable (Function.uncurry P)
        ((volume.restrict (Set.Icc t s)).prod (volume.restrict (Set.Icc 0 (2 * Real.pi)))) := by
      rw [Measure.prod_restrict]
      rw [IntegrableOn, Measure.volume_eq_prod] at hint_P
      exact hint_P
    have h1 := MeasureTheory.integral_integral_swap hint_swap
    simp only [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (le_of_lt hts),
      ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at h1
    exact h1
  rw [hswap, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr (fun θ hθ => ?_)
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hθ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := t) (b := s)
    (f := fun r : ℝ => ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      B ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
    (f' := fun r => P r θ)
    (fun ρ hρ => hP_deriv ρ (by rwa [Set.uIcc_of_le (le_of_lt hts)] at hρ) θ)
    (ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (le_of_lt hts)]
      exact hcont_P.comp (continuousOn_id.prodMk continuousOn_const) (fun ρ hρ => ⟨hρ, hθ⟩)))
  have hs_zero : B ((s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := by
    apply hBs
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_trans ht hts)),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hftc, hs_zero, mul_zero, zero_sub]

private lemma hasFDerivAt_complex_norm (z : ℂ) (hz : z ≠ 0) :
    HasFDerivAt (fun w : ℂ => ‖w‖)
      ((z.re / ‖z‖) • Complex.reCLM + (z.im / ‖z‖) • Complex.imCLM) z := by
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hns_fd : HasFDerivAt (fun w : ℂ => w.re * w.re + w.im * w.im)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
    have h1 := (hre.fun_mul hre).fun_add (him.fun_mul him)
    refine h1.congr_fderiv ?_
    ext v
    simp [Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
    ring
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (z.re * z.re + z.im * z.im)))
      (z.re * z.re + z.im * z.im) :=
    Real.hasDerivAt_sqrt (ne_of_gt (show 0 < z.re * z.re + z.im * z.im by rwa [← Complex.normSq_apply]))
  have hcomp := hsqrt.comp_hasFDerivAt z hns_fd
  have hfn_eq : (fun w : ℂ => ‖w‖) = Real.sqrt ∘ (fun w : ℂ => w.re * w.re + w.im * w.im) := by
    ext w
    simp [Complex.norm_def, Complex.normSq_apply]
  rw [hfn_eq]
  refine hcomp.congr_fderiv ?_
  have hnorm_eq : Real.sqrt (z.re * z.re + z.im * z.im) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
  have hnorm_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  ext v
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul, hnorm_eq]
  field_simp [hnorm_ne]

private lemma exterior_dirichlet_annulus_green
    {φ : ℂ → ℂ} {ξ : ℂ} (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = ξ)
    {F : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F ({ξ}ᶜ))
    {t s t₁ t₂ : ℝ} (ht0 : 0 < t) (hts : t < s) (hs1 : s < 1)
    (ht_t₁ : t < t₁) (ht₁_t₂ : t₁ < t₂) (ht₂_s : t₂ < s) :
    ∫ ζ in {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < s},
      (((((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.re / ‖ζ‖) : ℝ)) : ℂ) *
          (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
        ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
          (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ +
            star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ)) +
      Complex.I * ((((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.im / ‖ζ‖) : ℝ)) : ℂ) *
          (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
        ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
          (-Complex.I * (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ) +
            Complex.I * (star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ)))) =
      -∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          deriv (fun u => F (φ u)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  let B : ℂ → ℂ := fun ζ => ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
    (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ)
  let Bx : ℂ → ℂ := fun ζ =>
    (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.re / ‖ζ‖) : ℝ)) : ℂ) *
      (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
    ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
      (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ +
        star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ)
  let By : ℂ → ℂ := fun ζ =>
    (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.im / ‖ζ‖) : ℝ)) : ℂ) *
      (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
    ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
      (-Complex.I * (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ) +
        Complex.I * (star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ))
  change ∫ ζ in {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < s}, (Bx ζ + Complex.I * By ζ) = _
  have hFφ_an : AnalyticOnNhd ℂ (fun ζ => F (φ ζ)) ({ζ : ℂ | 0 < ‖ζ‖ ∧ ‖ζ‖ < 1}) := by
    intro ζ hζ
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ.2
    have hφ_ne : φ ζ ≠ ξ := by
      intro h0
      have := hφ_inj hζ_ball (Metric.mem_ball_self zero_lt_one) (h0.trans hφ0.symm)
      have h1 : 0 < ‖ζ‖ := hζ.1
      rw [this, norm_zero] at h1
      exact lt_irrefl 0 h1
    exact (hF_an (φ ζ) hφ_ne).comp ((hφ_diff.analyticOnNhd Metric.isOpen_ball) ζ hζ_ball)
  have hB_fd : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasFDerivAt B (Complex.reCLM.smulRight (Bx ζ) + Complex.imCLM.smulRight (By ζ)) ζ := by
    intro ζ hζ1 hζ2
    have hζ_pos : 0 < ‖ζ‖ := lt_of_lt_of_le ht0 hζ1
    have hζ_lt1 : ‖ζ‖ < 1 := lt_of_le_of_lt hζ2 hs1
    have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp hζ_pos
    have hg_an : AnalyticAt ℂ (fun u => F (φ u)) ζ := hFφ_an ζ ⟨hζ_pos, hζ_lt1⟩
    have hnorm_at : HasFDerivAt (fun z : ℂ => ‖z‖)
        ((ζ.re / ‖ζ‖) • Complex.reCLM + (ζ.im / ‖ζ‖) • Complex.imCLM) ζ :=
      hasFDerivAt_complex_norm ζ hζ_ne
    have hχ_fd : HasFDerivAt (fun z : ℂ => ((quinticCutoff t₁ t₂ ‖z‖ : ℝ) : ℂ))
        (Complex.reCLM.smulRight (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.re / ‖ζ‖) : ℝ) : ℂ)) +
          Complex.imCLM.smulRight (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.im / ‖ζ‖) : ℝ) : ℂ))) ζ := by
      have h1 : HasFDerivAt (fun z : ℂ => ((quinticCutoff t₁ t₂ ‖z‖ : ℝ) : ℂ)) _ ζ :=
        Complex.ofRealCLM.hasFDerivAt.comp ζ
          ((quinticCutoff_hasDerivAt ht₁_t₂ ‖ζ‖).comp_hasFDerivAt ζ hnorm_at)
      refine h1.congr_fderiv ?_
      ext v; simp [Complex.real_smul]; ring
    have hg_star : HasFDerivAt (fun z => star (F (φ z)))
        (Complex.reCLM.smulRight (star (deriv (fun u => F (φ u)) ζ)) +
          Complex.imCLM.smulRight (-Complex.I * star (deriv (fun u => F (φ u)) ζ))) ζ := by
      have h1 : HasFDerivAt (fun z => star (F (φ z))) _ ζ :=
        Complex.conjCLE.hasFDerivAt.comp ζ hg_an.differentiableAt.hasDerivAt.complexToReal_fderiv
      refine h1.congr_fderiv ?_; ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, Complex.star_def, smul_eq_mul, Complex.real_smul]
      change (starRingEnd ℂ) (deriv (fun u => F (φ u)) ζ * v) =
        (v.re : ℂ) * (starRingEnd ℂ) (deriv (fun u => F (φ u)) ζ) +
          (v.im : ℂ) * (-Complex.I * (starRingEnd ℂ) (deriv (fun u => F (φ u)) ζ))
      have hv : v = (v.re : ℂ) + (v.im : ℂ) * Complex.I := (Complex.re_add_im v).symm
      conv_lhs => rw [hv]
      rw [map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hg'_fd : HasFDerivAt (deriv (fun u => F (φ u)))
        (Complex.reCLM.smulRight (deriv (deriv (fun u => F (φ u))) ζ) +
          Complex.imCLM.smulRight (Complex.I * deriv (deriv (fun u => F (φ u))) ζ)) ζ := by
      have h1 := hg_an.deriv.differentiableAt.hasDerivAt.complexToReal_fderiv
      refine h1.congr_fderiv ?_; ext v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.real_smul]
      have hv : v = (v.re : ℂ) + (v.im : ℂ) * Complex.I := (Complex.re_add_im v).symm
      conv_lhs => rw [hv]
      ring
    have hmul : HasFDerivAt B _ ζ := hχ_fd.mul (hg_star.mul hg'_fd)
    refine hmul.congr_fderiv ?_
    ext v
    simp [Bx, By, Complex.real_smul]
    ring
  have hBx_p : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasDerivAt (fun x : ℝ => B ((x : ℂ) + (ζ.im : ℂ) * Complex.I)) (Bx ζ) ζ.re := fun ζ h1 h2 => by
    have hline : HasDerivAt (fun x : ℝ => (x : ℂ) + (ζ.im : ℂ) * Complex.I) 1 ζ.re :=
      ((hasDerivAt_id ζ.re).ofReal_comp).add_const _
    have hfd : HasFDerivAt B (Complex.reCLM.smulRight (Bx ζ) + Complex.imCLM.smulRight (By ζ))
        ((ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I) := by
      rw [Complex.re_add_im]; exact hB_fd ζ h1 h2
    refine (hfd.comp_hasDerivAt ζ.re hline).congr_deriv ?_
    simp
  have hBy_p : ∀ ζ : ℂ, t ≤ ‖ζ‖ → ‖ζ‖ ≤ s →
      HasDerivAt (fun y : ℝ => B ((ζ.re : ℂ) + (y : ℂ) * Complex.I)) (By ζ) ζ.im := fun ζ h1 h2 => by
    have hline : HasDerivAt (fun y : ℝ => (ζ.re : ℂ) + (y : ℂ) * Complex.I) Complex.I ζ.im := by
      simpa [one_mul] using (((hasDerivAt_id ζ.im).ofReal_comp).mul_const Complex.I).const_add (ζ.re : ℂ)
    have hfd : HasFDerivAt B (Complex.reCLM.smulRight (Bx ζ) + Complex.imCLM.smulRight (By ζ))
        ((ζ.re : ℂ) + (ζ.im : ℂ) * Complex.I) := by
      rw [Complex.re_add_im]; exact hB_fd ζ h1 h2
    refine (hfd.comp_hasDerivAt ζ.im hline).congr_deriv ?_
    simp
  have hsub_ann : {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} ⊆ {ζ : ℂ | 0 < ‖ζ‖ ∧ ‖ζ‖ < 1} :=
    fun ζ hζ => ⟨lt_of_lt_of_le ht0 hζ.1, lt_of_le_of_lt hζ.2 hs1⟩
  have hc_g : ContinuousOn (fun u => F (φ u)) {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} :=
    hFφ_an.continuousOn.mono hsub_ann
  have hc_g' : ContinuousOn (deriv (fun u => F (φ u))) {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} :=
    hFφ_an.deriv.continuousOn.mono hsub_ann
  have hc_g'' : ContinuousOn (deriv (deriv (fun u => F (φ u)))) {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} :=
    hFφ_an.deriv.deriv.continuousOn.mono hsub_ann
  have hc_χ : Continuous (fun ζ : ℂ => quinticCutoff t₁ t₂ ‖ζ‖) :=
    (continuous_iff_continuousAt.mpr (fun r => (quinticCutoff_hasDerivAt ht₁_t₂ r).continuousAt)).comp continuous_norm
  have hc_χ' : Continuous (fun ζ : ℂ => quinticCutoffDeriv t₁ t₂ ‖ζ‖) :=
    (quinticCutoffDeriv_continuous ht₁_t₂).comp continuous_norm
  have hBx_cont : ContinuousOn Bx {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} := by
    refine ((Complex.continuous_ofReal.comp_continuousOn
      (hc_χ'.continuousOn.mul (Complex.continuous_re.continuousOn.div continuous_norm.continuousOn
        (fun ζ hζ => ne_of_gt (lt_of_lt_of_le ht0 hζ.1))))).mul
      ((Complex.continuous_conj.comp_continuousOn hc_g).mul hc_g')).add
      ((Complex.continuous_ofReal.comp hc_χ).continuousOn.mul
        (((Complex.continuous_conj.comp_continuousOn hc_g').mul hc_g').add
          ((Complex.continuous_conj.comp_continuousOn hc_g).mul hc_g'')))
  have hBy_cont : ContinuousOn By {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} := by
    refine ((Complex.continuous_ofReal.comp_continuousOn
      (hc_χ'.continuousOn.mul (Complex.continuous_im.continuousOn.div continuous_norm.continuousOn
        (fun ζ hζ => ne_of_gt (lt_of_lt_of_le ht0 hζ.1))))).mul
      ((Complex.continuous_conj.comp_continuousOn hc_g).mul hc_g')).add
      ((Complex.continuous_ofReal.comp hc_χ).continuousOn.mul
        ((continuousOn_const.mul ((Complex.continuous_conj.comp_continuousOn hc_g').mul hc_g')).add
          (continuousOn_const.mul ((Complex.continuous_conj.comp_continuousOn hc_g).mul hc_g''))))
  have hB_cont : ContinuousOn B {ζ : ℂ | t ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ s} :=
    (Complex.continuous_ofReal.comp hc_χ).continuousOn.mul
      ((Complex.continuous_conj.comp_continuousOn hc_g).mul hc_g')
  have hBs : ∀ ζ : ℂ, ‖ζ‖ = s → B ζ = 0 := fun ζ hζ => by
    dsimp [B]; rw [hζ]
    simp [quinticCutoff, not_le.mpr (lt_trans ht₁_t₂ ht₂_s), le_of_lt ht₂_s]
  have hgr := green_annulus_polar ht0 hts hBx_p hBy_p hB_fd hBx_cont hBy_cont hB_cont hBs
  rw [hgr]
  congr 1
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  have hnorm : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  dsimp [B]
  rw [hnorm]
  simp [quinticCutoff, le_of_lt ht_t₁, mul_assoc]

private lemma exterior_dirichlet_outer_bdry_bound
    {F : ℂ → ℂ} {ξ : ℂ} {CF R : ℝ}
    (hCF_nn : 0 ≤ CF)
    (hCF : ∀ W : ℂ, 1 ≤ ‖W - ξ‖ → ‖F W‖ ≤ CF / ‖W - ξ‖ ∧ ‖deriv F W‖ ≤ CF / ‖W - ξ‖ ^ 2)
    (hR_pos : 0 < R) (hR_ξ : ‖ξ‖ + 2 < R) :
    ‖(∫ y in (-R)..R, (star (F ((R : ℂ) + (y : ℂ) * Complex.I)) * deriv F ((R : ℂ) + (y : ℂ) * Complex.I) -
        star (F ((-R : ℂ) + (y : ℂ) * Complex.I)) * deriv F ((-R : ℂ) + (y : ℂ) * Complex.I))) +
      Complex.I * (∫ x in (-R)..R,
        (star (F ((x : ℂ) + (R : ℂ) * Complex.I)) * deriv F ((x : ℂ) + (R : ℂ) * Complex.I) -
          star (F ((x : ℂ) + (-R : ℂ) * Complex.I)) * deriv F ((x : ℂ) + (-R : ℂ) * Complex.I)))‖ ≤
      16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 := by
  let A : ℂ → ℂ := fun W => star (F W) * deriv F W
  change ‖(∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))) +
    Complex.I * (∫ x in (-R)..R,
      (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I)))‖ ≤ _
  have hA_le : ∀ W : ℂ, R ≤ ‖W‖ → ‖A W‖ ≤ CF ^ 2 / (R - ‖ξ‖) ^ 3 := by
    intro W hW
    have hdist : R - ‖ξ‖ ≤ ‖W - ξ‖ := by
      have := norm_sub_norm_le W ξ; linarith
    have h1le : 1 ≤ ‖W - ξ‖ := by linarith
    have hdec := hCF W h1le
    have hsub_pos : 0 < R - ‖ξ‖ := by linarith
    dsimp [A]
    rw [norm_mul, RCLike.norm_conj]
    calc
      ‖F W‖ * ‖deriv F W‖ ≤ (CF / ‖W - ξ‖) * (CF / ‖W - ξ‖ ^ 2) :=
        mul_le_mul hdec.1 hdec.2 (norm_nonneg _) (div_nonneg hCF_nn (norm_nonneg _))
      _ = CF ^ 2 / ‖W - ξ‖ ^ 3 := by ring
      _ ≤ CF ^ 2 / (R - ‖ξ‖) ^ 3 :=
        div_le_div_of_nonneg_left (sq_nonneg CF) (pow_pos hsub_pos 3)
          (pow_le_pow_left₀ (le_of_lt hsub_pos) hdist 3)
  have hnorm1 : ‖∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      (2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) * (2 * R) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
      (C := 2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) (fun y _ => by
        have h1a : R ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((R : ℂ) + (y : ℂ) * Complex.I)
          simp [abs_of_pos hR_pos] at this; exact this
        have h1b : R ≤ ‖(-R : ℂ) + (y : ℂ) * Complex.I‖ := by
          have := Complex.abs_re_le_norm ((-R : ℂ) + (y : ℂ) * Complex.I)
          simp [abs_of_pos hR_pos] at this; exact this
        calc
          ‖A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I)‖
              ≤ ‖A ((R : ℂ) + (y : ℂ) * Complex.I)‖ + ‖A ((-R : ℂ) + (y : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ ≤ CF ^ 2 / (R - ‖ξ‖) ^ 3 + CF ^ 2 / (R - ‖ξ‖) ^ 3 := add_le_add (hA_le _ h1a) (hA_le _ h1b)
          _ = 2 * CF ^ 2 / (R - ‖ξ‖) ^ 3 := by ring)
    simpa [sub_neg_eq_add, two_mul, abs_of_pos (by linarith : 0 < R + R)] using h1
  have hnorm2 : ‖∫ x in (-R)..R, (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I))‖ ≤
      (2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) * (2 * R) := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
      (C := 2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) (fun x _ => by
        have h1a : R ≤ ‖(x : ℂ) + (R : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + (R : ℂ) * Complex.I)
          simp [abs_of_pos hR_pos] at this; exact this
        have h1b : R ≤ ‖(x : ℂ) + (-R : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((x : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
          simp [abs_of_pos hR_pos] at this
          simpa using this
        calc
          ‖A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I)‖
              ≤ ‖A ((x : ℂ) + (R : ℂ) * Complex.I)‖ + ‖A ((x : ℂ) + (-R : ℂ) * Complex.I)‖ := norm_sub_le _ _
          _ ≤ CF ^ 2 / (R - ‖ξ‖) ^ 3 + CF ^ 2 / (R - ‖ξ‖) ^ 3 := add_le_add (hA_le _ h1a) (hA_le _ h1b)
          _ = 2 * CF ^ 2 / (R - ‖ξ‖) ^ 3 := by ring)
    simpa [sub_neg_eq_add, two_mul, abs_of_pos (by linarith : 0 < R + R)] using h1
  calc
    ‖(∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ x in (-R)..R,
          (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I)))‖
        ≤ ‖∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))‖ +
          ‖Complex.I * ∫ x in (-R)..R,
            (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I))‖ := norm_add_le _ _
    _ = ‖∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))‖ +
          ‖∫ x in (-R)..R, (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I))‖ := by
            rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) * (2 * R) + (2 * CF ^ 2 / (R - ‖ξ‖) ^ 3) * (2 * R) :=
          add_le_add hnorm1 hnorm2
    _ = 8 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 := by ring
    _ ≤ 16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 := by
          have hnn : 0 ≤ CF ^ 2 * R / (R - ‖ξ‖) ^ 3 :=
            div_nonneg (mul_nonneg (sq_nonneg CF) (le_of_lt hR_pos)) (pow_nonneg (by linarith) 3)
          have h8 : 8 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 = 8 * (CF ^ 2 * R / (R - ‖ξ‖) ^ 3) := by ring
          have h16 : 16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 = 16 * (CF ^ 2 * R / (R - ‖ξ‖) ^ 3) := by ring
          linarith

/-- **Exterior Dirichlet-area Green formula** for any holomorphic function `F` on `ℂ \ {ξ}` decaying
    like `O(1/|W|)` at `∞` (with `F'(W) = O(1/|W|²)`), and any conformal map `φ : 𝔻 → Ω` (`φ 0 = ξ`):
    for every `t ∈ (0, 1)` and every open set `V ⊆ ℂ \ φ(closedBall 0 t)`,
    `∫_{W ∈ V} ‖deriv F W‖² dA(W) ≤ Re(- (1/2) * ∫_0^{2π} t e^{iθ} star(F(φ(t e^{iθ}))) * deriv (F ∘ φ) (t e^{iθ}) dθ)`. -/
private lemma exterior_dirichlet_le_boundary_integral
    {φ : ℂ → ℂ} {ξ : ℂ} (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = ξ)
    {F : ℂ → ℂ} (hF_diff : DifferentiableOn ℂ F ({ξ}ᶜ))
    (hF_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ W : ℂ, 1 ≤ ‖W - ξ‖ →
      ‖F W‖ ≤ C / ‖W - ξ‖ ∧ ‖deriv F W‖ ≤ C / ‖W - ξ‖ ^ 2)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {V : Set ℂ} (hV_open : IsOpen V) (hV_bdd : Bornology.IsBounded V)
    (hV_disj : Disjoint V (φ '' Metric.closedBall 0 t)) :
    ∫ W in V, ‖deriv F W‖ ^ 2 ≤
      (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          deriv (fun ζ => F (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re := by
  set s : ℝ := (t + 1) / 2
  have hts : t < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  set t₁ : ℝ := t + (s - t) / 3
  set t₂ : ℝ := t + 2 * (s - t) / 3
  have ht_t₁ : t < t₁ := by dsimp [t₁]; linarith
  have ht₁_t₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
  have ht₂_s : t₂ < s := by dsimp [t₂]; linarith
  -- Open collar `Collar := φ '' {t/2 < ‖ζ‖ < s}` and holomorphic inverse `φinv` on `φ '' ball 0 1`
  have hφ_open : IsOpen (φ '' Metric.ball 0 1) := by
    have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
      rintro ⟨c, hc⟩
      have h1 : φ 0 = φ (1 / 2) := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
        (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
      have := hφ_inj (Metric.mem_ball_self zero_lt_one)
        (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
      norm_num at this
    exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
      (Metric.ball 0 1) subset_rfl Metric.isOpen_ball
  have hbij : BijOn φ (Metric.ball 0 1) (φ '' Metric.ball 0 1) :=
    ⟨mapsTo_image φ _, hφ_inj, subset_rfl⟩
  have hinv_props := differentiableOn_invFunOn_of_bijOn Metric.isOpen_ball hφ_open hφ_diff hbij
  set φinv : ℂ → ℂ := Function.invFunOn φ (Metric.ball 0 1)
  have hφinv_diff : DifferentiableOn ℂ φinv (φ '' Metric.ball 0 1) := hinv_props.1
  have hφinv_left : ∀ z ∈ Metric.ball (0 : ℂ) 1, φinv (φ z) = z := hinv_props.2.1
  have hφinv_right : ∀ w ∈ φ '' Metric.ball (0 : ℂ) 1, φ (φinv w) = w := hinv_props.2.2.1
  have hφinv_mem : ∀ w ∈ φ '' Metric.ball (0 : ℂ) 1, φinv w ∈ Metric.ball (0 : ℂ) 1 := hinv_props.2.2.2
  -- Cutoff `η(W) = quinticCutoff t₁ t₂ ‖φinv W‖` on `φ '' ball 0 s`, `0` outside
  let η : ℂ → ℝ := fun W =>
    if W ∈ φ '' Metric.ball (0 : ℂ) s then quinticCutoff t₁ t₂ ‖φinv W‖ else 0
  -- Choose `R` large enough so `V` and `φ '' closedBall 0 s` lie inside `(-R, R) × (-R, R)`
  obtain ⟨MV, hMV⟩ := hV_bdd.subset_closedBall (0 : ℂ)
  have hK_comp : IsCompact (φ '' Metric.closedBall 0 s) :=
    (isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
      (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball hs1))
  obtain ⟨MK, hMK⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨CF, hCF_nn, hCF⟩ := hF_decay
  -- It suffices to prove the bound up to `O(1/R)` for every sufficiently large `R`
  suffices hR_lim : ∀ R : ℝ, max (max (max MV MK) (‖ξ‖ + 2)) 2 < R →
      ∫ W in V, ‖deriv F W‖ ^ 2 ≤
        (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
            deriv (fun ζ => F (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re +
        8 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 by
    by_contra hlt
    push Not at hlt
    set δ : ℝ := (∫ W in V, ‖deriv F W‖ ^ 2) -
      (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          deriv (fun ζ => F (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re
    have hδ : 0 < δ := sub_pos.mpr hlt
    set R₀ : ℝ := max (max (max (max MV MK) (‖ξ‖ + 2)) 2)
      (max (2 * ‖ξ‖ + 1) (64 * (CF ^ 2 + 1) / δ + 1))
    have hR0_gt : max (max (max MV MK) (‖ξ‖ + 2)) 2 < R₀ + 1 := by
      linarith [le_max_left (max (max (max MV MK) (‖ξ‖ + 2)) 2)
        (max (2 * ‖ξ‖ + 1) (64 * (CF ^ 2 + 1) / δ + 1))]
    have h1 := hR_lim (R₀ + 1) hR0_gt
    have hR0_2 : (2 : ℝ) ≤ R₀ := le_trans (le_max_right _ _) (le_max_left _ _)
    have hR_ge : 2 * ‖ξ‖ ≤ R₀ + 1 := by
      have h2ξ : 2 * ‖ξ‖ + 1 ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have hR_pos : 0 < R₀ + 1 := by linarith
    have hR_sub : (R₀ + 1) / 2 ≤ (R₀ + 1) - ‖ξ‖ := by linarith
    have hR_big : 64 * (CF ^ 2 + 1) / δ < R₀ + 1 := by
      have h64 : 64 * (CF ^ 2 + 1) / δ + 1 ≤ R₀ := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hsmall : 8 * CF ^ 2 * (R₀ + 1) / ((R₀ + 1) - ‖ξ‖) ^ 3 < δ := by
      have hden_ge : ((R₀ + 1) / 2) ^ 3 ≤ ((R₀ + 1) - ‖ξ‖) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hR_sub 3
      have hstep1 : 8 * CF ^ 2 * (R₀ + 1) / ((R₀ + 1) - ‖ξ‖) ^ 3 ≤
          8 * CF ^ 2 * (R₀ + 1) / ((R₀ + 1) / 2) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      have hstep2 : 8 * CF ^ 2 * (R₀ + 1) / ((R₀ + 1) / 2) ^ 3 =
          64 * CF ^ 2 / (R₀ + 1) ^ 2 := by
        field_simp [ne_of_gt hR_pos]
        ring
      have hstep3 : 64 * CF ^ 2 / (R₀ + 1) ^ 2 ≤ 64 * (CF ^ 2 + 1) / (R₀ + 1) := by
        have hR1 : 1 ≤ R₀ + 1 := by linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) hR_pos]
        nlinarith [sq_nonneg CF, hR_pos, mul_le_mul_of_nonneg_left hR1 (by positivity : 0 ≤ 64 * CF ^ 2)]
      have hstep4 : 64 * (CF ^ 2 + 1) / (R₀ + 1) < δ := by
        rw [div_lt_iff₀ hR_pos]
        have := (div_lt_iff₀ hδ).mp hR_big
        linarith
      linarith
    dsimp [δ] at hsmall
    simp only [Complex.star_def] at h1 hsmall
    linarith
  -- Prove the bound for fixed large `R`
  intro R hR_big
  have hR_pos : 0 < R := by
    have := le_max_right (max (max MV MK) (‖ξ‖ + 2)) 2
    linarith
  have hR_ξ : ‖ξ‖ + 2 < R :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hR_big
  have hR_MV : MV < R :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hR_big
  have hR_MK : MK < R :=
    lt_of_le_of_lt (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hR_big
  set Q : Set ℂ := Set.Icc (-R) R ×ℂ Set.Icc (-R) R
  set K_t : Set ℂ := φ '' Metric.closedBall 0 t
  set D : Set ℂ := Q \ K_t
  have hV_sub_D : V ⊆ D := by
    intro W hW
    refine ⟨?_, Set.disjoint_left.mp hV_disj hW⟩
    have hnorm : ‖W‖ ≤ MV := by simpa [Metric.mem_closedBall, dist_zero_right] using hMV hW
    have hre : |W.re| ≤ R := le_trans (Complex.abs_re_le_norm W) (le_trans hnorm (le_of_lt hR_MV))
    have him : |W.im| ≤ R := le_trans (Complex.abs_im_le_norm W) (le_trans hnorm (le_of_lt hR_MV))
    exact ⟨abs_le.mp hre, abs_le.mp him⟩
  have hK_t_sub_intQ : K_t ⊆ Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hnorm : ‖φ ζ‖ ≤ MK := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hMK ⟨ζ, Metric.closedBall_subset_closedBall (le_of_lt hts) hζ, rfl⟩
    have hre : |(φ ζ).re| < R := lt_of_le_of_lt (le_trans (Complex.abs_re_le_norm _) hnorm) hR_MK
    have him : |(φ ζ).im| < R := lt_of_le_of_lt (le_trans (Complex.abs_im_le_norm _) hnorm) hR_MK
    exact ⟨abs_lt.mp hre, abs_lt.mp him⟩
  have hφs_sub_intQ : φ '' Metric.closedBall 0 s ⊆ Set.Ioo (-R) R ×ℂ Set.Ioo (-R) R := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hnorm : ‖φ ζ‖ ≤ MK := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hMK ⟨ζ, hζ, rfl⟩
    have hre : |(φ ζ).re| < R := lt_of_le_of_lt (le_trans (Complex.abs_re_le_norm _) hnorm) hR_MK
    have him : |(φ ζ).im| < R := lt_of_le_of_lt (le_trans (Complex.abs_im_le_norm _) hnorm) hR_MK
    exact ⟨abs_lt.mp hre, abs_lt.mp him⟩
  -- `A(W) = star(F W) * deriv F W` on `ℂ \ {ξ}`, decomposed as `A₁ = η * A` and `A₂ = (1 - η) * A`
  let A : ℂ → ℂ := fun W => star (F W) * deriv F W
  let A₁ : ℂ → ℂ := fun W => (η W : ℂ) * A W
  let A₂ : ℂ → ℂ := fun W => if W ∈ φ '' Metric.ball (0 : ℂ) t₁ then 0 else ((1 - η W : ℝ) : ℂ) * A W
  -- Step A: `∫_V ‖F'‖² ≤ ∫_D ‖F'‖²`
  have hD_meas : MeasurableSet D :=
    (isClosed_Icc.reProdIm isClosed_Icc).measurableSet.diff
      ((isCompact_closedBall (0 : ℂ) t).image_of_continuousOn
        (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball ht1))).isClosed.measurableSet
  have hF_an : AnalyticOnNhd ℂ F ({ξ}ᶜ) := hF_diff.analyticOnNhd isClosed_singleton.isOpen_compl
  have hF'_cont_D : ContinuousOn (fun W => ‖deriv F W‖ ^ 2) (closure D) := by
    have hξ_notin : ξ ∉ closure D := by
      have hopen_t : IsOpen (φ '' Metric.ball 0 t) := by
        have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hφ_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
          (Metric.ball 0 t) (Metric.ball_subset_ball (le_of_lt ht1)) Metric.isOpen_ball
      have hξ_in : ξ ∈ φ '' Metric.ball 0 t := ⟨0, Metric.mem_ball_self ht0, hφ0⟩
      intro hcl
      rcases mem_closure_iff_nhds.mp hcl (φ '' Metric.ball 0 t) (hopen_t.mem_nhds hξ_in) with ⟨w, hw1, hw2⟩
      exact hw2.2 (Set.image_mono Metric.ball_subset_closedBall hw1)
    have hsub_compl : closure D ⊆ {ξ}ᶜ := fun w hw h0 => hξ_notin (by rwa [← h0])
    exact ((hF_an.deriv.continuousOn.mono hsub_compl).norm.pow 2)
  have hint_D : IntegrableOn (fun W => ‖deriv F W‖ ^ 2) D volume :=
    (hF'_cont_D.integrableOn_compact
      ((isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset
        isClosed_closure (closure_minimal Set.diff_subset (isClosed_Icc.reProdIm isClosed_Icc)))).mono_set
      subset_closure
  have hV_le_D : ∫ W in V, ‖deriv F W‖ ^ 2 ≤ ∫ W in D, ‖deriv F W‖ ^ 2 :=
    MeasureTheory.setIntegral_mono_set hint_D
      (Filter.Eventually.of_forall (fun W => sq_nonneg _))
      (Filter.Eventually.of_forall hV_sub_D)
  -- Step B: Compute `2 * ∫_D ‖F'‖²` by splitting `D(A) = D(A₁) + D(A₂)`!
  -- Define partial derivatives of `η` on `ℂ \ K_t`
  have hη_fderiv : ∀ W ∈ ({ξ}ᶜ : Set ℂ), W ∉ φ '' Metric.closedBall 0 (t / 2) →
      ∃ (ηx ηy : ℝ),
        HasFDerivAt η (ηx • Complex.reCLM + ηy • Complex.imCLM) W ∧
        (W ∈ φ '' Metric.ball 0 t₁ → ηx = 0 ∧ ηy = 0) ∧
        (W ∉ φ '' Metric.closedBall 0 t₂ → ηx = 0 ∧ ηy = 0) := by
    intro W hWξ hW_out
    by_cases hW_in : W ∈ φ '' Metric.ball 0 s
    · have hφinv_ne : φinv W ≠ 0 := by
        intro h0
        have hWξ' : W = ξ := by rw [← hφinv_right W (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hW_in), h0, hφ0]
        exact hWξ hWξ'
      have hopen_s : IsOpen (φ '' Metric.ball 0 s) := by
        have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hφ_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
          (Metric.ball 0 s) (Metric.ball_subset_ball (le_of_lt hs1)) Metric.isOpen_ball
      have hφinv_at : HasFDerivAt φinv ((deriv φinv W) • (1 : ℂ →L[ℝ] ℂ)) W :=
        (hφinv_diff.differentiableAt (hφ_open.mem_nhds
          (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hW_in))).hasDerivAt.complexToReal_fderiv
      have hnorm_at : HasFDerivAt (fun z : ℂ => ‖z‖)
          (((φinv W).re / ‖φinv W‖) • Complex.reCLM + ((φinv W).im / ‖φinv W‖) • Complex.imCLM) (φinv W) :=
        hasFDerivAt_complex_norm (φinv W) hφinv_ne
      have hcomp := ((quinticCutoff_hasDerivAt ht₁_t₂ ‖φinv W‖).comp_hasFDerivAt W
        (hnorm_at.comp W hφinv_at))
      have hev : η =ᶠ[𝓝 W] fun w => quinticCutoff t₁ t₂ ‖φinv w‖ :=
        Filter.eventually_of_mem (hopen_s.mem_nhds hW_in) (fun w hw => by dsimp [η]; rw [if_pos hw])
      have hη_at := hcomp.congr_of_eventuallyEq hev
      set L := (quinticCutoffDeriv t₁ t₂ ‖φinv W‖) •
        ((((φinv W).re / ‖φinv W‖) • Complex.reCLM + ((φinv W).im / ‖φinv W‖) • Complex.imCLM).comp
          ((deriv φinv W) • (1 : ℂ →L[ℝ] ℂ)))
      refine ⟨L 1, L Complex.I, ?_, ?_, ?_⟩
      · refine hη_at.congr_fderiv ?_
        ext v
        have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
          apply Complex.ext <;> simp
        have hLv : L v = L (v.re • (1 : ℂ) + v.im • Complex.I) := congr_arg L hv
        rw [hLv, map_add, map_smul, map_smul]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
        ring
      · intro hWt₁
        rcases hWt₁ with ⟨ζ, hζ, rfl⟩
        have hζ1 : ζ ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))) hζ
        have hle : ‖φinv (φ ζ)‖ ≤ t₁ := by
          rw [hφinv_left ζ hζ1]; exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hζ)
        have h0 : quinticCutoffDeriv t₁ t₂ ‖φinv (φ ζ)‖ = 0 := by simp [quinticCutoffDeriv, hle]
        simp [L, h0]
      · intro hWnot
        have hgt : t₂ < ‖φinv W‖ := by
          by_contra hle
          push Not at hle
          exact hWnot ⟨φinv W, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
            hφinv_right W (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hW_in)⟩
        have h0 : quinticCutoffDeriv t₁ t₂ ‖φinv W‖ = 0 := by
          simp [quinticCutoffDeriv, not_le.mpr (lt_trans ht₁_t₂ hgt), le_of_lt hgt]
        simp [L, h0]
    · have hclosed_t₂ : IsClosed (φ '' Metric.closedBall 0 t₂) :=
        ((isCompact_closedBall (0 : ℂ) t₂).image_of_continuousOn
          (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball (lt_trans ht₂_s hs1)))).isClosed
      have hW_notin_t₂ : W ∉ φ '' Metric.closedBall 0 t₂ := fun hmem =>
        hW_in (Set.image_mono (Metric.closedBall_subset_ball ht₂_s) hmem)
      have hev : η =ᶠ[𝓝 W] fun _ => 0 := by
        refine Filter.eventually_of_mem (hclosed_t₂.isOpen_compl.mem_nhds hW_notin_t₂) (fun w hw => ?_)
        dsimp [η]
        split_ifs with hws
        · have hgt : t₂ < ‖φinv w‖ := by
            by_contra hle
            push Not at hle
            exact hw ⟨φinv w, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
              hφinv_right w (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hws)⟩
          simp [quinticCutoff, not_le.mpr (lt_trans ht₁_t₂ hgt), le_of_lt hgt]
        · rfl
      refine ⟨0, 0, ?_, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
      simpa using (hasFDerivAt_const (0 : ℝ) W).congr_of_eventuallyEq hev
  -- Exact partial derivatives of `A`, `A₁`, `A₂`
  let ηx : ℂ → ℝ := fun W => (fderiv ℝ η W) 1
  let ηy : ℂ → ℝ := fun W => (fderiv ℝ η W) Complex.I
  let Ax : ℂ → ℂ := fun W => star (deriv F W) * deriv F W + star (F W) * deriv (deriv F) W
  let Ay : ℂ → ℂ := fun W => -Complex.I * (star (deriv F W) * deriv F W) +
    Complex.I * (star (F W) * deriv (deriv F) W)
  have hA_div : ∀ W : ℂ, Ax W + Complex.I * Ay W = (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) := fun W => by
    have hnorm : star (deriv F W) * deriv F W = ((‖deriv F W‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]
      have h1 := Complex.mul_conj (deriv F W)
      rw [Complex.normSq_eq_norm_sq] at h1
      exact h1
    have h1 : Ax W + Complex.I * Ay W = 2 * (star (deriv F W) * deriv F W) := by
      dsimp [Ax, Ay]; ring_nf; simp [Complex.I_sq]; ring
    rw [h1, hnorm, Complex.ofReal_mul, Complex.ofReal_ofNat]
  let A₂x : ℂ → ℂ := fun W => if W ∈ φ '' Metric.ball (0 : ℂ) t₁ then 0 else
    ((-(ηx W) : ℝ) : ℂ) * A W + ((1 - η W : ℝ) : ℂ) * Ax W
  let A₂y : ℂ → ℂ := fun W => if W ∈ φ '' Metric.ball (0 : ℂ) t₁ then 0 else
    ((-(ηy W) : ℝ) : ℂ) * A W + ((1 - η W : ℝ) : ℂ) * Ay W
  let B : ℂ → ℂ := fun ζ => ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
    (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ)
  -- Check `A₁` divergence pulled back to `ζ`-annulus `{t < ‖ζ‖ < s}` equals `B_x + I * B_y`!
  let Bx : ℂ → ℂ := fun ζ =>
    (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.re / ‖ζ‖) : ℝ)) : ℂ) *
      (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
    ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
      (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ +
        star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ)
  let By : ℂ → ℂ := fun ζ =>
    (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ * (ζ.im / ‖ζ‖) : ℝ)) : ℂ) *
      (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
    ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
      (-Complex.I * (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ) +
        Complex.I * (star (F (φ ζ)) * deriv (deriv (fun u => F (φ u))) ζ))
  -- Apply `green_rectangle_div` to `A₂` on `Q`
  have hA₂_green :
      (ContinuousOn A₂x Q ∧ ContinuousOn A₂y Q) ∧
      ∫ W in Q, (A₂x W + Complex.I * A₂y W) =
        (∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ x in (-R)..R,
          (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I))) := by
    have hA₂_bdry : ∀ W : ℂ, (W.re = R ∨ W.re = -R ∨ W.im = R ∨ W.im = -R) → A₂ W = A W := by
      intro W hbd
      have hW_notin_s : W ∉ φ '' Metric.ball (0 : ℂ) s := by
        intro hmem
        have hintQ := hφs_sub_intQ (Set.image_mono Metric.ball_subset_closedBall hmem)
        rcases hbd with h | h | h | h <;> linarith [hintQ.1.1, hintQ.1.2, hintQ.2.1, hintQ.2.2]
      have hW_notin_t₁ : W ∉ φ '' Metric.ball (0 : ℂ) t₁ := fun hmem =>
        hW_notin_s (Set.image_mono (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ ht₂_s))) hmem)
      have hη0 : η W = 0 := by dsimp [η]; rw [if_neg hW_notin_s]
      dsimp [A₂]
      rw [if_neg hW_notin_t₁, hη0, sub_zero, Complex.ofReal_one, one_mul]
    have hA₂_fderiv : ∀ W ∈ Q,
        HasFDerivAt A₂ (Complex.reCLM.smulRight (A₂x W) + Complex.imCLM.smulRight (A₂y W)) W := by
      intro W _
      by_cases hWt₁ : W ∈ φ '' Metric.ball (0 : ℂ) t₁
      · have hopen_t₁ : IsOpen (φ '' Metric.ball 0 t₁) := by
          have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
            rintro ⟨c, hc⟩
            have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
              (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
            have := hφ_inj (Metric.mem_ball_self zero_lt_one)
              (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
            norm_num at this
          exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
            (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
            (Metric.ball 0 t₁) (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))))
            Metric.isOpen_ball
        have hev : A₂ =ᶠ[𝓝 W] fun _ => 0 :=
          Filter.eventually_of_mem (hopen_t₁.mem_nhds hWt₁) (fun w hw => by dsimp [A₂]; rw [if_pos hw])
        have hx0 : A₂x W = 0 := by dsimp [A₂x]; rw [if_pos hWt₁]
        have hy0 : A₂y W = 0 := by dsimp [A₂y]; rw [if_pos hWt₁]
        rw [hx0, hy0]
        simpa using (hasFDerivAt_const (0 : ℂ) W).congr_of_eventuallyEq hev
      · have hW_out_half : W ∉ φ '' Metric.closedBall 0 (t / 2) := fun hmem =>
          hWt₁ (Set.image_mono (Metric.closedBall_subset_ball (by linarith)) hmem)
        have hWξ : W ∈ ({ξ}ᶜ : Set ℂ) := fun h0 =>
          hW_out_half ⟨0, Metric.mem_closedBall_self (by linarith), by rw [hφ0, h0]⟩
        obtain ⟨ex, ey, hη_fd, _, _⟩ := hη_fderiv W hWξ hW_out_half
        have hηx_eq : ηx W = ex := by simp [ηx, hη_fd.fderiv]
        have hηy_eq : ηy W = ey := by simp [ηy, hη_fd.fderiv]
        have h1m_fd : HasFDerivAt (fun w => ((1 - η w : ℝ) : ℂ))
            (Complex.reCLM.smulRight (((-(ηx W) : ℝ) : ℂ)) +
              Complex.imCLM.smulRight (((-(ηy W) : ℝ) : ℂ))) W := by
          have h1 : HasFDerivAt (fun w => ((1 - η w : ℝ) : ℂ)) _ W :=
            Complex.ofRealCLM.hasFDerivAt.comp W (hη_fd.const_sub 1)
          refine h1.congr_fderiv ?_
          ext v
          simp [hηx_eq, hηy_eq, Complex.real_smul]
          ring
        have hF_at : AnalyticAt ℂ F W := hF_an W hWξ
        have hF_fd : HasFDerivAt (fun w => star (F w))
            (Complex.reCLM.smulRight (star (deriv F W)) +
              Complex.imCLM.smulRight (-Complex.I * star (deriv F W))) W := by
          have h1 : HasFDerivAt (fun w => star (F w)) _ W :=
            Complex.conjCLE.hasFDerivAt.comp W hF_at.differentiableAt.hasDerivAt.complexToReal_fderiv
          refine h1.congr_fderiv ?_
          ext v
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.one_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
            Complex.imCLM_apply, Complex.star_def, smul_eq_mul, Complex.real_smul]
          change (starRingEnd ℂ) (deriv F W * v) =
            (v.re : ℂ) * (starRingEnd ℂ) (deriv F W) + (v.im : ℂ) * (-Complex.I * (starRingEnd ℂ) (deriv F W))
          have hv : v = (v.re : ℂ) + (v.im : ℂ) * Complex.I := (Complex.re_add_im v).symm
          conv_lhs => rw [hv]
          rw [map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
          ring
        have hF'_fd : HasFDerivAt (deriv F)
            (Complex.reCLM.smulRight (deriv (deriv F) W) +
              Complex.imCLM.smulRight (Complex.I * deriv (deriv F) W)) W := by
          have h1 := hF_at.deriv.differentiableAt.hasDerivAt.complexToReal_fderiv
          refine h1.congr_fderiv ?_
          ext v
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
            ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
            Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.real_smul]
          have hv : v = (v.re : ℂ) + (v.im : ℂ) * Complex.I := (Complex.re_add_im v).symm
          conv_lhs => rw [hv]
          ring
        have hA_fd : HasFDerivAt A
            (Complex.reCLM.smulRight (Ax W) + Complex.imCLM.smulRight (Ay W)) W := by
          have hmul : HasFDerivAt A _ W := hF_fd.mul hF'_fd
          refine hmul.congr_fderiv ?_
          ext v
          simp [Ax, Ay, Complex.real_smul]
          ring
        have hprod := h1m_fd.mul hA_fd
        have hclosed_t : IsClosed (φ '' Metric.closedBall 0 t) :=
          ((isCompact_closedBall (0 : ℂ) t).image_of_continuousOn
            (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball ht1))).isClosed
        have hW_notin_t : W ∉ φ '' Metric.closedBall 0 t := fun hmem =>
          hWt₁ (Set.image_mono (Metric.closedBall_subset_ball ht_t₁) hmem)
        have hev : A₂ =ᶠ[𝓝 W] fun w => ((1 - η w : ℝ) : ℂ) * A w := by
          refine Filter.eventually_of_mem (hclosed_t.isOpen_compl.mem_nhds hW_notin_t) (fun w hw => ?_)
          dsimp [A₂]
          split_ifs with hwt₁
          · have hη1 : η w = 1 := by
              have hws : w ∈ φ '' Metric.ball (0 : ℂ) s :=
                Set.image_mono (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ ht₂_s))) hwt₁
              rcases hwt₁ with ⟨ζ, hζ, rfl⟩
              dsimp [η]
              rw [if_pos hws, hφinv_left ζ (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))) hζ)]
              simp [quinticCutoff, le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hζ)]
            rw [hη1, sub_self, Complex.ofReal_zero, zero_mul]
          · rfl
        have hfd' := hprod.congr_of_eventuallyEq hev
        convert hfd' using 1
        ext v
        dsimp only [A₂x, A₂y]
        rw [if_neg hWt₁, if_neg hWt₁]
        simp [Complex.real_smul]
        ring
    have hGx_Q : ∀ z ∈ Q, HasDerivAt (fun x : ℝ => A₂ ((x : ℂ) + (z.im : ℂ) * Complex.I)) (A₂x z) z.re := by
      intro z hz
      have hline : HasDerivAt (fun x : ℝ => (x : ℂ) + (z.im : ℂ) * Complex.I) 1 z.re :=
        ((hasDerivAt_id z.re).ofReal_comp).add_const _
      have hfd : HasFDerivAt A₂ (Complex.reCLM.smulRight (A₂x z) + Complex.imCLM.smulRight (A₂y z))
          ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im]; exact hA₂_fderiv z hz
      refine (hfd.comp_hasDerivAt z.re hline).congr_deriv ?_
      simp
    have hGy_Q : ∀ z ∈ Q, HasDerivAt (fun y : ℝ => A₂ ((z.re : ℂ) + (y : ℂ) * Complex.I)) (A₂y z) z.im := by
      intro z hz
      have hline : HasDerivAt (fun y : ℝ => (z.re : ℂ) + (y : ℂ) * Complex.I) Complex.I z.im := by
        simpa [one_mul] using (((hasDerivAt_id z.im).ofReal_comp).mul_const Complex.I).const_add (z.re : ℂ)
      have hfd : HasFDerivAt A₂ (Complex.reCLM.smulRight (A₂x z) + Complex.imCLM.smulRight (A₂y z))
          ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
        rw [Complex.re_add_im]; exact hA₂_fderiv z hz
      refine (hfd.comp_hasDerivAt z.im hline).congr_deriv ?_
      simp
    -- Continuity of `A₂x, A₂y` on `Q`
    have hη_grad_cont : ContinuousOn ηx (Q \ φ '' Metric.ball 0 t) ∧
        ContinuousOn ηy (Q \ φ '' Metric.ball 0 t) ∧
        ContinuousOn η (Q \ φ '' Metric.ball 0 t) := by
      have hopen_s : IsOpen (φ '' Metric.ball 0 s) := by
        have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hφ_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
          (Metric.ball 0 s) (Metric.ball_subset_ball (le_of_lt hs1)) Metric.isOpen_ball
      have hclosed_t₂ : IsClosed (φ '' Metric.closedBall 0 t₂) :=
        ((isCompact_closedBall (0 : ℂ) t₂).image_of_continuousOn
          (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball (lt_trans ht₂_s hs1)))).isClosed
      have hcont_at : ∀ W ∈ Q \ φ '' Metric.ball 0 t,
          ContinuousAt ηx W ∧ ContinuousAt ηy W ∧ ContinuousAt η W := by
        intro W hW
        by_cases hWs : W ∈ φ '' Metric.ball 0 s
        · have hW_out : W ∉ φ '' Metric.closedBall 0 (t / 2) := fun hmem =>
            hW.2 (Set.image_mono (Metric.closedBall_subset_ball (by linarith)) hmem)
          have hopen_ann : IsOpen ((φ '' Metric.ball 0 s) \ (φ '' Metric.closedBall 0 (t / 2))) :=
            hopen_s.sdiff ((isCompact_closedBall (0 : ℂ) (t / 2)).image_of_continuousOn
              (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball (by linarith)))).isClosed
          have hW_ann : W ∈ (φ '' Metric.ball 0 s) \ (φ '' Metric.closedBall 0 (t / 2)) := ⟨hWs, hW_out⟩
          have hφinv_cont_nhds : ContinuousAt (fun w => quinticCutoff t₁ t₂ ‖φinv w‖) W := by
            have h1 := (quinticCutoff_hasDerivAt ht₁_t₂ ‖φinv W‖).continuousAt
            have h2 : ContinuousAt (fun w => ‖φinv w‖) W := (hφinv_diff.differentiableAt (hφ_open.mem_nhds
              (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hWs))).continuousAt.norm
            exact ContinuousAt.comp (g := quinticCutoff t₁ t₂) (f := fun w => ‖φinv w‖) h1 h2
          have hev_η : η =ᶠ[𝓝 W] fun w => quinticCutoff t₁ t₂ ‖φinv w‖ :=
            Filter.eventually_of_mem (hopen_s.mem_nhds hWs) (fun w hw => by dsimp [η]; rw [if_pos hw])
          have hcont_η : ContinuousAt η W := hφinv_cont_nhds.congr hev_η.symm
          -- Explicit continuous formula for `ηx, ηy` on the open annulus
          have hev_xy : ∀ᶠ w in 𝓝 W,
              ηx w = quinticCutoffDeriv t₁ t₂ ‖φinv w‖ *
                ((φinv w).re * (deriv φinv w).re + (φinv w).im * (deriv φinv w).im) / ‖φinv w‖ ∧
              ηy w = quinticCutoffDeriv t₁ t₂ ‖φinv w‖ *
                ((φinv w).im * (deriv φinv w).re - (φinv w).re * (deriv φinv w).im) / ‖φinv w‖ := by
            refine Filter.eventually_of_mem (hopen_ann.mem_nhds hW_ann) (fun w hw => ?_)
            have hw_ne0 : φinv w ≠ 0 := by
              intro h0
              exact hw.2 ⟨0, Metric.mem_closedBall_self (by linarith), by
                rw [← hφinv_right w (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hw.1), h0]⟩
            have hφinv_at := (hφinv_diff.differentiableAt (hφ_open.mem_nhds
              (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hw.1))).hasDerivAt.complexToReal_fderiv
            have hnorm_at : HasFDerivAt (fun z : ℂ => ‖z‖)
                (((φinv w).re / ‖φinv w‖) • Complex.reCLM + ((φinv w).im / ‖φinv w‖) • Complex.imCLM) (φinv w) :=
              hasFDerivAt_complex_norm (φinv w) hw_ne0
            have hev_w : η =ᶠ[𝓝 w] fun u => quinticCutoff t₁ t₂ ‖φinv u‖ :=
              Filter.eventually_of_mem (hopen_s.mem_nhds hw.1) (fun u hu => by dsimp [η]; rw [if_pos hu])
            have hfd := ((quinticCutoff_hasDerivAt ht₁_t₂ ‖φinv w‖).comp_hasFDerivAt w
              (hnorm_at.comp w hφinv_at)).congr_of_eventuallyEq hev_w
            constructor
            · dsimp [ηx]; rw [hfd.fderiv]; simp [smul_eq_mul]; ring
            · dsimp [ηy]; rw [hfd.fderiv]; simp [smul_eq_mul, Complex.mul_re, Complex.mul_im]; ring
          have hφinv_ne : φinv W ≠ 0 := by
            intro h0
            exact hW_out ⟨0, Metric.mem_closedBall_self (by linarith), by
              rw [← hφinv_right W (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hWs), h0]⟩
          have hφinv_an := (hφinv_diff.analyticOnNhd hφ_open) W
            (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hWs)
          have hcx : ContinuousAt (fun w => quinticCutoffDeriv t₁ t₂ ‖φinv w‖ *
              ((φinv w).re * (deriv φinv w).re + (φinv w).im * (deriv φinv w).im) / ‖φinv w‖) W := by
            have h1 := (quinticCutoffDeriv_continuous ht₁_t₂).continuousAt.comp hφinv_an.continuousAt.norm
            have h2 := ((Complex.continuous_re.continuousAt.comp hφinv_an.continuousAt).mul
              (Complex.continuous_re.continuousAt.comp hφinv_an.deriv.continuousAt)).add
              ((Complex.continuous_im.continuousAt.comp hφinv_an.continuousAt).mul
                (Complex.continuous_im.continuousAt.comp hφinv_an.deriv.continuousAt))
            exact (h1.mul h2).div hφinv_an.continuousAt.norm (norm_ne_zero_iff.mpr hφinv_ne)
          have hcy : ContinuousAt (fun w => quinticCutoffDeriv t₁ t₂ ‖φinv w‖ *
              ((φinv w).im * (deriv φinv w).re - (φinv w).re * (deriv φinv w).im) / ‖φinv w‖) W := by
            have h1 := (quinticCutoffDeriv_continuous ht₁_t₂).continuousAt.comp hφinv_an.continuousAt.norm
            have h2 := ((Complex.continuous_im.continuousAt.comp hφinv_an.continuousAt).mul
              (Complex.continuous_re.continuousAt.comp hφinv_an.deriv.continuousAt)).sub
              ((Complex.continuous_re.continuousAt.comp hφinv_an.continuousAt).mul
                (Complex.continuous_im.continuousAt.comp hφinv_an.deriv.continuousAt))
            exact (h1.mul h2).div hφinv_an.continuousAt.norm (norm_ne_zero_iff.mpr hφinv_ne)
          exact ⟨hcx.congr (hev_xy.mono (fun _ h => h.1.symm)),
            hcy.congr (hev_xy.mono (fun _ h => h.2.symm)), hcont_η⟩
        · have hW_notin_t₂ : W ∉ φ '' Metric.closedBall 0 t₂ := fun hmem =>
            hWs (Set.image_mono (Metric.closedBall_subset_ball ht₂_s) hmem)
          have hev0 : ∀ᶠ w in 𝓝 W, η w = 0 := by
            refine Filter.eventually_of_mem (hclosed_t₂.isOpen_compl.mem_nhds hW_notin_t₂) (fun w hw => ?_)
            dsimp [η]; split_ifs with hws
            · have hgt : t₂ < ‖φinv w‖ := by
                by_contra hle; push Not at hle
                exact hw ⟨φinv w, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
                  hφinv_right w (Set.image_mono (Metric.ball_subset_ball (le_of_lt hs1)) hws)⟩
              simp [quinticCutoff, not_le.mpr (lt_trans ht₁_t₂ hgt), le_of_lt hgt]
            · rfl
          have hev_fd : ∀ᶠ w in 𝓝 W, fderiv ℝ η w = 0 := by
            filter_upwards [hev0.eventually_nhds] with w hw
            exact ((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq hw).fderiv
          exact ⟨(continuousAt_const (y := (0 : ℝ))).congr (hev_fd.mono (fun w hw => by simp [ηx, hw])),
            (continuousAt_const (y := (0 : ℝ))).congr (hev_fd.mono (fun w hw => by simp [ηy, hw])),
            (continuousAt_const (y := (0 : ℝ))).congr (hev0.mono (fun _ h => h.symm))⟩
      exact ⟨fun W hW => (hcont_at W hW).1.continuousWithinAt,
        fun W hW => (hcont_at W hW).2.1.continuousWithinAt,
        fun W hW => (hcont_at W hW).2.2.continuousWithinAt⟩
    have hA₂_cont : ContinuousOn A₂x Q ∧ ContinuousOn A₂y Q := by
      have hopen_t₁ : IsOpen (φ '' Metric.ball 0 t₁) := by
        have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hφ_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
          (Metric.ball 0 t₁) (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))))
          Metric.isOpen_ball
      have hopen_out : IsOpen (φ '' Metric.closedBall 0 t)ᶜ :=
        ((isCompact_closedBall (0 : ℂ) t).image_of_continuousOn
          (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball ht1))).isClosed.isOpen_compl
      have hA₂_eq_out : ∀ W ∈ (φ '' Metric.closedBall 0 t)ᶜ,
          A₂x W = ((-(ηx W) : ℝ) : ℂ) * A W + ((1 - η W : ℝ) : ℂ) * Ax W ∧
          A₂y W = ((-(ηy W) : ℝ) : ℂ) * A W + ((1 - η W : ℝ) : ℂ) * Ay W := by
        intro W hW
        by_cases hWt₁ : W ∈ φ '' Metric.ball (0 : ℂ) t₁
        · have hW_out : W ∉ φ '' Metric.closedBall 0 (t / 2) := fun hmem =>
            hW (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hmem)
          have hWξ : W ∈ ({ξ}ᶜ : Set ℂ) := fun h0 =>
            hW ⟨0, Metric.mem_closedBall_self (le_of_lt ht0), by rw [hφ0, h0]⟩
          obtain ⟨ex, ey, hfd, ht₁0, _⟩ := hη_fderiv W hWξ hW_out
          have hηx0 : ηx W = 0 := by simp [ηx, hfd.fderiv, (ht₁0 hWt₁).1]
          have hηy0 : ηy W = 0 := by simp [ηy, hfd.fderiv, (ht₁0 hWt₁).2]
          have hη1 : η W = 1 := by
            rcases hWt₁ with ⟨ζ, hζ, rfl⟩
            have hWs : φ ζ ∈ φ '' Metric.ball (0 : ℂ) s :=
              ⟨ζ, Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ ht₂_s)) hζ, rfl⟩
            dsimp [η]; rw [if_pos hWs, hφinv_left ζ (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))) hζ)]
            simp [quinticCutoff, le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hζ)]
          dsimp only [A₂x, A₂y]
          rw [if_pos hWt₁, if_pos hWt₁]
          simp [hηx0, hηy0, hη1]
        · dsimp only [A₂x, A₂y]
          rw [if_neg hWt₁, if_neg hWt₁]
          exact ⟨rfl, rfl⟩
      constructor <;> intro W hW
      · by_cases hWt₁ : W ∈ φ '' Metric.ball (0 : ℂ) t₁
        · have hev : A₂x =ᶠ[𝓝 W] fun _ => 0 :=
            Filter.eventually_of_mem (hopen_t₁.mem_nhds hWt₁) (fun w hw => by dsimp [A₂x]; rw [if_pos hw])
          exact (continuousAt_const.congr hev.symm).continuousWithinAt
        · have hW_notin_t : W ∈ (φ '' Metric.closedBall 0 t)ᶜ := fun hmem =>
            hWt₁ (Set.image_mono (Metric.closedBall_subset_ball ht_t₁) hmem)
          have hW_mem : W ∈ Q \ φ '' Metric.ball 0 t :=
            ⟨hW, fun hmem => hW_notin_t (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
          have hWξ : W ∈ ({ξ}ᶜ : Set ℂ) := fun h0 =>
            hW_notin_t ⟨0, Metric.mem_closedBall_self (le_of_lt ht0), by rw [hφ0, h0]⟩
          have hcA : ContinuousWithinAt A (Q \ φ '' Metric.ball 0 t) W :=
            ((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).continuousAt).mul
              (hF_an W hWξ).deriv.continuousAt).continuousWithinAt
          have hcAx : ContinuousWithinAt Ax (Q \ φ '' Metric.ball 0 t) W :=
            (((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).deriv.continuousAt).mul
              (hF_an W hWξ).deriv.continuousAt).add
              ((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).continuousAt).mul
                (hF_an W hWξ).deriv.deriv.continuousAt)).continuousWithinAt
          have hc_rhs : ContinuousWithinAt
              (fun w => ((-(ηx w) : ℝ) : ℂ) * A w + ((1 - η w : ℝ) : ℂ) * Ax w)
              (Q \ φ '' Metric.ball 0 t) W :=
            ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
              (hη_grad_cont.1 W hW_mem).neg).mul hcA).add
              ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
                (continuousWithinAt_const.sub (hη_grad_cont.2.2 W hW_mem))).mul hcAx)
          have hc_Q : ContinuousWithinAt
              (fun w => ((-(ηx w) : ℝ) : ℂ) * A w + ((1 - η w : ℝ) : ℂ) * Ax w) Q W := by
            refine hc_rhs.mono_of_mem_nhdsWithin ?_
            have : Q ∩ (φ '' Metric.closedBall 0 t)ᶜ ⊆ Q \ φ '' Metric.ball 0 t := fun w hw =>
              ⟨hw.1, fun hmem => hw.2 (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
            exact Filter.mem_of_superset (inter_mem_nhdsWithin Q (hopen_out.mem_nhds hW_notin_t)) this
          refine hc_Q.congr_of_eventuallyEq ?_ (hA₂_eq_out W hW_notin_t).1
          exact Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen_out.mem_nhds hW_notin_t))
            (fun w hw => (hA₂_eq_out w hw).1)
      · by_cases hWt₁ : W ∈ φ '' Metric.ball (0 : ℂ) t₁
        · have hev : A₂y =ᶠ[𝓝 W] fun _ => 0 :=
            Filter.eventually_of_mem (hopen_t₁.mem_nhds hWt₁) (fun w hw => by dsimp [A₂y]; rw [if_pos hw])
          exact (continuousAt_const.congr hev.symm).continuousWithinAt
        · have hW_notin_t : W ∈ (φ '' Metric.closedBall 0 t)ᶜ := fun hmem =>
            hWt₁ (Set.image_mono (Metric.closedBall_subset_ball ht_t₁) hmem)
          have hW_mem : W ∈ Q \ φ '' Metric.ball 0 t :=
            ⟨hW, fun hmem => hW_notin_t (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
          have hWξ : W ∈ ({ξ}ᶜ : Set ℂ) := fun h0 =>
            hW_notin_t ⟨0, Metric.mem_closedBall_self (le_of_lt ht0), by rw [hφ0, h0]⟩
          have hcA : ContinuousWithinAt A (Q \ φ '' Metric.ball 0 t) W :=
            ((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).continuousAt).mul
              (hF_an W hWξ).deriv.continuousAt).continuousWithinAt
          have hcAy : ContinuousWithinAt Ay (Q \ φ '' Metric.ball 0 t) W :=
            ((continuousAt_const.mul ((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).deriv.continuousAt).mul
              (hF_an W hWξ).deriv.continuousAt)).add
              (continuousAt_const.mul ((Complex.continuous_conj.continuousAt.comp (hF_an W hWξ).continuousAt).mul
                (hF_an W hWξ).deriv.deriv.continuousAt))).continuousWithinAt
          have hc_rhs : ContinuousWithinAt
              (fun w => ((-(ηy w) : ℝ) : ℂ) * A w + ((1 - η w : ℝ) : ℂ) * Ay w)
              (Q \ φ '' Metric.ball 0 t) W :=
            ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
              (hη_grad_cont.2.1 W hW_mem).neg).mul hcA).add
              ((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
                (continuousWithinAt_const.sub (hη_grad_cont.2.2 W hW_mem))).mul hcAy)
          have hc_Q : ContinuousWithinAt
              (fun w => ((-(ηy w) : ℝ) : ℂ) * A w + ((1 - η w : ℝ) : ℂ) * Ay w) Q W := by
            refine hc_rhs.mono_of_mem_nhdsWithin ?_
            have : Q ∩ (φ '' Metric.closedBall 0 t)ᶜ ⊆ Q \ φ '' Metric.ball 0 t := fun w hw =>
              ⟨hw.1, fun hmem => hw.2 (Set.image_mono Metric.ball_subset_closedBall hmem)⟩
            exact Filter.mem_of_superset (inter_mem_nhdsWithin Q (hopen_out.mem_nhds hW_notin_t)) this
          refine hc_Q.congr_of_eventuallyEq ?_ (hA₂_eq_out W hW_notin_t).2
          exact Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen_out.mem_nhds hW_notin_t))
            (fun w hw => (hA₂_eq_out w hw).2)
    refine ⟨hA₂_cont, ?_⟩
    have hgr := green_rectangle_div hR_pos hGx_Q hGy_Q hA₂_cont.1 hA₂_cont.2
    rw [hgr]
    congr 1
    · refine intervalIntegral.integral_congr (fun y _ => ?_)
      rw [hA₂_bdry ((R : ℂ) + (y : ℂ) * Complex.I) (Or.inl (by simp)),
        hA₂_bdry ((-R : ℂ) + (y : ℂ) * Complex.I) (Or.inr (Or.inl (by simp)))]
    · congr 1
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      rw [hA₂_bdry ((x : ℂ) + (R : ℂ) * Complex.I) (Or.inr (Or.inr (Or.inl (by simp)))),
        hA₂_bdry ((x : ℂ) + (-R : ℂ) * Complex.I) (Or.inr (Or.inr (Or.inr (by simp))))]
  -- Apply `green_annulus_polar` to `B` on `{t < ‖ζ‖ < s}`
  have hB_green :
      ∫ ζ in {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < s}, (Bx ζ + Complex.I * By ζ) =
        -∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
            deriv (fun u => F (φ u)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    exterior_dirichlet_annulus_green hφ_diff hφ_inj hφ0 hF_an ht0 hts hs1 ht_t₁ ht₁_t₂ ht₂_s
  -- Step C: Relate `∫_D 2 ‖F'‖²` to `∫_Q (A₂x + I * A₂y) + ∫_{t < ‖ζ‖ < s} (Bx + I * By)`!
  set Ann : Set ℂ := {ζ : ℂ | t < ‖ζ‖ ∧ ‖ζ‖ < s}
  have hAnn_open : IsOpen Ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hφ_Ann_sub_D : φ '' Ann ⊆ D := by
    rintro _ ⟨ζ, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have := hφs_sub_intQ ⟨ζ, by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt h2, rfl⟩
      exact ⟨Set.Ioo_subset_Icc_self this.1, Set.Ioo_subset_Icc_self this.2⟩
    · rintro ⟨ζ', hζ', heq⟩
      have h1' : ζ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_trans h2 hs1
      have h2' : ζ' ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball ht1 hζ'
      have := hφ_inj h1' h2' heq.symm
      rw [this] at h1
      have hle : ‖ζ'‖ ≤ t := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ'
      linarith
  -- Key pointwise identity on `φ '' Ann`: `(A₁x + I A₁y)(φ ζ) * ‖φ' ζ‖² = Bx ζ + I By ζ`
  -- and on `D`: `(2 ‖F' W‖²) = (A₂x W + I A₂y W) + indicator (φ '' Ann) (A₁x + I A₁y) W`!
  have hdiv_sum :
      ∫ W in D, (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) =
        (∫ W in Q, (A₂x W + Complex.I * A₂y W)) +
        (∫ ζ in Ann, (Bx ζ + Complex.I * By ζ)) := by
    -- First, `A₂x + I A₂y = 0` on `K_t ⊂ φ '' ball 0 t₁`, so `∫_Q (A₂x + I A₂y) = ∫_D (A₂x + I A₂y)`
    have hQ_eq_D : ∫ W in Q, (A₂x W + Complex.I * A₂y W) = ∫ W in D, (A₂x W + Complex.I * A₂y W) := by
      have hK_meas : MeasurableSet K_t :=
        ((isCompact_closedBall (0 : ℂ) t).image_of_continuousOn
          (hφ_diff.continuousOn.mono (Metric.closedBall_subset_ball ht1))).isClosed.measurableSet
      have hzero_K : ∀ W ∈ K_t, A₂x W + Complex.I * A₂y W = 0 := by
        intro W hW
        have hWt₁ : W ∈ φ '' Metric.ball (0 : ℂ) t₁ :=
          Set.image_mono (Metric.closedBall_subset_ball ht_t₁) hW
        dsimp only [A₂x, A₂y]
        rw [if_pos hWt₁, if_pos hWt₁]
        simp
      have hsplit : Q = D ∪ K_t := by
        ext W; constructor
        · intro hW; by_cases h : W ∈ K_t <;> [exact Or.inr h; exact Or.inl ⟨hW, h⟩]
        · rintro (⟨hW, _⟩ | hW)
          · exact hW
          · have := hK_t_sub_intQ hW
            exact ⟨Set.Ioo_subset_Icc_self this.1, Set.Ioo_subset_Icc_self this.2⟩
      have hdisj_DK : Disjoint D K_t := Set.disjoint_sdiff_left
      have hA₂_int_Q : IntegrableOn (fun W => A₂x W + Complex.I * A₂y W) Q volume :=
        (hA₂_green.1.1.add (continuousOn_const.mul hA₂_green.1.2)).integrableOn_compact
          (isCompact_Icc.reProdIm isCompact_Icc)
      rw [hsplit, MeasureTheory.setIntegral_union hdisj_DK hK_meas
        (hA₂_int_Q.mono_set (by rw [hsplit]; exact subset_union_left))
        (hA₂_int_Q.mono_set (by rw [hsplit]; exact subset_union_right))]
      have hK_zero : ∫ W in K_t, (A₂x W + Complex.I * A₂y W) = 0 := by
        rw [MeasureTheory.setIntegral_congr_fun hK_meas (fun W hW => hzero_K W hW),
          MeasureTheory.integral_zero]
      rw [hK_zero, add_zero]
    -- Second, pull `∫_{Ann} (Bx + I By)` forward to `φ '' Ann` via `integral_image_holomorphic_complex`
    have hAnn_push :
        ∫ ζ in Ann, (Bx ζ + Complex.I * By ζ) =
          ∫ W in φ '' Ann, ((((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W)) := by
      have hφ_Ann_diff : DifferentiableOn ℂ φ Ann :=
        hφ_diff.mono (fun ζ hζ => by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hζ.2 hs1)
      have hφ_Ann_inj : InjOn φ Ann :=
        hφ_inj.mono (fun ζ hζ => by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hζ.2 hs1)
      rw [integral_image_holomorphic_complex hAnn_open hφ_Ann_diff hφ_Ann_inj]
      refine MeasureTheory.setIntegral_congr_fun hAnn_open.measurableSet (fun ζ hζ => ?_)
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hζ.2 hs1
      have hζ_pos : 0 < ‖ζ‖ := lt_trans ht0 hζ.1
      have hφζ_ne : φ ζ ≠ ξ := fun h0 => by
        have := hφ_inj hζ_ball (Metric.mem_ball_self zero_lt_one) (h0.trans hφ0.symm)
        rw [this, norm_zero] at hζ_pos; exact lt_irrefl 0 hζ_pos
      have hφ'_ne : deriv φ ζ ≠ 0 := deriv_ne_zero_of_injOn Metric.isOpen_ball hφ_diff hφ_inj ζ hζ_ball
      have hchain : deriv (fun u => F (φ u)) ζ = deriv F (φ ζ) * deriv φ ζ :=
        ((hF_an (φ ζ) hφζ_ne).differentiableAt.hasDerivAt.comp ζ
          (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)).hasDerivAt).deriv
      have hB_simp : Bx ζ + Complex.I * By ζ =
          (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (ζ / ((‖ζ‖ : ℝ) : ℂ))) *
            (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
          ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (((2 * ‖deriv (fun u => F (φ u)) ζ‖ ^ 2 : ℝ)) : ℂ) := by
        dsimp [Bx, By]
        have hnorm : star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ =
            ((‖deriv (fun u => F (φ u)) ζ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm]
          have h1 := Complex.mul_conj (deriv (fun u => F (φ u)) ζ)
          rw [Complex.normSq_eq_norm_sq] at h1; exact h1
        have hζ_reim : (((ζ.re / ‖ζ‖ : ℝ) : ℂ) + Complex.I * ((ζ.im / ‖ζ‖ : ℝ) : ℂ)) =
            ζ / ((‖ζ‖ : ℝ) : ℂ) := by
          have hne : ((‖ζ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hζ_pos
          push_cast
          field_simp [hne]
          rw [mul_comm Complex.I]
          exact Complex.re_add_im ζ
        calc
          Bx ζ + Complex.I * By ζ
              = ((quinticCutoffDeriv t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
                  (((ζ.re / ‖ζ‖ : ℝ) : ℂ) + Complex.I * ((ζ.im / ‖ζ‖ : ℝ) : ℂ)) *
                  (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
                ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) *
                  (2 * (star (deriv (fun u => F (φ u)) ζ) * deriv (fun u => F (φ u)) ζ)) := by
                dsimp [Bx, By]; push_cast; ring_nf; simp [Complex.I_sq]; ring
          _ = (((quinticCutoffDeriv t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (ζ / ((‖ζ‖ : ℝ) : ℂ))) *
                (star (F (φ ζ)) * deriv (fun u => F (φ u)) ζ) +
              ((quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (((2 * ‖deriv (fun u => F (φ u)) ζ‖ ^ 2 : ℝ)) : ℂ) := by
                rw [hζ_reim, hnorm, Complex.ofReal_mul, Complex.ofReal_ofNat]
      rw [hB_simp, hchain, norm_mul, mul_pow]
      by_cases hζt₁ : ‖ζ‖ < t₁
      · have hφζ_t₁ : φ ζ ∈ φ '' Metric.ball (0 : ℂ) t₁ :=
          ⟨ζ, by simpa [Metric.mem_ball, dist_zero_right] using hζt₁, rfl⟩
        have hχ1 : quinticCutoff t₁ t₂ ‖ζ‖ = 1 := by simp [quinticCutoff, le_of_lt hζt₁]
        have hχ'0 : quinticCutoffDeriv t₁ t₂ ‖ζ‖ = 0 := by simp [quinticCutoffDeriv, le_of_lt hζt₁]
        dsimp only [A₂x, A₂y]
        rw [if_pos hφζ_t₁, if_pos hφζ_t₁]
        simp [hχ1, hχ'0]
        push_cast; ring
      · have hφζ_nt₁ : φ ζ ∉ φ '' Metric.ball (0 : ℂ) t₁ := by
          rintro ⟨ζ', hζ', heq⟩
          have hζ'_1 : ζ' ∈ Metric.ball (0 : ℂ) 1 :=
            Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ (lt_trans ht₂_s hs1))) hζ'
          have := hφ_inj hζ'_1 hζ_ball heq
          subst this
          exact hζt₁ (by simpa [Metric.mem_ball, dist_zero_right] using hζ')
        have hφζ_s : φ ζ ∈ φ '' Metric.ball (0 : ℂ) s :=
          ⟨ζ, by simpa [Metric.mem_ball, dist_zero_right] using hζ.2, rfl⟩
        have hη_val : η (φ ζ) = quinticCutoff t₁ t₂ ‖ζ‖ := by
          dsimp [η]; rw [if_pos hφζ_s, hφinv_left ζ hζ_ball]
        -- Relate `ηx(φ ζ) + I ηy(φ ζ)` to `quinticCutoffDeriv * ζ / ‖ζ‖ * star(φinv'(φ ζ))`
        have hφinv_deriv : deriv φinv (φ ζ) = (deriv φ ζ)⁻¹ := by
          have h1 : HasDerivAt (fun u => φinv (φ u)) (deriv φinv (φ ζ) * deriv φ ζ) ζ :=
            (hφinv_diff.differentiableAt (hφ_open.mem_nhds ⟨ζ, hζ_ball, rfl⟩)).hasDerivAt.comp ζ
              (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)).hasDerivAt
          have h2 : HasDerivAt (fun u => φinv (φ u)) 1 ζ :=
            (hasDerivAt_id ζ).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hζ_ball) hφinv_left)
          have hmul : deriv φinv (φ ζ) * deriv φ ζ = 1 := h1.unique h2
          exact eq_inv_of_mul_eq_one_left hmul
        have hη_grad : ((ηx (φ ζ) : ℝ) : ℂ) + Complex.I * ((ηy (φ ζ) : ℝ) : ℂ) =
            ((quinticCutoffDeriv t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (ζ / ((‖ζ‖ : ℝ) : ℂ)) *
              star (deriv φinv (φ ζ)) := by
          have hφinv_at := (hφinv_diff.differentiableAt (hφ_open.mem_nhds ⟨ζ, hζ_ball, rfl⟩)).hasDerivAt.complexToReal_fderiv
          have hnorm_at : HasFDerivAt (fun z : ℂ => ‖z‖)
              ((ζ.re / ‖ζ‖) • Complex.reCLM + (ζ.im / ‖ζ‖) • Complex.imCLM) (φinv (φ ζ)) := by
            rw [hφinv_left ζ hζ_ball]
            exact hasFDerivAt_complex_norm ζ (norm_pos_iff.mp hζ_pos)
          have hopen_s : IsOpen (φ '' Metric.ball 0 s) := by
            have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
              rintro ⟨c, hc⟩
              have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
                (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
              have := hφ_inj (Metric.mem_ball_self zero_lt_one)
                (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
              norm_num at this
            exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
              (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
              (Metric.ball 0 s) (Metric.ball_subset_ball (le_of_lt hs1)) Metric.isOpen_ball
          have hev_w : η =ᶠ[𝓝 (φ ζ)] fun u => quinticCutoff t₁ t₂ ‖φinv u‖ :=
            Filter.eventually_of_mem (hopen_s.mem_nhds hφζ_s) (fun u hu => by dsimp [η]; rw [if_pos hu])
          have hcomp_norm : HasFDerivAt (fun u => ‖φinv u‖)
              (((ζ.re / ‖ζ‖) • Complex.reCLM + (ζ.im / ‖ζ‖) • Complex.imCLM).comp
                ((deriv φinv (φ ζ)) • (1 : ℂ →L[ℝ] ℂ))) (φ ζ) :=
            hnorm_at.comp (φ ζ) hφinv_at
          have hfd := ((quinticCutoff_hasDerivAt ht₁_t₂ ‖φinv (φ ζ)‖).comp_hasFDerivAt (φ ζ)
            hcomp_norm).congr_of_eventuallyEq hev_w
          rw [hφinv_left ζ hζ_ball] at hfd
          have hx_eq : ηx (φ ζ) = quinticCutoffDeriv t₁ t₂ ‖ζ‖ *
              (ζ.re * (deriv φinv (φ ζ)).re + ζ.im * (deriv φinv (φ ζ)).im) / ‖ζ‖ := by
            dsimp [ηx]; rw [hfd.fderiv]; simp [smul_eq_mul]; ring
          have hy_eq : ηy (φ ζ) = quinticCutoffDeriv t₁ t₂ ‖ζ‖ *
              (ζ.im * (deriv φinv (φ ζ)).re - ζ.re * (deriv φinv (φ ζ)).im) / ‖ζ‖ := by
            dsimp [ηy]; rw [hfd.fderiv]; simp [smul_eq_mul, Complex.mul_re, Complex.mul_im]; ring
          rw [hx_eq, hy_eq]
          have hne : ((‖ζ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hζ_pos
          apply Complex.ext
          · simp [Complex.div_re, Complex.mul_re, Complex.mul_im,
              Complex.conj_re, Complex.conj_im, Complex.normSq_ofReal]
            field_simp [ne_of_gt hζ_pos]
          · simp [Complex.div_im, Complex.mul_re, Complex.mul_im,
              Complex.conj_re, Complex.conj_im, Complex.normSq_ofReal]
            field_simp [ne_of_gt hζ_pos]; ring
        have hmul_star : ((‖deriv φ ζ‖ ^ 2 : ℝ) : ℂ) * star (deriv φinv (φ ζ)) = deriv φ ζ := by
          rw [hφinv_deriv, star_inv₀]
          have h1 := Complex.mul_conj (deriv φ ζ)
          rw [Complex.normSq_eq_norm_sq] at h1
          have hne : star (deriv φ ζ) ≠ 0 := star_ne_zero.mpr hφ'_ne
          calc
            ((‖deriv φ ζ‖ ^ 2 : ℝ) : ℂ) * (star (deriv φ ζ))⁻¹
                = (deriv φ ζ * star (deriv φ ζ)) * (star (deriv φ ζ))⁻¹ := by rw [← h1]; rfl
            _ = deriv φ ζ := mul_inv_cancel_right₀ hne _
        have hA₂_rew : A₂x (φ ζ) + Complex.I * A₂y (φ ζ) =
            -(((ηx (φ ζ) : ℝ) : ℂ) + Complex.I * ((ηy (φ ζ) : ℝ) : ℂ)) * A (φ ζ) +
            ((1 - quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (((2 * ‖deriv F (φ ζ)‖ ^ 2 : ℝ)) : ℂ) := by
          dsimp only [A₂x, A₂y]
          rw [if_neg hφζ_nt₁, if_neg hφζ_nt₁, hη_val]
          calc
            ((-(ηx (φ ζ)) : ℝ) : ℂ) * A (φ ζ) + ((1 - quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * Ax (φ ζ) +
                Complex.I * (((-(ηy (φ ζ)) : ℝ) : ℂ) * A (φ ζ) + ((1 - quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * Ay (φ ζ))
                = -(((ηx (φ ζ) : ℝ) : ℂ) + Complex.I * ((ηy (φ ζ) : ℝ) : ℂ)) * A (φ ζ) +
                  ((1 - quinticCutoff t₁ t₂ ‖ζ‖ : ℝ) : ℂ) * (Ax (φ ζ) + Complex.I * Ay (φ ζ)) := by
                    push_cast; ring
            _ = _ := by rw [hA_div (φ ζ)]
        rw [hA₂_rew, hη_grad]
        dsimp [A]
        simp only [Complex.star_def] at hmul_star ⊢
        push_cast at hmul_star ⊢
        linear_combination (-(quinticCutoffDeriv t₁ t₂ ‖ζ‖ : ℂ) * (ζ / ((‖ζ‖ : ℝ) : ℂ)) *
          ((starRingEnd ℂ) (F (φ ζ)) * deriv F (φ ζ))) * hmul_star
    -- Third, outside `φ '' Ann`, `A₂x + I A₂y = 2 ‖F'‖²` on `D \ φ '' Ann`!
    have hD_outside : ∀ W ∈ D \ φ '' Ann,
        (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W) = 0 := by
      intro W hW
      have hW_notin_s : W ∉ φ '' Metric.ball (0 : ℂ) s := by
        rintro ⟨ζ, hζ, rfl⟩
        have hζ_gt : t < ‖ζ‖ := by
          by_contra hle; push Not at hle
          exact hW.1.2 ⟨ζ, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, rfl⟩
        exact hW.2 ⟨ζ, ⟨hζ_gt, by simpa [Metric.mem_ball, dist_zero_right] using hζ⟩, rfl⟩
      have hW_notin_t₁ : W ∉ φ '' Metric.ball (0 : ℂ) t₁ := fun hmem =>
        hW_notin_s (Set.image_mono (Metric.ball_subset_ball (le_of_lt (lt_trans ht₁_t₂ ht₂_s))) hmem)
      have hW_notin_t₂ : W ∉ φ '' Metric.closedBall (0 : ℂ) t₂ := fun hmem =>
        hW_notin_s (Set.image_mono (Metric.closedBall_subset_ball ht₂_s) hmem)
      have hW_out_half : W ∉ φ '' Metric.closedBall 0 (t / 2) := fun hmem =>
        hW.1.2 (Set.image_mono (Metric.closedBall_subset_closedBall (by linarith)) hmem)
      have hWξ : W ∈ ({ξ}ᶜ : Set ℂ) := fun h0 =>
        hW.1.2 ⟨0, Metric.mem_closedBall_self (le_of_lt ht0), by rw [hφ0, h0]⟩
      obtain ⟨ex, ey, hfd, _, h0_out⟩ := hη_fderiv W hWξ hW_out_half
      have hηx0 : ηx W = 0 := by simp [ηx, hfd.fderiv, (h0_out hW_notin_t₂).1]
      have hηy0 : ηy W = 0 := by simp [ηy, hfd.fderiv, (h0_out hW_notin_t₂).2]
      have hη0 : η W = 0 := by dsimp [η]; rw [if_neg hW_notin_s]
      simp only [A₂x, A₂y, if_neg hW_notin_t₁, hηx0, hηy0, hη0, neg_zero, Complex.ofReal_zero,
        zero_mul, zero_add, sub_zero, Complex.ofReal_one, one_mul]
      rw [hA_div W, sub_self]
    rw [hQ_eq_D, hAnn_push]
    have hφAnn_meas : MeasurableSet (φ '' Ann) := by
      have hopen : IsOpen (φ '' Ann) := by
        have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hφ_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hφ_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_const
          Ann (fun ζ hζ => by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hζ.2 hs1) hAnn_open
      exact hopen.measurableSet
    have hint_diff : IntegrableOn (fun W => (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W))
        D volume :=
      (Complex.ofRealCLM.integrable_comp (hint_D.const_mul 2)).sub
        (((hA₂_green.1.1.add (continuousOn_const.mul hA₂_green.1.2)).integrableOn_compact
          (isCompact_Icc.reProdIm isCompact_Icc)).mono_set Set.diff_subset)
    have hD_eq_Ann :
        ∫ W in φ '' Ann, ((((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W)) =
        ∫ W in D, ((((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W)) := by
      have hunion : D = (φ '' Ann) ∪ (D \ φ '' Ann) := by
        ext W; constructor
        · intro hW; by_cases h : W ∈ φ '' Ann <;> [exact Or.inl h; exact Or.inr ⟨hW, h⟩]
        · rintro (hW | ⟨hW, _⟩) <;> [exact hφ_Ann_sub_D hW; exact hW]
      conv_rhs => rw [hunion]
      rw [MeasureTheory.setIntegral_union disjoint_sdiff_self_right (hD_meas.diff hφAnn_meas)
        (hint_diff.mono_set hφ_Ann_sub_D) (hint_diff.mono_set Set.sdiff_subset)]
      have hz : ∫ W in D \ φ '' Ann,
          ((((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) - (A₂x W + Complex.I * A₂y W)) = 0 := by
        rw [MeasureTheory.setIntegral_congr_fun (hD_meas.diff hφAnn_meas) hD_outside,
          MeasureTheory.integral_zero]
      rw [hz, add_zero]
    rw [hD_eq_Ann, ← MeasureTheory.integral_add
      (by
        have h1 : IntegrableOn (fun W => (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ)) D volume :=
          Complex.ofRealCLM.integrable_comp (hint_D.const_mul 2)
        exact (h1.sub hint_diff).congr_fun (fun W _ => by dsimp; ring) hD_meas)
      hint_diff]
    refine MeasureTheory.setIntegral_congr_fun hD_meas (fun W _ => by ring)
  -- Step D: Bound the outer boundary integral `∂ Q_R` by `16 CF² R / (R - ‖ξ‖)³`
  have hbdry_bound :
      ‖(∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ x in (-R)..R,
          (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I)))‖ ≤
        16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 :=
    exterior_dirichlet_outer_bdry_bound hCF_nn hCF hR_pos hR_ξ
  -- Take real parts of `hdiv_sum`, divide by 2, and apply `hV_le_D`!
  have hre_lhs : (∫ W in D, (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ)).re = 2 * ∫ W in D, ‖deriv F W‖ ^ 2 := by
    have h1 : ∫ W in D, (((2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) =
        (((∫ W in D, 2 * ‖deriv F W‖ ^ 2 : ℝ)) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (hint_D.const_mul 2)
    rw [h1, Complex.ofReal_re, MeasureTheory.integral_const_mul]
  rw [hA₂_green.2, hB_green] at hdiv_sum
  have hre := congr_arg Complex.re hdiv_sum
  rw [hre_lhs, Complex.add_re] at hre
  have hre_bdry :
      ((∫ y in (-R)..R, (A ((R : ℂ) + (y : ℂ) * Complex.I) - A ((-R : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I * (∫ x in (-R)..R,
          (A ((x : ℂ) + (R : ℂ) * Complex.I) - A ((x : ℂ) + (-R : ℂ) * Complex.I)))).re ≤
        16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 :=
    le_trans (Complex.re_le_norm _) hbdry_bound
  have hhalf_re :
      ((-(1 / 2 : ℝ) : ℂ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          deriv (fun ζ => F (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re =
      (1 / 2 : ℝ) * (-∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (F (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
          deriv (fun ζ => F (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re := by
    simp [Complex.neg_re, Complex.mul_re]
  have hdiv_step : 16 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 / 2 = 8 * CF ^ 2 * R / (R - ‖ξ‖) ^ 3 := by ring
  linarith [hV_le_D, hre, hre_bdry, hhalf_re, hdiv_step]

/-! ### Part 3: Parseval, Faber Polynomials, Mixed Grunsky Inequality & Two-Sided Green Bound (Lemma 2.1) -/

private lemma integral_exp_int_mul_I (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I)) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [intervalIntegral.integral_const]
  · have hk_ne : ((k : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ : ℝ => Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) / ((k : ℂ) * Complex.I))
      (f' := fun θ : ℝ => Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I))
      (fun θ _ => by
        have h1 : HasDerivAt (fun x : ℝ => ((k : ℂ) * (x : ℂ)) * Complex.I) ((k : ℂ) * Complex.I) θ := by
          have ha : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := by simpa using (hasDerivAt_id θ).ofReal_comp
          simpa [mul_one] using (ha.const_mul (k : ℂ)).mul_const Complex.I
        have h2 := h1.cexp.div_const ((k : ℂ) * Complex.I)
        convert h2 using 1
        field_simp [hk_ne])
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h2pi : Complex.exp (((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * Complex.I) = 1 := by
      have h1 : ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    rw [hftc, h2pi, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self]

private lemma bessel_circle_holomorphic {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball 0 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (M : ℕ) :
    let a : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0
    2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
  dsimp only
  set a : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0
  set f : ℝ → ℂ := fun θ => deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  set S : ℝ → ℂ := fun θ =>
    ∑ k ∈ Finset.Icc 1 M, ((k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))) *
      Complex.exp ((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)
  -- Step 1: Fourier coefficient of `f` at frequency `k - 1` equals `k * a k * ρ^(k - 1)` by Cauchy's formula
  have hcoeff : ∀ k ∈ Finset.Icc 1 M,
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f θ * Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) =
      ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hGan : AnalyticOnNhd ℂ G (Metric.ball 0 1) := hG.analyticOnNhd Metric.isOpen_ball
    have hG'diff : DifferentiableOn ℂ (deriv G) (Metric.closedBall 0 ρ) :=
      hGan.deriv.differentiableOn.mono (Metric.closedBall_subset_ball hρ1)
    have hderiv_k : iteratedDeriv (k - 1) (deriv G) 0 = iteratedDeriv k G 0 := by
      have h1 : iteratedDeriv (k - 1 + 1) G = iteratedDeriv (k - 1) (deriv G) :=
        iteratedDeriv_succ' (f := G) (n := k - 1)
      rw [← h1, Nat.sub_add_cancel hk1]
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have hcoeff_cauchy :
        ((k - 1).factorial : ℂ)⁻¹ * iteratedDeriv (k - 1) (deriv G) 0 =
          (2 * Real.pi * Complex.I : ℂ)⁻¹ *
            (∮ z in C(0, ρ), (z - 0)⁻¹ ^ (k - 1 + 1) * deriv G z) := by
      have hq := (hG'diff.diffContOnCl_ball subset_rfl).circleIntegral_one_div_sub_center_pow_smul hρ0 (k - 1)
      simp only [smul_eq_mul, one_div, ← inv_pow] at hq
      rw [hq]
      have hfac_ne : (((k - 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 1)
      field_simp [h2pi_ne, hfac_ne]
    -- Convert `∮ z in C(0, ρ), z⁻¹^k * deriv G z` to `∫_0^{2π} f θ * exp(-i (k-1) θ) dθ`
    have hρ_ne : (ρ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hρ0
    have hcirc : (∮ z in C(0, ρ), (z - 0)⁻¹ ^ (k - 1 + 1) * deriv G z) =
        Complex.I * ((ρ : ℂ) ^ (k - 1))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            f θ * Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      simp only [circleMap, zero_add, sub_zero, deriv_circleMap, smul_eq_mul, f]
      have hexp_inv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (k - 1) =
          Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
        congr 1; ring
      have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      rw [mul_inv, mul_pow, pow_succ, pow_succ]
      calc
        (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * Complex.I *
            (((ρ : ℂ)⁻¹ ^ (k - 1) * (ρ : ℂ)⁻¹) *
              ((Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (k - 1) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) *
              deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))
            = Complex.I * ((ρ : ℂ)⁻¹ ^ (k - 1)) *
                (deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                  (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (k - 1)) *
                ((ρ : ℂ) * (ρ : ℂ)⁻¹) *
                (Complex.exp ((θ : ℂ) * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹) := by ring
        _ = Complex.I * ((ρ : ℂ) ^ (k - 1))⁻¹ *
              (deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I))) := by
              rw [mul_inv_cancel₀ hρ_ne, mul_inv_cancel₀ hexp_ne, mul_one, mul_one, inv_pow, hexp_inv]
    rw [hcirc, hderiv_k] at hcoeff_cauchy
    have hfac_eq : (k : ℂ) * ((k.factorial : ℂ)⁻¹) = ((k - 1).factorial : ℂ)⁻¹ := by
      have hk_eq : k.factorial = k * (k - 1).factorial := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        rw [Nat.sub_add_cancel hk1]
      rw [hk_eq]
      push_cast
      have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hf0 : (((k - 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - 1)
      field_simp [hk0, hf0]
    have hpow_ne : (ρ : ℂ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hρ_ne
    have hI_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    set I0 : ℂ := ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f θ * Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I))
    have h1 : ((k : ℂ) * a k) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ * (Complex.I * ((ρ : ℂ) ^ (k - 1))⁻¹ * I0) := by
      dsimp [a]
      rw [← mul_assoc, hfac_eq]
      exact hcoeff_cauchy
    calc
      I0 = ((2 * Real.pi : ℝ) : ℂ) * ((ρ : ℂ) ^ (k - 1)) *
              ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (Complex.I * ((ρ : ℂ) ^ (k - 1))⁻¹ * I0)) := by
            push_cast
            field_simp [h2pi_ne, hI_ne, hpow_ne]
      _ = ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))) := by
            rw [← h1]; ring
  -- Step 2: Bessel expansion `0 ≤ ∫ ‖f θ - S θ‖² dθ = ∫ ‖f‖² - 2π ∑ k² ‖a k‖² ρ^(2(k-1))`
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    have hmaps : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hρ0), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hρ1
    exact ((hG.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).comp_continuous h1 hmaps
  have hS_cont : Continuous S := by
    refine continuous_finset_sum _ (fun k _ => ?_)
    exact continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  have hnonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ - S θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ => sq_nonneg _)
  have hexpand : ∀ θ : ℝ,
      ‖f θ - S θ‖ ^ 2 = ‖f θ‖ ^ 2 - 2 * (f θ * star (S θ)).re + ‖S θ‖ ^ 2 := fun θ => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hcross : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ * star (S θ)) =
      (((2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) : ℝ)) : ℂ) := by
    have hterm : ∀ θ : ℝ, f θ * star (S θ) =
        ∑ k ∈ Finset.Icc 1 M,
          star ((k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))) *
            (f θ * Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I))) := fun θ => by
      dsimp [S]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [map_mul, ← Complex.exp_conj]
      have hconj : starRingEnd ℂ ((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) =
          -((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) := by
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [hconj, ← Complex.star_def]
      ring
    simp_rw [hterm]
    rw [intervalIntegral.integral_finset_sum (fun k _ =>
      (by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hsum_eq :
        ∑ k ∈ Finset.Icc 1 M, ∫ θ in (0 : ℝ)..(2 * Real.pi),
          star ((k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))) *
            (f θ * Complex.exp (-((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I))) =
        ∑ k ∈ Finset.Icc 1 M,
          ((2 * Real.pi : ℝ) : ℂ) * (((k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [intervalIntegral.integral_const_mul, hcoeff k hk]
      set c := (k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))
      have hcs : star c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm]
        have h1 := Complex.mul_conj c
        rw [Complex.normSq_eq_norm_sq] at h1; exact h1
      have hcnorm : ‖c‖ ^ 2 = (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) := by
        dsimp [c]
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hρ0), mul_pow, mul_pow, ← pow_mul, mul_comm (k - 1) 2]
      calc
        star c * (((2 * Real.pi : ℝ) : ℂ) * c)
            = ((2 * Real.pi : ℝ) : ℂ) * (star c * c) := by ring
        _ = ((2 * Real.pi : ℝ) : ℂ) * (((k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) : ℝ) : ℂ) := by
              rw [hcs, hcnorm]
    rw [hsum_eq, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
  have hSsq : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖S θ‖ ^ 2 =
      2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) := by
    have hcomplex : ∫ θ in (0 : ℝ)..(2 * Real.pi), (S θ * star (S θ)) =
        (((2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) : ℝ)) : ℂ) := by
      have hexp : ∀ θ : ℝ, S θ * star (S θ) =
          ∑ k ∈ Finset.Icc 1 M, ∑ l ∈ Finset.Icc 1 M,
            (((k : ℂ) * a k * (ρ : ℂ) ^ (k - 1)) * star ((l : ℂ) * a l * (ρ : ℂ) ^ (l - 1))) *
              Complex.exp (((((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) := fun θ => by
        dsimp [S]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [map_mul, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ ((((l - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) =
            -((((l - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) := by
          simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [hconj, ← Complex.star_def]
        have he : Complex.exp ((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) *
            Complex.exp (-((((l - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)) =
            Complex.exp (((((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc
          ((k : ℂ) * a k * (ρ : ℂ) ^ (k - 1)) * Complex.exp ((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) *
              (star ((l : ℂ) * a l * (ρ : ℂ) ^ (l - 1)) *
                Complex.exp (-((((l - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I)))
              = (((k : ℂ) * a k * (ρ : ℂ) ^ (k - 1)) * star ((l : ℂ) * a l * (ρ : ℂ) ^ (l - 1))) *
                  (Complex.exp ((((k - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I) *
                    Complex.exp (-((((l - 1 : ℕ) : ℂ) * (θ : ℂ)) * Complex.I))) := by ring
          _ = _ := by rw [he]
      simp_rw [hexp]
      rw [intervalIntegral.integral_finset_sum (fun k _ =>
        (continuous_finset_sum _ (fun l _ => by fun_prop)).intervalIntegrable _ _)]
      have hinner : ∀ k ∈ Finset.Icc 1 M,
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ l ∈ Finset.Icc 1 M,
            (((k : ℂ) * a k * (ρ : ℂ) ^ (k - 1)) * star ((l : ℂ) * a l * (ρ : ℂ) ^ (l - 1))) *
              Complex.exp (((((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ)) * Complex.I)) =
          ((2 * Real.pi : ℝ) : ℂ) * (((k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) : ℝ) : ℂ) := by
        intro k hk
        rw [intervalIntegral.integral_finset_sum (fun l _ => by
          exact (continuous_const.mul (Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).intervalIntegrable _ _)]
        rw [Finset.sum_eq_single k]
        · rw [intervalIntegral.integral_const_mul]
          have h0 := integral_exp_int_mul_I ((((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ)))
          simp only [sub_self, Int.cast_zero, ↓reduceIte] at h0
          rw [show ((((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) : ℂ)) = (((((k - 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) : ℤ) : ℂ)) by push_cast; rfl]
          rw [integral_exp_int_mul_I]
          simp only [sub_self, ↓reduceIte]
          set c := (k : ℂ) * a k * ((ρ : ℂ) ^ (k - 1))
          have hcs : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
            have h1 := Complex.mul_conj c; rw [Complex.normSq_eq_norm_sq] at h1; exact h1
          have hcnorm : ‖c‖ ^ 2 = (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) := by
            dsimp [c]
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt hρ0), mul_pow, mul_pow, ← pow_mul, mul_comm (k - 1) 2]
          rw [hcs, hcnorm, mul_comm]
        · intro l hl hlk
          rw [intervalIntegral.integral_const_mul]
          rw [show ((((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) : ℂ)) = (((((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) : ℤ) : ℂ)) by push_cast; rfl]
          rw [integral_exp_int_mul_I]
          have hne : ((k - 1 : ℕ) : ℤ) - ((l - 1 : ℕ) : ℤ) ≠ 0 := by
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
            omega
          rw [if_neg hne, mul_zero]
        · intro hk'; exact absurd hk hk'
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
    have hre := congr_arg Complex.re hcomplex
    change Complex.reCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), S θ * star (S θ)) = _ at hre
    rw [Complex.ofReal_re, ← Complex.reCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous _).intervalIntegrable _ _)] at hre
    rw [← hre]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    have h1 := Complex.mul_conj (S θ)
    rw [Complex.normSq_eq_norm_sq] at h1
    simp only [Complex.reCLM_apply, Complex.star_def, h1, Complex.ofReal_re]
  have hcross_re : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f θ * star (S θ)).re =
      2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1)) := by
    have hre := congr_arg Complex.re hcross
    change Complex.reCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * star (S θ)) = _ at hre
    rw [Complex.ofReal_re, ← Complex.reCLM.intervalIntegral_comp_comm
      ((by fun_prop : Continuous _).intervalIntegrable _ _)] at hre
    exact hre
  simp_rw [hexpand] at hnonneg
  have hi1 : IntervalIntegrable (fun θ => ‖f θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hf_cont.norm.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ => 2 * (f θ * star (S θ)).re) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_re.comp (hf_cont.mul (Complex.continuous_conj.comp hS_cont)))).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ => ‖S θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (hS_cont.norm.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, hcross_re, hSsq] at hnonneg
  linarith

private lemma integral_pow_real (a b : ℝ) (n : ℕ) :
    (∫ x in a..b, x ^ n) = (b ^ (n + 1) - a ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
  have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (x ^ n) x := fun x _ => by
    have h1 := (hasDerivAt_pow (n + 1) x).div_const ((n + 1 : ℕ) : ℝ)
    refine h1.congr_deriv ?_
    simp [mul_div_cancel_left₀ _ hn']
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow n).intervalIntegrable a b)
  rw [hftc, sub_div]

private lemma continuousOn_intervalIntegral_of_continuousOn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun x : ℝ => ∫ y in c..d, F (x, y)) (Set.Icc a b) := by
  have heq : (fun x : ℝ => ∫ y in c..d, F (x, y)) = fun x : ℝ => ∫ y in Set.Ioc c d, F (x, y) :=
    funext fun x => intervalIntegral.integral_of_le hcd
  rw [heq]
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · intro x hx
    exact (hF.comp (continuousOn_const.prodMk continuousOn_id)
      (fun y hy => ⟨hx, Set.Ioc_subset_Icc_self hy⟩)).aestronglyMeasurable measurableSet_Ioc
  · intro x hx
    exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
      hM (x, y) ⟨hx, Set.Ioc_subset_Icc_self hy⟩
  · exact (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun y hy =>
      hF.comp (continuousOn_id.prodMk continuousOn_const) (fun x hx => ⟨hx, Set.Ioc_subset_Icc_self hy⟩)

private lemma dirichlet_annulus_taylor_parseval {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1))
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hr1 : r < 1) (M : ℕ) :
    let a : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0
    Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖a k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)) ≤
      ∫ w in {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r}, ‖deriv G w‖ ^ 2 := by
  dsimp only
  set a : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0
  have hG'cont : ContinuousOn (fun w => ((‖deriv G w‖ ^ 2 : ℝ) : ℂ)) {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ r} :=
    Complex.continuous_ofReal.comp_continuousOn
      (((hG.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn.mono
        (fun w hw => by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hw.2 hr1)).norm.pow 2)
  have hpol := integral_annulus_polar hr₀ hr₀r _ hG'cont
  have hpol_re := congr_arg Complex.re hpol
  have hlhs_re : (∫ w in {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r}, ((‖deriv G w‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ w in {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r}, ‖deriv G w‖ ^ 2 := by
    have hint : IntegrableOn (fun w => ‖deriv G w‖ ^ 2) {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r} volume := by
      have hc : ContinuousOn (fun w => ‖deriv G w‖ ^ 2) (Metric.closedBall 0 r) :=
        (((hG.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn.mono
          (Metric.closedBall_subset_ball hr1)).norm.pow 2)
      exact (hc.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
        (fun w hw => by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hw.2)
    change (∫ w in {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r}, Complex.ofRealCLM (‖deriv G w‖ ^ 2)).re = _
    rw [Complex.ofRealCLM.integral_comp_comm hint, Complex.ofRealCLM_apply, Complex.ofReal_re]
  rw [hlhs_re] at hpol_re
  have hrhs_re : (∫ ρ in r₀..r, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((ρ : ℝ) : ℂ) * ((‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)).re =
      ∫ ρ in r₀..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
    have hinner : ∀ ρ ∈ Set.uIcc r₀ r,
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((ρ : ℝ) : ℂ) * ((‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ) : ℂ)) =
        (((ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 : ℝ)) : ℂ) := by
      intro ρ hρ
      rw [Set.uIcc_of_le (le_of_lt hr₀r)] at hρ
      have hcont_θ : Continuous (fun θ : ℝ => ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
        have h1 : Continuous (fun θ : ℝ => (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
        have hmaps : ∀ θ : ℝ, (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun θ => by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hr₀ hρ.1)),
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_le_of_lt hρ.2 hr1
        exact (((hG.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).comp_continuous h1 hmaps).norm.pow 2
      rw [intervalIntegral.integral_const_mul]
      change (ρ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.ofRealCLM (‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) = _
      rw [Complex.ofRealCLM.intervalIntegral_comp_comm (hcont_θ.intervalIntegrable _ _),
        Complex.ofRealCLM_apply, Complex.ofReal_mul]
    rw [intervalIntegral.integral_congr hinner]
    have hcont_ρ : ContinuousOn (fun ρ : ℝ => ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) (Set.uIcc r₀ r) := by
      rw [Set.uIcc_of_le (le_of_lt hr₀r)]
      refine continuousOn_id.mul ?_
      have hcont2 : ContinuousOn (fun p : ℝ × ℝ => ‖deriv G ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ^ 2)
          (Set.Icc r₀ r ×ˢ Set.Icc 0 (2 * Real.pi)) := by
        have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
            (Set.Icc r₀ r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball 0 1) := by
          rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hr₀ h1)),
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact lt_of_le_of_lt h2 hr1
        exact (((hG.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).comp
          ((Complex.continuous_ofReal.comp continuous_fst).mul
            (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
              continuous_const))).continuousOn hmaps).norm.pow 2
      exact continuousOn_intervalIntegral_of_continuousOn (le_of_lt hr₀r) (show (0 : ℝ) ≤ 2 * Real.pi by positivity) hcont2
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm (hcont_ρ.intervalIntegrable (μ := volume))
    simpa only [Complex.ofRealCLM_apply, Function.comp_apply, Complex.ofReal_re] using congr_arg Complex.re hcomm
  rw [hrhs_re] at hpol_re
  rw [hpol_re]
  have hcont_ρ_all : ContinuousOn (fun ρ : ℝ => ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) (Set.uIcc r₀ r) := by
    rw [Set.uIcc_of_le (le_of_lt hr₀r)]
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ => ‖deriv G ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ^ 2)
        (Set.Icc r₀ r ×ˢ Set.Icc 0 (2 * Real.pi)) := by
      have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc r₀ r ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball 0 1) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hr₀ h1)),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt h2 hr1
      exact (((hG.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).comp
        ((Complex.continuous_ofReal.comp continuous_fst).mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul
            continuous_const))).continuousOn hmaps).norm.pow 2
    exact continuousOn_id.mul (continuousOn_intervalIntegral_of_continuousOn (le_of_lt hr₀r) (show (0 : ℝ) ≤ 2 * Real.pi by positivity) hcont2)
  have hmono :
      ∫ ρ in r₀..r, (2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * k - 1)) ≤
      ∫ ρ in r₀..r, ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖deriv G ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (le_of_lt hr₀r)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hcont_ρ_all.intervalIntegrable ?_
    · intro ρ hρ
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hr₀ hρ.1
      have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ.2 hr1
      have hb := bessel_circle_holomorphic hG hρ_pos hρ_lt1 M
      have hmul := mul_le_mul_of_nonneg_left hb (le_of_lt hρ_pos)
      have hpow : ρ * (2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * (k - 1))) =
          2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * k - 1) := by
        rw [← mul_assoc, mul_comm ρ (2 * Real.pi), mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hpe : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
        rw [hpe, pow_succ]
        ring
      linarith
  have heval :
      (∫ ρ in r₀..r, (2 * Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * ‖a k‖ ^ 2 * ρ ^ (2 * k - 1))) =
        Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖a k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum (fun k _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [show (2 * Real.pi) = Real.pi * 2 by ring, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [intervalIntegral.integral_const_mul]
    have hpow_int : (∫ ρ in r₀..r, ρ ^ (2 * k - 1)) = (r ^ (2 * k) - r₀ ^ (2 * k)) / (2 * (k : ℝ)) := by
      have h1 := integral_pow_real r₀ r (2 * k - 1)
      have h2 : 2 * k - 1 + 1 = 2 * k := by omega
      rw [h2] at h1
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h1
    rw [hpow_int]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hk_ne]
  linarith

private lemma parseval_laurent_boundary {N : ℕ} (c : ℕ → ℂ) {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball 0 1)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let g : ℂ → ℂ := fun ζ => (∑ n ∈ Finset.Icc 1 N, c n * ζ⁻¹ ^ n) + H ζ
    (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        star (g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re ≤
      Real.pi * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 * t⁻¹ ^ (2 * n) := by
  dsimp only
  set P : ℂ → ℂ := fun ζ => ∑ n ∈ Finset.Icc 1 N, c n * ζ⁻¹ ^ n
  set g : ℂ → ℂ := fun ζ => P ζ + H ζ
  have hHan : AnalyticOnNhd ℂ H (Metric.ball 0 1) := hH.analyticOnNhd Metric.isOpen_ball
  -- Taylor partial sums `H_M` of `H` converge uniformly with derivative to `H, deriv H` on `sphere 0 t`
  set a : ℕ → ℂ := fun l => ((l.factorial : ℂ)⁻¹) * iteratedDeriv l H 0
  set HM : ℕ → ℂ → ℂ := fun M ζ => ∑ l ∈ Finset.range (M + 1), a l * ζ ^ l
  set HM' : ℕ → ℂ → ℂ := fun M ζ => ∑ l ∈ Finset.Icc 1 M, ((l : ℂ) * a l) * ζ ^ (l - 1)
  have hP'_eq : ∀ ζ : ℂ, ζ ≠ 0 →
      deriv P ζ = ∑ n ∈ Finset.Icc 1 N, (-(n : ℂ) * c n) * ζ⁻¹ ^ (n + 1) := by
    intro ζ hζ
    have hd : HasDerivAt P (∑ n ∈ Finset.Icc 1 N, (-(n : ℂ) * c n) * ζ⁻¹ ^ (n + 1)) ζ := by
      refine HasDerivAt.fun_sum (fun n hn => ?_)
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have h1 : HasDerivAt (fun z : ℂ => z⁻¹) (-(ζ ^ 2)⁻¹) ζ := hasDerivAt_inv hζ
      have h2 := (h1.fun_pow n).const_mul (c n)
      refine h2.congr_deriv ?_
      rw [inv_pow, inv_pow]
      have hpow : ζ ^ (n - 1) * ζ ^ 2 = ζ ^ (n + 1) := by
        rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
      field_simp [hζ]
      linear_combination (n : ℂ) * c n * hpow
    exact hd.deriv
  -- Exact identity for finite truncation `P + HM M`:
  have htrunc : ∀ M : ℕ,
      (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))).re =
      Real.pi * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 * t⁻¹ ^ (2 * n) -
        ∑ l ∈ Finset.Icc 1 M, (l : ℝ) * ‖a l‖ ^ 2 * t ^ (2 * l)) := by
    intro M
    have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
    -- Write `(t e^{iθ}) * (P' + HM')` and `star(P + HM)` as finite Fourier sums over `ℤ`
    set idx : Finset ℤ := (Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)) ∪
      (Finset.range (M + 1)).image (fun l : ℕ => (l : ℤ))
    let coeff : ℤ → ℂ := fun k =>
      if k < 0 then c k.natAbs * (t : ℂ)⁻¹ ^ k.natAbs
      else a k.toNat * (t : ℂ) ^ k.toNat
    have hval_sum : ∀ θ : ℝ,
        P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ∑ k ∈ idx, coeff k * Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) := by
      intro θ
      have hdisj : Disjoint ((Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)))
          ((Finset.range (M + 1)).image (fun l : ℕ => (l : ℤ))) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rcases Finset.mem_image.mp hk1 with ⟨n, hn, rfl⟩
        rcases Finset.mem_image.mp hk2 with ⟨l, _, hnl⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        omega
      dsimp [idx]
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun n₁ _ n₂ _ h => by omega),
        Finset.sum_image (fun l₁ _ l₂ _ h => by omega)]
      congr 1
      · refine Finset.sum_congr rfl (fun n hn => ?_)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        dsimp [coeff]
        rw [if_pos (by omega : -(n : ℤ) < 0)]
        have habs : (-(n : ℤ)).natAbs = n := by omega
        rw [habs, mul_inv, mul_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
        push_cast; ring_nf
      · dsimp [HM]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        dsimp [coeff]
        rw [if_neg (by omega : ¬ (l : ℤ) < 0), mul_pow, ← Complex.exp_nat_mul]
        push_cast; ring_nf
    have hderiv_sum : ∀ θ : ℝ,
        ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
            HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ∑ k ∈ idx, ((k : ℂ) * coeff k) * Complex.exp (((k : ℂ) * (θ : ℂ)) * Complex.I) := by
      intro θ
      set ζ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hζ_ne : ζ ≠ 0 := mul_ne_zero ht_ne (Complex.exp_ne_zero _)
      rw [hP'_eq ζ hζ_ne, mul_add]
      have hdisj : Disjoint ((Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)))
          ((Finset.range (M + 1)).image (fun l : ℕ => (l : ℤ))) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rcases Finset.mem_image.mp hk1 with ⟨n, hn, rfl⟩
        rcases Finset.mem_image.mp hk2 with ⟨l, _, hnl⟩
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        omega
      dsimp [idx]
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun n₁ _ n₂ _ h => by omega),
        Finset.sum_image (fun l₁ _ l₂ _ h => by omega)]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        dsimp [coeff]
        rw [if_pos (by omega : -(n : ℤ) < 0)]
        have habs : (-(n : ℤ)).natAbs = n := by omega
        rw [habs, pow_succ, show ζ * (-(n : ℂ) * c n * (ζ⁻¹ ^ n * ζ⁻¹)) =
          (-(n : ℂ) * c n) * ζ⁻¹ ^ n * (ζ * ζ⁻¹) by ring, mul_inv_cancel₀ hζ_ne, mul_one]
        dsimp [ζ]
        rw [mul_inv, mul_pow, ← Complex.exp_neg, ← Complex.exp_nat_mul]
        push_cast; ring_nf
      · dsimp [HM']
        rw [Finset.mul_sum, Finset.sum_range_succ']
        simp only [Nat.cast_zero, Int.cast_zero, zero_mul, add_zero]
        have hbij : ∑ l ∈ Finset.Icc 1 M, ζ * ((l : ℂ) * a l * ζ ^ (l - 1)) =
            ∑ l ∈ Finset.range M, ζ * (((l + 1 : ℕ) : ℂ) * a (l + 1) * ζ ^ l) := by
          refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
          · intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
          · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_Icc] at hl₁ hl₂; omega
          · intro l hl; rw [Finset.mem_range] at hl
            exact ⟨l + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro l hl; rw [Finset.mem_Icc] at hl; rw [Nat.sub_add_cancel hl.1]
        rw [hbij]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        dsimp [coeff]
        have hnot : ¬ ((l : ℤ) + 1) < 0 := by omega
        rw [if_neg hnot]
        have hpow : ζ * (((l + 1 : ℕ) : ℂ) * a (l + 1) * ζ ^ l) =
            ((l + 1 : ℕ) : ℂ) * a (l + 1) * ζ ^ (l + 1) := by rw [pow_succ]; ring
        rw [hpow]
        dsimp [ζ]
        rw [mul_pow, ← Complex.exp_nat_mul]
        push_cast; ring_nf
    -- Integrate product of Fourier sums via `integral_exp_int_mul_I`
    have hint_eq :
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ((2 * Real.pi : ℝ) : ℂ) * ∑ k ∈ idx, (k : ℂ) * ((‖coeff k‖ ^ 2 : ℝ) : ℂ) := by
      have hintegrand : ∀ θ : ℝ,
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          ∑ k ∈ idx, ∑ j ∈ idx,
            (star (coeff j) * ((k : ℂ) * coeff k)) *
              Complex.exp ((((k - j : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) := fun θ => by
        rw [show ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
          star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) by ring,
          hval_sum θ, hderiv_sum θ, Complex.star_def, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [map_mul, ← Complex.exp_conj]
        have hconj : starRingEnd ℂ (((k : ℂ) * (θ : ℂ)) * Complex.I) = -(((k : ℂ) * (θ : ℂ)) * Complex.I) := by
          simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [hconj]
        have he : Complex.exp (-(((k : ℂ) * (θ : ℂ)) * Complex.I)) *
            Complex.exp (((j : ℂ) * (θ : ℂ)) * Complex.I) =
            Complex.exp ((((j - k : ℤ) : ℂ) * (θ : ℂ)) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc
          starRingEnd ℂ (coeff k) * Complex.exp (-(((k : ℂ) * (θ : ℂ)) * Complex.I)) *
              ((j : ℂ) * coeff j * Complex.exp (((j : ℂ) * (θ : ℂ)) * Complex.I))
              = (starRingEnd ℂ (coeff k) * ((j : ℂ) * coeff j)) *
                  (Complex.exp (-(((k : ℂ) * (θ : ℂ)) * Complex.I)) *
                    Complex.exp (((j : ℂ) * (θ : ℂ)) * Complex.I)) := by ring
          _ = _ := by rw [he]
      simp_rw [hintegrand]
      rw [intervalIntegral.integral_finset_sum (fun k _ =>
        (continuous_finset_sum _ (fun j _ => by fun_prop)).intervalIntegrable _ _)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [intervalIntegral.integral_finset_sum (fun j _ =>
        (by fun_prop : Continuous _).intervalIntegrable _ _)]
      rw [Finset.sum_eq_single k]
      · rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        simp only [sub_self, ↓reduceIte]
        have hcs : star (coeff k) * coeff k = ((‖coeff k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm]; have h1 := Complex.mul_conj (coeff k); rw [Complex.normSq_eq_norm_sq] at h1; exact h1
        calc
          star (coeff k) * ((k : ℂ) * coeff k) * ((2 * Real.pi : ℝ) : ℂ)
              = ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) * (star (coeff k) * coeff k)) := by ring
          _ = ((2 * Real.pi : ℝ) : ℂ) * ((k : ℂ) * ((‖coeff k‖ ^ 2 : ℝ) : ℂ)) := by rw [hcs]
      · intro j _ hjk
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I, if_neg (sub_ne_zero.mpr hjk.symm), mul_zero]
      · intro hk'; exact absurd hk hk'
    rw [hint_eq]
    have hdisj : Disjoint ((Finset.Icc 1 N).image (fun n : ℕ => -(n : ℤ)))
        ((Finset.range (M + 1)).image (fun l : ℕ => (l : ℤ))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rcases Finset.mem_image.mp hk1 with ⟨n, hn, rfl⟩
      rcases Finset.mem_image.mp hk2 with ⟨l, _, hnl⟩
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      omega
    dsimp [idx]
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun n₁ _ n₂ _ h => by omega),
      Finset.sum_image (fun l₁ _ l₂ _ h => by omega)]
    have h1 : ∑ n ∈ Finset.Icc 1 N, (-(n : ℤ) : ℂ) * ((‖coeff (-(n : ℤ))‖ ^ 2 : ℝ) : ℂ) =
        -(((∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 * t⁻¹ ^ (2 * n) : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      dsimp [coeff]
      rw [if_pos (by omega : -(n : ℤ) < 0)]
      have habs : (-(n : ℤ)).natAbs = n := by omega
      rw [habs, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0),
        mul_pow, ← pow_mul, mul_comm n 2]
      push_cast; ring
    have h2 : ∑ l ∈ Finset.range (M + 1), ((l : ℤ) : ℂ) * ((‖coeff (l : ℤ)‖ ^ 2 : ℝ) : ℂ) =
        (((∑ l ∈ Finset.Icc 1 M, (l : ℝ) * ‖a l‖ ^ 2 * t ^ (2 * l) : ℝ)) : ℂ) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, Int.cast_zero, zero_mul, add_zero, Complex.ofReal_sum]
      have hbij : ∑ l ∈ Finset.range M, (((l + 1 : ℕ) : ℤ) : ℂ) * ((‖coeff ((l + 1 : ℕ) : ℤ)‖ ^ 2 : ℝ) : ℂ) =
          ∑ l ∈ Finset.Icc 1 M, ((l : ℂ) * ((‖a l * (t : ℂ) ^ l‖ ^ 2 : ℝ) : ℂ)) := by
        refine Finset.sum_bij (fun l _ => l + 1) ?_ ?_ ?_ ?_
        · intro l hl; rw [Finset.mem_range] at hl; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro l₁ _ l₂ _ h; omega
        · intro l hl; rw [Finset.mem_Icc] at hl
          exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro l _
          dsimp [coeff]
          have hnot : ¬ ((l : ℤ) + 1) < 0 := by omega
          rw [if_neg hnot]
          push_cast; rfl
      rw [hbij]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0),
        mul_pow, ← pow_mul, mul_comm l 2]
      push_cast; ring
    simp only [Int.cast_neg, Int.cast_natCast] at h1 h2 ⊢
    rw [h1, h2]
    simp only [← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  -- Pass `M → ∞` using uniform convergence of Taylor series `HM M → H` and `HM' M → deriv H` on `sphere 0 t`
  set s := (t + 1) / 2
  have hts : t < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hs0 : 0 < s := lt_trans ht0 hts
  have hsum_H : ∀ ζ ∈ Metric.sphere (0 : ℂ) t,
      Tendsto (fun M => HM M ζ) atTop (𝓝 (H ζ)) := by
    intro ζ hζ
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_sphere, dist_zero_right] at hζ; linarith
    have hs_sum := Complex.hasSum_taylorSeries_on_ball hH hζ_ball
    have hterm : ∀ l : ℕ, ((l.factorial : ℂ)⁻¹ • (ζ - 0) ^ l • iteratedDeriv l H 0) = a l * ζ ^ l := by
      intro l
      dsimp [a]
      simp only [sub_zero, smul_eq_mul]
      ring
    exact (hs_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
      (fun M => Finset.sum_congr rfl (fun l _ => hterm l))
  have hsum_H' : ∀ ζ ∈ Metric.sphere (0 : ℂ) t,
      Tendsto (fun M => HM' M ζ) atTop (𝓝 (deriv H ζ)) := by
    intro ζ hζ
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; rw [Metric.mem_sphere, dist_zero_right] at hζ; linarith
    have hs_sum := Complex.hasSum_taylorSeries_on_ball hHan.deriv.differentiableOn hζ_ball
    have hterm : ∀ m : ℕ, ((m.factorial : ℂ)⁻¹ • (ζ - 0) ^ m • iteratedDeriv m (deriv H) 0) =
        ((m + 1 : ℕ) : ℂ) * a (m + 1) * ζ ^ m := by
      intro m
      have h2 : iteratedDeriv m (deriv H) 0 = iteratedDeriv (m + 1) H 0 :=
        congr_fun (iteratedDeriv_succ' (f := H) (n := m)).symm 0
      have hfac_ne : ((m.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
      have hm1_ne : (((m + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      dsimp [a]
      simp only [sub_zero, smul_eq_mul, h2, Nat.factorial_succ]
      push_cast
      field_simp [hfac_ne, hm1_ne]
    have hbij : ∀ M : ℕ, HM' M ζ = ∑ m ∈ Finset.range M, ((m + 1 : ℕ) : ℂ) * a (m + 1) * ζ ^ m := by
      intro M; dsimp [HM']
      refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_Icc] at hl; exact Finset.mem_range.mpr (by omega)
      · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_Icc] at hl₁ hl₂; omega
      · intro m hm; rw [Finset.mem_range] at hm
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l hl; rw [Finset.mem_Icc] at hl; rw [Nat.sub_add_cancel hl.1]
    simp_rw [hbij]
    exact hs_sum.tendsto_sum_nat.congr (fun M => Finset.sum_congr rfl (fun m _ => hterm m))
  -- Uniform bound on `HM M` and `HM' M` on `sphere 0 t` via Cauchy estimates on `ball 0 s`
  have hbound_H : ∃ B : ℝ, ∀ (M : ℕ) (ζ : ℂ), ‖ζ‖ = t → ‖HM M ζ‖ ≤ B ∧ ‖HM' M ζ‖ ≤ B := by
    obtain ⟨B₁, hB₁⟩ := ((isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
      (hH.continuousOn.mono (Metric.closedBall_subset_ball hs1))).isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨B₂, hB₂⟩ := ((isCompact_closedBall (0 : ℂ) s).image_of_continuousOn
      (hHan.deriv.continuousOn.mono (Metric.closedBall_subset_ball hs1))).isBounded.subset_closedBall (0 : ℂ)
    set B₀ := max (max B₁ B₂) 0
    have hB₀_nn : 0 ≤ B₀ := le_max_right _ _
    have hts_ratio : t / s < 1 := (div_lt_one hs0).mpr hts
    have h1m_pos : 0 < 1 - t / s := sub_pos.mpr hts_ratio
    refine ⟨B₀ / (1 - t / s), fun M ζ hζ => ?_⟩
    have ha_le : ∀ l : ℕ, ‖a l‖ ≤ B₀ / s ^ l := by
      intro l
      have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hs0
        (hH.diffContOnCl_ball (Metric.closedBall_subset_ball hs1)) (C := B₀)
        (fun w hw => le_trans (by
          have h := hB₁ ⟨w, Metric.sphere_subset_closedBall hw, rfl⟩
          simpa [Metric.mem_closedBall, dist_zero_right] using h) (le_trans (le_max_left B₁ B₂) (le_max_left (max B₁ B₂) 0)))
      dsimp [a]
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < (l.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos l
      calc
        (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l H 0‖
            ≤ (l.factorial : ℝ)⁻¹ * ((l.factorial : ℝ) * B₀ / s ^ l) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hfac_pos))
        _ = B₀ / s ^ l := by field_simp [ne_of_gt hfac_pos]
    have ha'_le : ∀ l : ℕ, 1 ≤ l → ‖((l : ℂ) * a l)‖ ≤ B₀ / s ^ (l - 1) := by
      intro l hl
      have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (l - 1) hs0
        (hHan.deriv.differentiableOn.diffContOnCl_ball (Metric.closedBall_subset_ball hs1)) (C := B₀)
        (fun w hw => le_trans (by
          have h := hB₂ ⟨w, Metric.sphere_subset_closedBall hw, rfl⟩
          simpa [Metric.mem_closedBall, dist_zero_right] using h) (le_trans (le_max_right B₁ B₂) (le_max_left (max B₁ B₂) 0)))
      have hiter : iteratedDeriv (l - 1) (deriv H) 0 = iteratedDeriv l H 0 := by
        have := iteratedDeriv_succ' (f := H) (n := l - 1)
        rw [← this, Nat.sub_add_cancel hl]
      rw [hiter] at h1
      have hfac_eq : (l : ℂ) * ((l.factorial : ℂ)⁻¹) = ((l - 1).factorial : ℂ)⁻¹ := by
        have hk_eq : l.factorial = l * (l - 1).factorial := by
          conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hl]
        rw [hk_eq]; push_cast
        field_simp [show (l : ℂ) ≠ 0 by exact_mod_cast (by omega : l ≠ 0),
          show (((l - 1).factorial : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero (l - 1)]
      dsimp [a]
      rw [← mul_assoc, hfac_eq, norm_mul, norm_inv, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < ((l - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (l - 1)
      calc
        ((l - 1).factorial : ℝ)⁻¹ * ‖iteratedDeriv l H 0‖
            ≤ ((l - 1).factorial : ℝ)⁻¹ * (((l - 1).factorial : ℝ) * B₀ / s ^ (l - 1)) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hfac_pos))
        _ = B₀ / s ^ (l - 1) := by field_simp [ne_of_gt hfac_pos]
    constructor
    · calc
        ‖HM M ζ‖ ≤ ∑ l ∈ Finset.range (M + 1), ‖a l * ζ ^ l‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.range (M + 1), B₀ * (t / s) ^ l := by
            refine Finset.sum_le_sum (fun l _ => ?_)
            rw [norm_mul, norm_pow, hζ, div_pow]
            calc
              ‖a l‖ * t ^ l ≤ (B₀ / s ^ l) * t ^ l :=
                mul_le_mul_of_nonneg_right (ha_le l) (pow_nonneg (le_of_lt ht0) l)
              _ = B₀ * (t ^ l / s ^ l) := by ring
        _ = B₀ * ∑ l ∈ Finset.range (M + 1), (t / s) ^ l := (Finset.mul_sum _ _ _).symm
        _ ≤ B₀ * (1 - t / s)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hB₀_nn
            rw [geom_sum_eq (ne_of_lt hts_ratio)]
            have h1 : ((t / s) ^ (M + 1) - 1) / (t / s - 1) = (1 - (t / s) ^ (M + 1)) / (1 - t / s) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [h1, inv_eq_one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (div_nonneg (le_of_lt ht0) (le_of_lt hs0)) (M + 1)])
              (le_of_lt h1m_pos)
        _ = B₀ / (1 - t / s) := by ring
    · calc
        ‖HM' M ζ‖ ≤ ∑ l ∈ Finset.Icc 1 M, ‖((l : ℂ) * a l) * ζ ^ (l - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.Icc 1 M, B₀ * (t / s) ^ (l - 1) := by
            refine Finset.sum_le_sum (fun l hl => ?_)
            rw [norm_mul, norm_pow, hζ, div_pow]
            calc
              ‖((l : ℂ) * a l)‖ * t ^ (l - 1) ≤ (B₀ / s ^ (l - 1)) * t ^ (l - 1) :=
                mul_le_mul_of_nonneg_right (ha'_le l (Finset.mem_Icc.mp hl).1) (pow_nonneg (le_of_lt ht0) _)
              _ = B₀ * (t ^ (l - 1) / s ^ (l - 1)) := by ring
        _ = B₀ * ∑ m ∈ Finset.range M, (t / s) ^ m := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
            · intro l hl; rw [Finset.mem_Icc] at hl; exact Finset.mem_range.mpr (by omega)
            · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_Icc] at hl₁ hl₂; omega
            · intro m hm; rw [Finset.mem_range] at hm
              exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
        _ ≤ B₀ * (1 - t / s)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hB₀_nn
            rw [geom_sum_eq (ne_of_lt hts_ratio)]
            have h1 : ((t / s) ^ M - 1) / (t / s - 1) = (1 - (t / s) ^ M) / (1 - t / s) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [h1, inv_eq_one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (div_nonneg (le_of_lt ht0) (le_of_lt hs0)) M])
              (le_of_lt h1m_pos)
        _ = B₀ / (1 - t / s) := by ring
  obtain ⟨B, hB⟩ := hbound_H
  -- Dominated convergence on `[0, 2π]` as `M → ∞`
  have htend_int :
      Tendsto (fun M => ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))
        atTop
        (𝓝 (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
    set MP := ∑ n ∈ Finset.Icc 1 N, ‖c n‖ * t⁻¹ ^ n
    set MP' := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ * t⁻¹ ^ (n + 1)
    have hP_le : ∀ θ : ℝ, ‖P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ MP := fun θ => by
      dsimp [P, MP]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))
      rw [norm_mul, norm_pow, norm_inv, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht0), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hP'_le : ∀ θ : ℝ, ‖deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ MP' := fun θ => by
      have hne : (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast ne_of_gt ht0) (Complex.exp_ne_zero _)
      rw [hP'_eq _ hne]
      dsimp [MP']
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n _ => ?_))
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow, norm_inv, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (t : ℂ) (by simp [abs_of_pos ht0])).1
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => t * (MP + B) * (MP' + B)) ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall (fun M => ?_)
      have hcont : Continuous (fun θ : ℝ =>
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
        have hζc : Continuous (fun θ : ℝ => (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
          continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
        have hζne : ∀ θ : ℝ, (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := fun θ =>
          mul_ne_zero (by exact_mod_cast ne_of_gt ht0) (Complex.exp_ne_zero _)
        have hPc : Continuous (fun θ : ℝ => P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
          continuous_finsetSum _ (fun n _ => continuous_const.mul ((hζc.inv₀ hζne).pow n))
        have hP'c : Continuous (fun θ : ℝ => deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) := by
          have heq : (fun θ : ℝ => deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
              fun θ : ℝ => ∑ n ∈ Finset.Icc 1 N, (-(n : ℂ) * c n) * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ (n + 1) :=
            funext (fun θ => hP'_eq _ (hζne θ))
          rw [heq]
          exact continuous_finsetSum _ (fun n _ => continuous_const.mul ((hζc.inv₀ hζne).pow (n + 1)))
        have hHMc : Continuous (fun θ : ℝ => HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
          continuous_finsetSum _ (fun l _ => continuous_const.mul (hζc.pow l))
        have hHM'c : Continuous (fun θ : ℝ => HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
          continuous_finsetSum _ (fun l _ => continuous_const.mul (hζc.pow (l - 1)))
        exact (hζc.mul (Complex.continuous_conj.comp (hPc.add hHMc))).mul (hP'c.add hHM'c)
      exact hcont.aestronglyMeasurable
    · refine Filter.Eventually.of_forall (fun M => Filter.Eventually.of_forall (fun θ _ => ?_))
      have hnorm : ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [norm_mul, norm_mul, hnorm, norm_star]
      have h1 : ‖P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ MP + B :=
        le_trans (norm_add_le _ _) (add_le_add (hP_le θ) (hB M _ hnorm).1)
      have h2 : ‖deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
          HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ MP' + B :=
        le_trans (norm_add_le _ _) (add_le_add (hP'_le θ) (hB M _ hnorm).2)
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (le_of_lt ht0)) h2 (norm_nonneg _)
        (mul_nonneg (le_of_lt ht0) (add_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) hB_nn))
    · refine Filter.Eventually.of_forall (fun θ _ => ?_)
      set ζ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) t := by
        rw [Metric.mem_sphere, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht0), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_sphere, dist_zero_right] at hζ_sph; linarith
      have hζ_ne : ζ ≠ 0 := mul_ne_zero (by exact_mod_cast ne_of_gt ht0) (Complex.exp_ne_zero _)
      have hdg : deriv g ζ = deriv P ζ + deriv H ζ := by
        have hPd : DifferentiableAt ℂ P ζ := by
          dsimp [P]
          exact DifferentiableAt.fun_sum (fun n _ =>
            (((differentiableAt_id (𝕜 := ℂ) (x := ζ)).inv hζ_ne).pow n).const_mul (c n))
        have hHd : DifferentiableAt ℂ H ζ := hH.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_ball)
        exact deriv_add hPd hHd
      rw [hdg]
      exact (tendsto_const_nhds.mul
        ((Complex.continuous_conj.tendsto _).comp (tendsto_const_nhds.add (hsum_H ζ hζ_sph)))).mul
        (tendsto_const_nhds.add (hsum_H' ζ hζ_sph))
  have htend_re :
      Tendsto (fun M => (-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            (deriv P ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
              HM' M ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))).re)
        atTop
        (𝓝 ((-(1 / 2 : ℝ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            star (g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
            deriv g ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))).re)) :=
    (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.mul htend_int)
  refine le_of_tendsto htend_re (Filter.Eventually.of_forall (fun M => ?_))
  rw [htrunc M]
  have hsum_nn : 0 ≤ ∑ l ∈ Finset.Icc 1 M, (l : ℝ) * ‖a l‖ ^ 2 * t ^ (2 * l) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith [Real.pi_pos]

/-- Faber-type polynomial `p_n(W)` of degree `n` in `(W - ξ)⁻¹`, equal to the `(n-1)`-st Taylor
    coefficient of `u ↦ φ'(u) / (W - φ(u))` at `u = 0`. -/
private def faberPoly (φ : ℂ → ℂ) (ξ : ℂ) (n : ℕ) (W : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 n,
    (((n - 1).factorial : ℂ)⁻¹ *
      iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0) * (W - ξ)⁻¹ ^ m

private lemma faberPoly_eq_taylor_coeff {φ : ℂ → ℂ} {ξ : ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = ξ)
    {W : ℂ} (hW : W ≠ ξ) {n : ℕ} (hn : 1 ≤ n) :
    faberPoly φ ξ n W =
      (((n - 1).factorial : ℂ)⁻¹) * iteratedDeriv (n - 1) (fun u => deriv φ u / (W - φ u)) 0 := by
  have hW_pos : 0 < ‖W - ξ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hW)
  have hφ_an : AnalyticAt ℂ φ 0 := (hφ_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self zero_lt_one)
  -- For `u` near `0`, `φ'(u)/(W - φ(u)) = ∑_{m=1}^n φ'(u) (φ(u)-ξ)^{m-1} / (W-ξ)^m + (φ(u)-ξ)^n * R(u)`
  -- and `(φ(u) - ξ)^n` has a zero of order `≥ n` at `0`, so its `(n-1)`-st derivative at `0` vanishes!
  have hdecomp : ∀ᶠ u in 𝓝 (0 : ℂ),
      deriv φ u / (W - φ u) =
        (∑ m ∈ Finset.Icc 1 n, (deriv φ u * (φ u - ξ) ^ (m - 1)) * (W - ξ)⁻¹ ^ m) +
        (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u))) := by
    have hev_ne : ∀ᶠ u in 𝓝 (0 : ℂ), W - φ u ≠ 0 := by
      have hc : ContinuousAt (fun u => W - φ u) 0 := continuousAt_const.sub hφ_an.continuousAt
      exact hc.eventually_ne (by rw [hφ0]; exact sub_ne_zero.mpr hW)
    filter_upwards [hev_ne] with u hu
    set q : ℂ := (φ u - ξ) / (W - ξ)
    have hW_ne : W - ξ ≠ 0 := sub_ne_zero.mpr hW
    have h1mq : 1 - q = (W - φ u) / (W - ξ) := by
      dsimp [q]; field_simp [hW_ne]; ring
    have h1mq_ne : 1 - q ≠ 0 := by rw [h1mq]; exact div_ne_zero hu hW_ne
    have hgeom : (1 - q)⁻¹ = (∑ m ∈ Finset.range n, q ^ m) + q ^ n * (1 - q)⁻¹ := by
      have h1 := geom_sum_mul q n
      have h2 : (1 - q) * ((∑ m ∈ Finset.range n, q ^ m) + q ^ n * (1 - q)⁻¹) = 1 := by
        rw [mul_add, show (1 - q) * (q ^ n * (1 - q)⁻¹) = q ^ n * ((1 - q) * (1 - q)⁻¹) by ring,
          mul_inv_cancel₀ h1mq_ne, mul_one]
        linear_combination -h1
      exact (eq_inv_of_mul_eq_one_right h2).symm
    have hsum_shift : ∑ m ∈ Finset.Icc 1 n, (deriv φ u * (φ u - ξ) ^ (m - 1)) * (W - ξ)⁻¹ ^ m =
        (deriv φ u / (W - ξ)) * ∑ m ∈ Finset.range n, q ^ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
      · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm; rw [Finset.mem_Icc] at hm
        dsimp [q]
        rw [div_pow, inv_pow]
        have hpow : (W - ξ) ^ m = (W - ξ) * (W - ξ) ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          ring
        rw [hpow]
        field_simp [hW_ne]
    rw [hsum_shift]
    have hrem : (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u))) =
        (deriv φ u / (W - ξ)) * (q ^ n * (1 - q)⁻¹) := by
      dsimp [q]; rw [h1mq, div_pow, inv_div]; field_simp [hW_ne, hu]
    rw [hrem, ← mul_add, ← hgeom, h1mq, inv_div]
    field_simp [hW_ne, hu]
  have hiter_eq : iteratedDeriv (n - 1) (fun u => deriv φ u / (W - φ u)) 0 =
      iteratedDeriv (n - 1)
        (fun u => (∑ m ∈ Finset.Icc 1 n, (deriv φ u * (φ u - ξ) ^ (m - 1)) * (W - ξ)⁻¹ ^ m) +
          (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u)))) 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq (n - 1) hdecomp
  -- Remainder has a zero of order `≥ n` at `0`, so its `(n-1)`-st iterated derivative at `0` is `0`!
  have hrem_zero : iteratedDeriv (n - 1)
      (fun u => (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u)))) 0 = 0 := by
    have hrem_an : AnalyticAt ℂ (fun u => deriv φ u / ((W - ξ) ^ n * (W - φ u))) 0 :=
      hφ_an.deriv.div ((analyticAt_const).mul (analyticAt_const.sub hφ_an))
        (mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hW)) (by rw [hφ0]; exact sub_ne_zero.mpr hW))
    have hφsub_an : AnalyticAt ℂ (fun u => φ u - ξ) 0 := hφ_an.sub analyticAt_const
    have hfactor : ∀ᶠ u in 𝓝 (0 : ℂ),
        (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u))) =
          u ^ n * ((dslope (fun z => φ z - ξ) 0 u) ^ n *
            (deriv φ u / ((W - ξ) ^ n * (W - φ u)))) := by
      refine Filter.Eventually.of_forall (fun u => ?_)
      have h1 : φ u - ξ = u * dslope (fun z => φ z - ξ) 0 u := by
        by_cases hu : u = 0
        · simp [hu, hφ0]
        · simp [dslope_of_ne _ hu, slope_def_field, hφ0, mul_div_cancel₀ _ hu]
      conv_lhs => rw [h1, mul_pow]
      ring
    rw [Filter.EventuallyEq.iteratedDeriv_eq (n - 1) hfactor]
    have hdslope_an : AnalyticAt ℂ (dslope (fun z => φ z - ξ) 0) 0 :=
      ((Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr
        (hφ_diff.sub (differentiableOn_const ξ))).analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
    have hg_an : AnalyticAt ℂ (fun u => (dslope (fun z => φ z - ξ) 0 u) ^ n *
        (deriv φ u / ((W - ξ) ^ n * (W - φ u)))) 0 :=
      (hdslope_an.pow n).mul hrem_an
    -- `iteratedDeriv k (fun u => u ^ n * g u) 0 = 0` for all `k < n` by Leibniz rule!
    have hleib : ∀ (k : ℕ) (g : ℂ → ℂ), k < n → AnalyticAt ℂ g 0 →
        iteratedDeriv k (fun u : ℂ => u ^ n * g u) 0 = 0 := by
      intro k g hkn hg
      have h1 := iteratedDeriv_fun_mul (f := fun u : ℂ => u ^ n) (g := g) (n := k) (x := 0)
        (contDiffAt_id.pow n) (hg.contDiffAt.of_le le_top)
      rw [h1]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjn : j < n := lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hj) hkn
      have hpow0 : iteratedDeriv j (fun u : ℂ => u ^ n) 0 = 0 := by
        rw [iteratedDeriv_pow, zero_pow (by omega), mul_zero]
      simp [hpow0]
    exact hleib (n - 1) _ (by omega) hg_an
  have hsum_an : ∀ m ∈ Finset.Icc 1 n,
      AnalyticAt ℂ (fun u => (deriv φ u * (φ u - ξ) ^ (m - 1)) * (W - ξ)⁻¹ ^ m) 0 :=
    fun m _ => (hφ_an.deriv.mul ((hφ_an.sub analyticAt_const).pow (m - 1))).mul analyticAt_const
  have hrem_full_an : AnalyticAt ℂ (fun u => (φ u - ξ) ^ n * (deriv φ u / ((W - ξ) ^ n * (W - φ u)))) 0 :=
    ((hφ_an.sub analyticAt_const).pow n).mul
      (hφ_an.deriv.div (analyticAt_const.mul (analyticAt_const.sub hφ_an))
        (mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hW)) (by rw [hφ0]; exact sub_ne_zero.mpr hW)))
  rw [hiter_eq,
    iteratedDeriv_fun_add
      (ContDiffAt.sum (fun m hm => (hsum_an m hm).contDiffAt.of_le le_top))
      (hrem_full_an.contDiffAt.of_le le_top),
    hrem_zero, add_zero,
    iteratedDeriv_fun_sum (fun m hm => (hsum_an m hm).contDiffAt.of_le le_top)]
  dsimp [faberPoly]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [iteratedDeriv_mul_const_field]
  ring

private lemma faberPoly_laurent_holomorphic {φ : ℂ → ℂ} {ξ : ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ_inj : InjOn φ (Metric.ball 0 1))
    (hφ0 : φ 0 = ξ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 1) ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ ≠ 0 → faberPoly φ ξ n (φ ζ) = ζ⁻¹ ^ n + h ζ := by
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball 0 1) := hφ_diff.analyticOnNhd Metric.isOpen_ball
  have hφ'_ne0 : deriv φ 0 ≠ 0 :=
    deriv_ne_zero_of_injOn Metric.isOpen_ball hφ_diff hφ_inj 0 (Metric.mem_ball_self zero_lt_one)
  -- For `ζ ∈ ball 0 1 \ {0}`, `faberPoly φ ξ n (φ ζ) - ζ⁻¹ ^ n` is holomorphic on `ball 0 1 \ {0}`
  let q : ℂ → ℂ := fun ζ => faberPoly φ ξ n (φ ζ) - ζ⁻¹ ^ n
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1 \ {0}) := by
    intro ζ hζ
    have hζ_ne : ζ ≠ 0 := hζ.2
    have hφ_ne : φ ζ - ξ ≠ 0 := by
      intro h0
      have := hφ_inj hζ.1 (Metric.mem_ball_self zero_lt_one) ((sub_eq_zero.mp h0).trans hφ0.symm)
      exact hζ_ne this
    have hfp_d : DifferentiableAt ℂ (fun z => faberPoly φ ξ n (φ z)) ζ := by
      dsimp [faberPoly]
      exact DifferentiableAt.fun_sum (fun m _ =>
        (((((hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ.1)).sub
          (differentiableAt_const ξ)).inv hφ_ne).pow m).const_mul _))
    exact (hfp_d.sub ((differentiableAt_id.inv hζ_ne).pow n)).differentiableWithinAt
  -- Show `q` is bounded near `0` via the smooth kernel `H(ζ, u) = φ'(u)/(φ(ζ)-φ(u)) - 1/(ζ-u)`
  -- on a small polydisc `B(0, r) × B(0, 2 r)`, hence has a removable singularity at `0`!
  have hq_bdd : ∃ δ > 0, ∃ M : ℝ, ∀ ζ ∈ Metric.ball (0 : ℂ) δ, ζ ≠ 0 → ‖q ζ‖ ≤ M := by
    have hcφ' : ContinuousAt (deriv φ) 0 := (hφ_an 0 (Metric.mem_ball_self zero_lt_one)).deriv.continuousAt
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcφ' (‖deriv φ 0‖ / 2) (half_pos (norm_pos_iff.mpr hφ'_ne0))
    set r : ℝ := min (δ₁ / 3) (1 / 4)
    have hr_pos : 0 < r := lt_min (by linarith) (by norm_num)
    have h2r_lt1 : 2 * r < 1 := by
      have : r ≤ 1 / 4 := min_le_right _ _
      linarith
    have h2r_lt_δ₁ : 2 * r < δ₁ := by
      have : r ≤ δ₁ / 3 := min_le_left _ _
      linarith
    obtain ⟨B₂, hB₂⟩ := ((isCompact_closedBall (0 : ℂ) (2 * r)).image_of_continuousOn
      (hφ_an.deriv.deriv.continuousOn.mono (Metric.closedBall_subset_ball h2r_lt1))).isBounded.subset_closedBall (0 : ℂ)
    set B := max B₂ 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hφ'_lb : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * r), ‖deriv φ w - deriv φ 0‖ ≤ ‖deriv φ 0‖ / 2 := by
      intro w hw
      have hw1 : dist w 0 < δ₁ := lt_of_le_of_lt (Metric.mem_closedBall.mp hw) h2r_lt_δ₁
      exact le_of_lt (by simpa [dist_eq_norm] using hball₁ hw1)
    have hφ''_ub : ∀ w ∈ Metric.closedBall (0 : ℂ) (2 * r), ‖deriv (deriv φ) w‖ ≤ B := fun w hw =>
      le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hB₂ ⟨w, hw, rfl⟩) (le_max_left _ _)
    refine ⟨r, hr_pos, (2 * B / ‖deriv φ 0‖) / (3 * r / 2) ^ (n - 1), ?_⟩
    intro ζ hζ_r hζ_ne
    have hζ_norm : ‖ζ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hζ_r
    have hζ_ball1 : ζ ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; linarith
    -- Kernel `G(u) = φ'(u)/(φ(ζ) - φ(u)) - 1/(ζ - u)` extended across `u = ζ`
    let G0 : ℂ → ℂ := fun u => deriv φ u / (φ ζ - φ u) - (ζ - u)⁻¹
    have hG0_bound : ∀ u ∈ Metric.closedBall (0 : ℂ) (3 * r / 2), u ≠ ζ →
        ‖G0 u‖ ≤ 2 * B / ‖deriv φ 0‖ := by
      intro u hu hu_ne
      have hu_norm : ‖u‖ ≤ 3 * r / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hseg_cb : ∀ t ∈ Set.Icc (0 : ℝ) 1, u + (t : ℂ) * (ζ - u) ∈ Metric.closedBall (0 : ℂ) (2 * r) := by
        intro t ht
        rw [Metric.mem_closedBall, dist_zero_right]
        have hconv : u + (t : ℂ) * (ζ - u) = ((1 - t : ℝ) : ℂ) * u + (t : ℂ) * ζ := by push_cast; ring
        rw [hconv]
        calc
          ‖((1 - t : ℝ) : ℂ) * u + (t : ℂ) * ζ‖
              ≤ ‖((1 - t : ℝ) : ℂ) * u‖ + ‖(t : ℂ) * ζ‖ := norm_add_le _ _
          _ = (1 - t) * ‖u‖ + t * ‖ζ‖ := by
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1]
          _ ≤ (1 - t) * (2 * r) + t * (2 * r) := by nlinarith [ht.1, ht.2, hζ_norm, hu_norm]
          _ = 2 * r := by ring
      have hftc_φ : φ ζ - φ u = (ζ - u) * ∫ t in (0 : ℝ)..1, deriv φ (u + (t : ℂ) * (ζ - u)) := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => φ (u + (s : ℂ) * (ζ - u)))
              (deriv φ (u + (t : ℂ) * (ζ - u)) * (ζ - u)) t := by
          intro t ht
          rw [Set.uIcc_of_le zero_le_one] at ht
          have hmem : u + (t : ℂ) * (ζ - u) ∈ Metric.ball (0 : ℂ) 1 :=
            Metric.closedBall_subset_ball h2r_lt1 (hseg_cb t ht)
          have hlin : HasDerivAt (fun s : ℝ => u + (s : ℂ) * (ζ - u)) (ζ - u) t := by
            simpa [one_mul] using ((hasDerivAt_id t).ofReal_comp.mul_const (ζ - u)).const_add u
          have hf := (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt.complexToReal_fderiv
          have hc := hf.comp_hasDerivAt t hlin
          refine hc.congr_deriv ?_
          simp [smul_eq_mul]
        have hcont : ContinuousOn (fun t : ℝ => deriv φ (u + (t : ℂ) * (ζ - u)) * (ζ - u)) (Set.uIcc 0 1) := by
          rw [Set.uIcc_of_le zero_le_one]
          exact ((hφ_an.deriv.continuousOn.comp
            (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
            (fun t ht => Metric.closedBall_subset_ball h2r_lt1 (hseg_cb t ht))).mul continuousOn_const)
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
        simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul, add_zero] at h1
        rw [← h1, intervalIntegral.integral_mul_const, mul_comm]
      -- Lower bound `‖∫_0^1 φ'(u + t(ζ-u)) dt‖ ≥ ‖φ' 0‖ / 2`
      set I₁ : ℂ := ∫ t in (0 : ℝ)..1, deriv φ (u + (t : ℂ) * (ζ - u))
      have hI₁_lb : ‖deriv φ 0‖ / 2 ≤ ‖I₁‖ := by
        have hdiff_le : ‖I₁ - deriv φ 0‖ ≤ ‖deriv φ 0‖ / 2 := by
          have hsub : I₁ - deriv φ 0 = ∫ t in (0 : ℝ)..1, (deriv φ (u + (t : ℂ) * (ζ - u)) - deriv φ 0) := by
            have hci : IntervalIntegrable (fun t : ℝ => deriv φ (u + (t : ℂ) * (ζ - u))) volume 0 1 :=
              ContinuousOn.intervalIntegrable (by
                rw [Set.uIcc_of_le zero_le_one]
                exact hφ_an.deriv.continuousOn.comp
                  (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
                  (fun t ht => Metric.closedBall_subset_ball h2r_lt1 (hseg_cb t ht)))
            rw [intervalIntegral.integral_sub hci intervalIntegrable_const, intervalIntegral.integral_const]
            simp [I₁]
          rw [hsub]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
            (C := ‖deriv φ 0‖ / 2) (fun t ht => by
              rw [Set.uIoc_of_le zero_le_one] at ht
              exact hφ'_lb _ (hseg_cb t ⟨le_of_lt ht.1, ht.2⟩))
          simpa using h1
        have htri := norm_sub_norm_le (deriv φ 0) I₁
        rw [norm_sub_rev] at htri
        linarith
      -- Upper bound `‖I₁ - deriv φ u‖ ≤ B * ‖ζ - u‖`
      have hI₁_diff : ‖I₁ - deriv φ u‖ ≤ B * ‖ζ - u‖ := by
        have hsub : I₁ - deriv φ u = ∫ t in (0 : ℝ)..1, (deriv φ (u + (t : ℂ) * (ζ - u)) - deriv φ u) := by
          have hci : IntervalIntegrable (fun t : ℝ => deriv φ (u + (t : ℂ) * (ζ - u))) volume 0 1 :=
            ContinuousOn.intervalIntegrable (by
              rw [Set.uIcc_of_le zero_le_one]
              exact hφ_an.deriv.continuousOn.comp
                (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
                (fun t ht => Metric.closedBall_subset_ball h2r_lt1 (hseg_cb t ht)))
          rw [intervalIntegral.integral_sub hci intervalIntegrable_const, intervalIntegral.integral_const]
          simp [I₁]
        rw [hsub]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
          (C := B * ‖ζ - u‖) (fun t ht => by
            rw [Set.uIoc_of_le zero_le_one] at ht
            have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) (2 * r)) := convex_closedBall _ _
            have hlip := hconv.norm_image_sub_le_of_norm_fderiv_le (f := deriv φ) (C := B)
              (fun w hw => (hφ_an.deriv w (Metric.closedBall_subset_ball h2r_lt1 hw)).differentiableAt.restrictScalars ℝ)
              (fun w hw => by
                have hfd := (hφ_an.deriv w (Metric.closedBall_subset_ball h2r_lt1 hw)).differentiableAt.hasDerivAt.complexToReal_fderiv
                rw [hfd.fderiv]
                have hnorm : ‖(deriv (deriv φ) w) • (1 : ℂ →L[ℝ] ℂ)‖ ≤ ‖deriv (deriv φ) w‖ := by
                  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v => ?_)
                  simp [smul_eq_mul, norm_mul]
                exact le_trans hnorm (hφ''_ub w hw))
              (hseg_cb 0 ⟨le_rfl, zero_le_one⟩ |> fun h => by simpa using h)
              (hseg_cb t ⟨le_of_lt ht.1, ht.2⟩)
            have hdist : ‖u + (t : ℂ) * (ζ - u) - u‖ ≤ ‖ζ - u‖ := by
              rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
              nlinarith [ht.2, norm_nonneg (ζ - u)]
            exact le_trans hlip (mul_le_mul_of_nonneg_left hdist hB_nn))
        simpa using h1
      have hI₁_ne : I₁ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hφ'_ne0)) hI₁_lb)
      have hζu_ne : ζ - u ≠ 0 := sub_ne_zero.mpr hu_ne.symm
      have hG0_eq : G0 u = (deriv φ u - I₁) / ((ζ - u) * I₁) := by
        dsimp [G0]
        rw [hftc_φ]
        field_simp [hζu_ne, hI₁_ne]
      rw [hG0_eq, norm_div, norm_mul, norm_sub_rev]
      have hden_lb : (‖deriv φ 0‖ / 2) * ‖ζ - u‖ ≤ ‖ζ - u‖ * ‖I₁‖ := by
        rw [mul_comm ‖ζ - u‖]; exact mul_le_mul_of_nonneg_right hI₁_lb (norm_nonneg _)
      have hden_pos : 0 < (‖deriv φ 0‖ / 2) * ‖ζ - u‖ :=
        mul_pos (half_pos (norm_pos_iff.mpr hφ'_ne0)) (norm_pos_iff.mpr hζu_ne)
      calc
        ‖I₁ - deriv φ u‖ / (‖ζ - u‖ * ‖I₁‖)
            ≤ (B * ‖ζ - u‖) / ((‖deriv φ 0‖ / 2) * ‖ζ - u‖) :=
              div_le_div₀ (mul_nonneg hB_nn (norm_nonneg _)) hI₁_diff hden_pos hden_lb
        _ = 2 * B / ‖deriv φ 0‖ := by
              field_simp [ne_of_gt (norm_pos_iff.mpr hφ'_ne0), ne_of_gt (norm_pos_iff.mpr hζu_ne)]
    -- Extend `G0` across `ζ` to a holomorphic function `G` on `ball 0 (3 * r / 2)`
    have hG0_diff : DifferentiableOn ℂ G0 (Metric.ball 0 (3 * r / 2) \ {ζ}) := by
      intro u hu
      have hu_1 : u ∈ Metric.ball (0 : ℂ) 1 := by
        have hu1 := hu.1
        rw [Metric.mem_ball, dist_zero_right] at hu1 ⊢; linarith
      have hφ_ne : φ ζ - φ u ≠ 0 := fun h0 => hu.2 (hφ_inj hu_1 hζ_ball1 (sub_eq_zero.mp h0).symm)
      have hζu_ne : ζ - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu.2)
      exact (((hφ_an.deriv u hu_1).differentiableAt.div
        ((differentiableAt_const (φ ζ)).sub (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu_1))) hφ_ne).sub
        (((differentiableAt_const ζ).sub differentiableAt_id).inv hζu_ne)).differentiableWithinAt
    have hG0_lo : (fun u => G0 u - G0 ζ) =o[𝓝[≠] ζ] fun u : ℂ => (u - ζ)⁻¹ := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      set C0 := 2 * B / ‖deriv φ 0‖ + ‖G0 ζ‖ + 1
      have hC0 : 0 < C0 := by dsimp [C0]; positivity
      set ρ_loc := min (r / 4) (c / C0)
      have hρ_pos : 0 < ρ_loc := lt_min (by linarith) (div_pos hc hC0)
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ζ hρ_pos)) ?_
      rintro u ⟨hu_ne, hu_ball⟩
      have hu_cb : u ∈ Metric.closedBall (0 : ℂ) (3 * r / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖u - ζ‖ < r / 4 := by
          have := Metric.ball_subset_ball (min_le_left _ _) hu_ball
          simpa [Metric.mem_ball, dist_eq_norm] using this
        have := norm_sub_norm_le u ζ; linarith
      have hu_c : ‖u - ζ‖ < c / C0 := by
        have := Metric.ball_subset_ball (min_le_right _ _) hu_ball
        simpa [Metric.mem_ball, dist_eq_norm] using this
      have hle : ‖G0 u - G0 ζ‖ ≤ C0 := by
        have h1 := hG0_bound u hu_cb hu_ne
        have h2 := norm_sub_le (G0 u) (G0 ζ)
        dsimp [C0]; linarith
      rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne))]
      have h1 := (lt_div_iff₀ hC0).mp hu_c
      nlinarith [norm_nonneg (u - ζ)]
    let G : ℂ → ℂ := Function.update G0 ζ (limUnder (𝓝[≠] ζ) G0)
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 (3 * r / 2)) := by
      have hζ_mem : ζ ∈ Metric.ball (0 : ℂ) (3 * r / 2) := by
        rw [Metric.mem_ball, dist_zero_right]; linarith
      have h1 := Complex.differentiableOn_update_limUnder_insert_of_isLittleO
        (s := Metric.ball 0 (3 * r / 2) \ {ζ}) (c := ζ)
        (by
          rw [mem_nhdsWithin]
          exact ⟨Metric.ball 0 (3 * r / 2), Metric.isOpen_ball, hζ_mem, fun x hx => ⟨hx.1, hx.2⟩⟩)
        hG0_diff hG0_lo
      rwa [Set.insert_diff_self_of_mem hζ_mem] at h1
    -- `G` agrees with `G0` near `0`, so `iteratedDeriv (n-1) G 0 / (n-1)! = q ζ`!
    have hG_iter : (((n - 1).factorial : ℂ)⁻¹) * iteratedDeriv (n - 1) G 0 = q ζ := by
      have hev : G =ᶠ[𝓝 (0 : ℂ)] G0 := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (norm_pos_iff.mpr hζ_ne)) (fun u hu => ?_)
        have hu_ne : u ≠ ζ := by
          intro h0; subst h0
          have := Metric.mem_ball.mp hu; rw [dist_zero_right] at this; exact lt_irrefl _ this
        exact Function.update_of_ne hu_ne _ _
      rw [Filter.EventuallyEq.iteratedDeriv_eq (n - 1) hev]
      have hφζ_ne : φ ζ ≠ ξ := fun h0 => hζ_ne (hφ_inj hζ_ball1 (Metric.mem_ball_self zero_lt_one) (h0.trans hφ0.symm))
      have h1_an : AnalyticAt ℂ (fun u => deriv φ u / (φ ζ - φ u)) 0 :=
        (hφ_an.deriv 0 (Metric.mem_ball_self zero_lt_one)).div
          (analyticAt_const.sub (hφ_an 0 (Metric.mem_ball_self zero_lt_one)))
          (by rw [hφ0]; exact sub_ne_zero.mpr hφζ_ne)
      have h2_an : AnalyticAt ℂ (fun u => (ζ - u)⁻¹) 0 :=
        (analyticAt_const.sub analyticAt_id).inv (by simpa using hζ_ne)
      have hinv_iter : ∀ k : ℕ, iteratedDeriv k (fun u : ℂ => (ζ - u)⁻¹) 0 =
          (k.factorial : ℂ) * ζ⁻¹ ^ (k + 1) := by
        intro k
        have hall : ∀ m : ℕ, ∀ u : ℂ, u ≠ ζ →
            iteratedDeriv m (fun w : ℂ => (ζ - w)⁻¹) u = (m.factorial : ℂ) * (ζ - u)⁻¹ ^ (m + 1) := by
          intro m
          induction m with
          | zero => intro u _; simp
          | succ m ih =>
            intro u hu
            rw [iteratedDeriv_succ]
            have hev_m : iteratedDeriv m (fun w : ℂ => (ζ - w)⁻¹) =ᶠ[𝓝 u]
                fun w => (m.factorial : ℂ) * (ζ - w)⁻¹ ^ (m + 1) := by
              refine Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hu) (fun w hw => ih w hw)
            rw [hev_m.deriv_eq]
            have hne : ζ - u ≠ 0 := sub_ne_zero.mpr hu.symm
            have hd1 : HasDerivAt (fun w : ℂ => ζ - w) (-1) u := (hasDerivAt_id u).const_sub ζ
            have hd2 : HasDerivAt (fun w : ℂ => (ζ - w)⁻¹) ((ζ - u) ^ 2)⁻¹ u := by
              have h := hd1.fun_inv hne
              refine h.congr_deriv ?_; ring
            have hd3 := (hd2.fun_pow (m + 1)).const_mul (m.factorial : ℂ)
            rw [hd3.deriv, Nat.factorial_succ]
            push_cast
            rw [pow_succ, pow_succ, inv_pow, inv_pow]
            field_simp [hne]
            ring
        simpa using hall k 0 hζ_ne.symm
      rw [show G0 = fun u => deriv φ u / (φ ζ - φ u) - (ζ - u)⁻¹ from rfl,
        iteratedDeriv_fun_sub (h1_an.contDiffAt.of_le le_top) (h2_an.contDiffAt.of_le le_top),
        mul_sub, ← faberPoly_eq_taylor_coeff hφ_diff hφ0 hφζ_ne hn, hinv_iter (n - 1),
        Nat.sub_add_cancel hn]
      have hfac_ne : (((n - 1).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - 1)
      dsimp [q]
      field_simp [hfac_ne]
    -- Apply Cauchy derivative bound to `G` on `sphere 0 (3 * r / 2)`!
    -- Shrink to `r' < 3 * r / 2` and let `r' ↑ 3 * r / 2` since `G` is `DifferentiableOn` on `ball 0 (3 * r / 2)`
    have hbound_r' : ∀ r' : ℝ, r < r' → r' < 3 * r / 2 →
        ‖q ζ‖ ≤ (2 * B / ‖deriv φ 0‖) / r' ^ (n - 1) := by
      intro r' hr_lt hr'_lt
      have hr'_pos : 0 < r' := lt_trans hr_pos hr_lt
      have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n - 1) hr'_pos
        (hG_diff.diffContOnCl_ball (Metric.closedBall_subset_ball hr'_lt)) (C := 2 * B / ‖deriv φ 0‖)
        (fun w hw => by
          have hw_ne : w ≠ ζ := by
            intro h0; subst h0
            have hw' : ‖w‖ = r' := by simpa [Metric.mem_sphere, dist_zero_right] using hw
            linarith
          have hw_cb : w ∈ Metric.closedBall (0 : ℂ) (3 * r / 2) := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hw' : ‖w‖ = r' := by simpa [Metric.mem_sphere, dist_zero_right] using hw
            linarith
          have hGw : G w = G0 w := Function.update_of_ne hw_ne _ _
          rw [hGw]
          exact hG0_bound w hw_cb hw_ne)
      rw [← hG_iter, norm_mul, norm_inv, Complex.norm_natCast]
      have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
      calc
        ((n - 1).factorial : ℝ)⁻¹ * ‖iteratedDeriv (n - 1) G 0‖
            ≤ ((n - 1).factorial : ℝ)⁻¹ * (((n - 1).factorial : ℝ) * (2 * B / ‖deriv φ 0‖) / r' ^ (n - 1)) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hfac_pos))
        _ = (2 * B / ‖deriv φ 0‖) / r' ^ (n - 1) := by field_simp [ne_of_gt hfac_pos]
    have htend : Tendsto (fun r' : ℝ => (2 * B / ‖deriv φ 0‖) / r' ^ (n - 1))
        (𝓝[<] (3 * r / 2)) (𝓝 ((2 * B / ‖deriv φ 0‖) / (3 * r / 2) ^ (n - 1))) := by
      have hc : ContinuousAt (fun r' : ℝ => (2 * B / ‖deriv φ 0‖) / r' ^ (n - 1)) (3 * r / 2) :=
        continuousAt_const.div (continuousAt_id.pow (n - 1)) (pow_ne_zero _ (by linarith))
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by linarith : r < 3 * r / 2))
      (fun r' hr' => hbound_r' r' hr'.1 hr'.2))
  -- Cleanly remove singularity at `0` using boundedness!
  obtain ⟨δ, hδ_pos, M, hM⟩ := hq_bdd
  have hlittleO : (fun z => q z - q 0) =o[𝓝[≠] (0 : ℂ)] fun z : ℂ => (z - 0)⁻¹ := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set C0 := max M 0 + ‖q 0‖ + 1
    have hC0 : 0 < C0 := by dsimp [C0]; linarith [le_max_right M 0, norm_nonneg (q 0)]
    have hrad : 0 < min δ (c / C0) := lt_min hδ_pos (div_pos hc hC0)
    refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hrad)) ?_
    rintro z ⟨hz_ne, hz_ball⟩
    have hz_δ : z ∈ Metric.ball (0 : ℂ) δ := Metric.ball_subset_ball (min_le_left _ _) hz_ball
    have hz_c : ‖z‖ < c / C0 := by
      have := Metric.ball_subset_ball (min_le_right _ _) hz_ball
      simpa [Metric.mem_ball, dist_zero_right] using this
    have hqz : ‖q z - q 0‖ ≤ C0 := by
      have h1 : ‖q z‖ ≤ max M 0 := le_trans (hM z hz_δ hz_ne) (le_max_left M 0)
      have h2 := norm_sub_le (q z) (q 0)
      dsimp [C0]; linarith
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    rw [sub_zero, norm_inv]
    have h1 : ‖z‖ * C0 < c := (lt_div_iff₀ hC0).mp hz_c
    rw [← div_eq_mul_inv, le_div_iff₀ hz_pos]
    nlinarith
  let h : ℂ → ℂ := Function.update q 0 (limUnder (𝓝[≠] (0 : ℂ)) q)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) := by
    have h1 := Complex.differentiableOn_update_limUnder_insert_of_isLittleO
      (s := Metric.ball (0 : ℂ) 1 \ {0}) (c := (0 : ℂ))
      (by
        rw [mem_nhdsWithin]
        exact ⟨Metric.ball 0 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, fun x hx => ⟨hx.1, hx.2⟩⟩)
      hq_diff hlittleO
    have heq : insert (0 : ℂ) (Metric.ball 0 1 \ {0}) = Metric.ball 0 1 :=
      Set.insert_diff_self_of_mem (Metric.mem_ball_self zero_lt_one)
    rwa [heq] at h1
  refine ⟨h, hh_diff, fun ζ _ hζ => ?_⟩
  have hhζ : h ζ = q ζ := Function.update_of_ne hζ _ _
  rw [hhζ]; dsimp [q]; ring

/-- **Mixed Grunsky Inequality (Lemma 2.1 interior form):**
    Given disjoint open sets `Ω, Ω* ⊆ ℂ`, injective holomorphic `φ : 𝔻 → Ω` (`φ 0 = ξ`), and
    injective holomorphic `g : 𝔻 → ℂ` with `g 0 = 0`, `g' 0 ≠ 0` such that `ψ(v) = ξ + (g v)⁻¹`
    maps `𝔻 \ {0}` into `Ω*`, for every `z ∈ 𝔻` and `v ∈ 𝔻 \ {0}`:
    `√((1 - |z|²)(1 - |v|²)) ≤ |ψ(v) - φ(z)| / |ψ(v) - ξ|`. -/
theorem mixed_grunsky_inequality {Ω Ωstar : Set ℂ} (hdisj : Disjoint Ω Ωstar)
    {φ g : ℂ → ℂ} {ξ : ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1))
    (hφ_maps : MapsTo φ (Metric.ball 0 1) Ω)
    (hφ0 : φ 0 = ξ)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_inj : InjOn g (Metric.ball 0 1))
    (hg0 : g 0 = 0)
    (hψ_maps : ∀ v ∈ Metric.ball (0 : ℂ) 1, v ≠ 0 → ξ + (g v)⁻¹ ∈ Ωstar) :
    let ψ : ℂ → ℂ := fun v => ξ + (g v)⁻¹
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ v ∈ Metric.ball (0 : ℂ) 1, v ≠ 0 →
      Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2)) ≤ ‖ψ v - φ z‖ / ‖ψ v - ξ‖ := by
  dsimp only
  set ψ : ℂ → ℂ := fun v => ξ + (g v)⁻¹
  intro z hz v hv hv_ne
  have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hv1 : ‖v‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hgv_ne : g v ≠ 0 := fun h0 => hv_ne (hg_inj hv (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
  have hψv_mem : ψ v ∈ Ωstar := hψ_maps v hv hv_ne
  have hψv_ne_φ : ∀ u ∈ Metric.ball (0 : ℂ) 1, ψ v ≠ φ u := fun u hu heq =>
    Set.disjoint_left.mp hdisj (hφ_maps hu) (heq ▸ hψv_mem)
  have hψv_ne_ξ : ψ v ≠ ξ := by simpa [hφ0] using hψv_ne_φ 0 (Metric.mem_ball_self zero_lt_one)
  -- Define `S_N(W) = ∑_{n=1}^N faberPoly φ ξ n W * z^n / n` and `L(z) = ∫_0^1 z φ'(t z) / (ψ v - φ(t z)) dt`
  let SN : ℕ → ℂ → ℂ := fun N W =>
    ∑ n ∈ Finset.Icc 1 N, faberPoly φ ξ n W * (z ^ n / (n : ℂ))
  -- Step 1: For every `N ≥ 1`, prove `‖SN N (ψ v)‖ ≤ √(log(1/(1-‖z‖²)) * log(1/(1-‖v‖²)))`
  have hSN_bound : ∀ N : ℕ,
      ‖SN N (ψ v)‖ ≤ Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)) * Real.log (1 / (1 - ‖v‖ ^ 2))) := by
    intro N
    -- Define `G(w) := SN N (ψ w)` on `𝔻` (extended holomorphically to `G 0 = 0` via `(ψ w - ξ)⁻¹ = g w`!)
    let G : ℂ → ℂ := fun w =>
      ∑ n ∈ Finset.Icc 1 N,
        (∑ m ∈ Finset.Icc 1 n,
          (((n - 1).factorial : ℂ)⁻¹ *
            iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0) * (g w) ^ m) *
          (z ^ n / (n : ℂ))
    have hG_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → G w = SN N (ψ w) := by
      intro w hw hw_ne
      have hgw_ne : g w ≠ 0 := fun h0 => hw_ne (hg_inj hw (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
      dsimp [G, SN, faberPoly, ψ]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      congr 1
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp [add_sub_cancel_left]
    have hG0 : G 0 = 0 := by
      dsimp [G]
      refine Finset.sum_eq_zero (fun n hn => ?_)
      have hinner : ∑ m ∈ Finset.Icc 1 n,
          (((n - 1).factorial : ℂ)⁻¹ *
            iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0) * (g 0) ^ m = 0 := by
        refine Finset.sum_eq_zero (fun m hm => ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [hg0, zero_pow (by omega), mul_zero]
      rw [hinner, zero_mul]
    have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := by
      dsimp [G]
      refine DifferentiableOn.fun_sum (fun n _ => ?_)
      exact (DifferentiableOn.fun_sum (fun m _ =>
        (differentiableOn_const _).mul (hg_diff.pow m))).mul (differentiableOn_const _)
    -- Check `SN N` is holomorphic on `{ξ}ᶜ` with `O(|W-ξ|⁻¹)` decay
    have hSN_diff : DifferentiableOn ℂ (SN N) ({ξ}ᶜ) := by
      dsimp [SN, faberPoly]
      refine DifferentiableOn.fun_sum (fun n _ => ?_)
      refine (DifferentiableOn.fun_sum (fun m _ => ?_)).mul (differentiableOn_const _)
      exact (differentiableOn_const _).mul
        (((differentiableOn_id.sub (differentiableOn_const ξ)).inv (fun W hW => sub_ne_zero.mpr hW)).pow m)
    have hSN_decay : ∃ C : ℝ, 0 ≤ C ∧ ∀ W : ℂ, 1 ≤ ‖W - ξ‖ →
        ‖SN N W‖ ≤ C / ‖W - ξ‖ ∧ ‖deriv (SN N) W‖ ≤ C / ‖W - ξ‖ ^ 2 := by
      set C0 : ℝ := ∑ n ∈ Finset.Icc 1 N,
        (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ‖(((n - 1).factorial : ℂ)⁻¹ *
          iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0)‖) * ‖z ^ n / (n : ℂ)‖
      refine ⟨C0, Finset.sum_nonneg (fun _ _ => mul_nonneg (Finset.sum_nonneg (fun _ _ => by positivity)) (norm_nonneg _)), ?_⟩
      intro W hW1
      have hW_pos : 0 < ‖W - ξ‖ := lt_of_lt_of_le zero_lt_one hW1
      have hW_ne : W - ξ ≠ 0 := norm_pos_iff.mp hW_pos
      have hinv_le : ∀ m : ℕ, 1 ≤ m → ‖(W - ξ)⁻¹ ^ m‖ ≤ 1 / ‖W - ξ‖ := fun m hm => by
        rw [norm_pow, norm_inv, one_div, inv_pow]
        have h1 : ‖W - ξ‖ ≤ ‖W - ξ‖ ^ m := by
          conv_lhs => rw [← pow_one ‖W - ξ‖]
          exact pow_le_pow_right₀ hW1 hm
        exact inv_anti₀ hW_pos h1
      have hinv2_le : ∀ m : ℕ, 1 ≤ m → ‖(W - ξ)⁻¹ ^ (m + 1)‖ ≤ 1 / ‖W - ξ‖ ^ 2 := fun m hm => by
        rw [norm_pow, norm_inv, one_div, inv_pow]
        have h1 : ‖W - ξ‖ ^ 2 ≤ ‖W - ξ‖ ^ (m + 1) := pow_le_pow_right₀ hW1 (by omega)
        exact inv_anti₀ (sq_pos_of_pos hW_pos) h1
      constructor
      · let cnm : ℕ → ℕ → ℂ := fun n m =>
          ((n - 1).factorial : ℂ)⁻¹ * iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0
        have h1 : ‖SN N W‖ ≤ ∑ n ∈ Finset.Icc 1 N, (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖)) * ‖z ^ n / (n : ℂ)‖ := by
          dsimp [SN, faberPoly]
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          rw [norm_mul]
          calc ‖cnm n m‖ * ‖(W - ξ)⁻¹ ^ m‖ ≤ ‖cnm n m‖ * (1 / ‖W - ξ‖) :=
                mul_le_mul_of_nonneg_left (hinv_le m hm1) (norm_nonneg _)
            _ ≤ (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖) := by
                have hnn : 0 ≤ ‖cnm n m‖ * (1 / ‖W - ξ‖) := mul_nonneg (norm_nonneg _) (by positivity)
                have := mul_le_mul_of_nonneg_right hm_ge1 hnn
                linarith
        have h2 : ∑ n ∈ Finset.Icc 1 N, (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖)) * ‖z ^ n / (n : ℂ)‖ = C0 / ‖W - ξ‖ := by
          dsimp [C0, cnm]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.sum_mul]; ring
        linarith
      · let cnm : ℕ → ℕ → ℂ := fun n m =>
          ((n - 1).factorial : ℂ)⁻¹ * iteratedDeriv (n - 1) (fun u => deriv φ u * (φ u - ξ) ^ (m - 1)) 0
        have hd : HasDerivAt (SN N)
            (∑ n ∈ Finset.Icc 1 N,
              (∑ m ∈ Finset.Icc 1 n, cnm n m * (-(m : ℂ) * (W - ξ)⁻¹ ^ (m + 1))) * (z ^ n / (n : ℂ))) W := by
          dsimp [SN, faberPoly, cnm]
          refine HasDerivAt.fun_sum (fun n _ => ?_)
          refine (HasDerivAt.fun_sum (fun m hm => ?_)).mul_const _
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have h1 : HasDerivAt (fun u : ℂ => (u - ξ)⁻¹) (-((W - ξ) ^ 2)⁻¹) W := by
            have hsub := ((hasDerivAt_id' W).sub_const ξ).fun_inv hW_ne
            refine hsub.congr_deriv ?_; ring
          have h2 := (h1.fun_pow m).const_mul (cnm n m)
          refine h2.congr_deriv ?_
          rw [inv_pow, inv_pow]
          have hpow : (W - ξ) ^ (m - 1) * (W - ξ) ^ 2 = (W - ξ) ^ (m + 1) := by
            rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
          field_simp [hW_ne]
          linear_combination (m : ℂ) * cnm n m * hpow
        rw [hd.deriv]
        have h1 : ‖∑ n ∈ Finset.Icc 1 N, (∑ m ∈ Finset.Icc 1 n, cnm n m * (-(m : ℂ) * (W - ξ)⁻¹ ^ (m + 1))) * (z ^ n / (n : ℂ))‖ ≤
            ∑ n ∈ Finset.Icc 1 N, (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖ ^ 2)) * ‖z ^ n / (n : ℂ)‖ := by
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun m hm => ?_)
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          rw [norm_mul (cnm n m), norm_mul (-(m : ℂ)), norm_neg, Complex.norm_natCast]
          calc ‖cnm n m‖ * ((m : ℝ) * ‖(W - ξ)⁻¹ ^ (m + 1)‖)
              = (m : ℝ) * ‖cnm n m‖ * ‖(W - ξ)⁻¹ ^ (m + 1)‖ := by ring
            _ ≤ (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (hinv2_le m hm1) (by positivity)
        have h2 : ∑ n ∈ Finset.Icc 1 N, (∑ m ∈ Finset.Icc 1 n, (m : ℝ) * ‖cnm n m‖ * (1 / ‖W - ξ‖ ^ 2)) * ‖z ^ n / (n : ℂ)‖ = C0 / ‖W - ξ‖ ^ 2 := by
          dsimp [C0, cnm]
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.sum_mul]; ring
        linarith
    -- Step 1a: For every `M : ℕ`, `0 < r₀ < r < 1`, and `0 < t < 1`, bound Dirichlet energy of `G`!
    set aG : ℕ → ℂ := fun k => ((k.factorial : ℂ)⁻¹) * iteratedDeriv k G 0
    have hdir_bound : ∀ M : ℕ,
        ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 ≤
          ∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ) := by
      intro M
      -- First prove `∑_{k=1}^M k ‖aG k‖² (r^(2k) - r₀^(2k)) ≤ ∑_{n=1}^N ‖z‖^(2n)/n * t⁻¹^(2n)`
      have hstep : ∀ (r₀ r t : ℝ), 0 < r₀ → r₀ < r → r < 1 → 0 < t → t < 1 →
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)) ≤
            ∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ) * t⁻¹ ^ (2 * n) := by
        intro r₀ r t hr₀ hr₀r hr1 ht0 ht1
        set Ann : Set ℂ := {w : ℂ | r₀ < ‖w‖ ∧ ‖w‖ < r}
        have hAnn_open : IsOpen Ann :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        have hψ_diff_Ann : DifferentiableOn ℂ ψ Ann := by
          intro w hw
          have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by
            rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw.2 hr1
          have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans hr₀ hw.1)
          have hgw_ne : g w ≠ 0 := fun h0 => hw_ne (hg_inj hw1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
          exact ((differentiableAt_const ξ).add
            ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw1)).inv hgw_ne)).differentiableWithinAt
        have hψ_inj_Ann : InjOn ψ Ann := by
          intro w₁ hw₁ w₂ hw₂ heq
          have h1 : w₁ ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw₁.2 hr1
          have h2 : w₂ ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw₂.2 hr1
          have hinv_eq : (g w₁)⁻¹ = (g w₂)⁻¹ := by
            dsimp [ψ] at heq; linear_combination heq
          exact hg_inj h1 h2 (inv_injective hinv_eq)
        have hψ_open : IsOpen (ψ '' Ann) := by
          have hnot_const : ¬ ∃ c : ℂ, ∀ w ∈ Ann, ψ w = c := by
            rintro ⟨c, hc⟩
            set ρm := (r₀ + r) / 2
            have hρm_gt : r₀ < ρm := by dsimp [ρm]; linarith
            have hρm_lt : ρm < r := by dsimp [ρm]; linarith
            have h1 : (ρm : ℂ) ∈ Ann := by
              change r₀ < ‖(ρm : ℂ)‖ ∧ ‖(ρm : ℂ)‖ < r
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact ⟨hρm_gt, hρm_lt⟩
            have h2 : (-(ρm : ℂ)) ∈ Ann := by
              change r₀ < ‖-(ρm : ℂ)‖ ∧ ‖-(ρm : ℂ)‖ < r
              rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact ⟨hρm_gt, hρm_lt⟩
            have heq := hψ_inj_Ann h1 h2 ((hc _ h1).trans (hc _ h2).symm)
            have hre := congr_arg Complex.re heq
            simp only [Complex.ofReal_re, Complex.neg_re] at hre
            linarith
          -- `ψ` is open on `Ann` since it is injective holomorphic (use `AnalyticOnNhd.is_constant_or_isOpen` on each ball in `Ann`)
          rw [isOpen_iff_mem_nhds]
          rintro _ ⟨w, hw, rfl⟩
          obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hAnn_open w hw
          have hnot_c : ¬ ∃ c : ℂ, ∀ u ∈ Metric.ball w δ, ψ u = c := by
            rintro ⟨c, hc⟩
            have h1 : w + (δ / 2 : ℂ) ∈ Metric.ball w δ := by
              rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_real,
                Real.norm_of_nonneg hδ.le, Complex.norm_ofNat]
              linarith
            have := hψ_inj_Ann (hball_sub (Metric.mem_ball_self hδ)) (hball_sub h1)
              ((hc _ (Metric.mem_ball_self hδ)).trans (hc _ h1).symm)
            have hre := congr_arg Complex.re this; simp at hre; linarith
          have hopen_b := ((hψ_diff_Ann.mono hball_sub).analyticOnNhd Metric.isOpen_ball |>.is_constant_or_isOpen
            (convex_ball w δ).isPreconnected).resolve_left hnot_c (Metric.ball w δ) subset_rfl Metric.isOpen_ball
          exact Filter.mem_of_superset (hopen_b.mem_nhds ⟨w, Metric.mem_ball_self hδ, rfl⟩)
            (Set.image_mono hball_sub)
        have hψ_bdd : Bornology.IsBounded (ψ '' Ann) := by
          have hcomp : IsCompact {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ r} :=
            (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
              ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
              (fun w hw => by rw [Metric.mem_closedBall, dist_zero_right]; exact hw.2)
          have hcont : ContinuousOn ψ {w : ℂ | r₀ ≤ ‖w‖ ∧ ‖w‖ ≤ r} := by
            intro w hw
            have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by
              rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hw.2 hr1
            have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₀ hw.1)
            have hgw_ne : g w ≠ 0 := fun h0 => hw_ne (hg_inj hw1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
            exact ((differentiableAt_const ξ).add
              ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw1)).inv hgw_ne)).continuousAt.continuousWithinAt
          exact (hcomp.image_of_continuousOn hcont).isBounded.subset
            (Set.image_mono (fun w hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩))
        have hψ_disj : Disjoint (ψ '' Ann) (φ '' Metric.closedBall 0 t) := by
          rw [Set.disjoint_left]
          rintro _ ⟨w, hw, rfl⟩ ⟨u, hu, heq⟩
          have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw.2 hr1
          have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans hr₀ hw.1)
          exact Set.disjoint_left.mp hdisj (hφ_maps (Metric.closedBall_subset_ball ht1 hu))
            (heq ▸ hψ_maps w hw1 hw_ne)
        -- Step 1a(i): `π * ∑ k ‖aG k‖² (r^(2k) - r₀^(2k)) ≤ ∫_{Ann} ‖G'‖² = ∫_{ψ '' Ann} ‖SN'‖²`
        have h1 := dirichlet_annulus_taylor_parseval hG_diff hr₀ hr₀r hr1 M
        have h2 : ∫ w in Ann, ‖deriv G w‖ ^ 2 = ∫ W in ψ '' Ann, ‖deriv (SN N) W‖ ^ 2 := by
          rw [integral_image_holomorphic hAnn_open hψ_diff_Ann hψ_inj_Ann (fun W => ‖deriv (SN N) W‖ ^ 2)]
          refine MeasureTheory.setIntegral_congr_fun hAnn_open.measurableSet (fun w hw => ?_)
          have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hw.2 hr1
          have hw_ne : w ≠ 0 := norm_pos_iff.mp (lt_trans hr₀ hw.1)
          have hψw_ne : ψ w ≠ ξ := by
            have hgw_ne : g w ≠ 0 := fun h0 => hw_ne (hg_inj hw1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
            dsimp [ψ]; simp [hgw_ne]
          have hev : G =ᶠ[𝓝 w] fun u => SN N (ψ u) :=
            Filter.eventually_of_mem (hAnn_open.mem_nhds hw) (fun u hu =>
              hG_eq u (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hu.2 hr1)
                (norm_pos_iff.mp (lt_trans hr₀ hu.1)))
          have hchain : deriv G w = deriv (SN N) (ψ w) * deriv ψ w := by
            rw [hev.deriv_eq]
            exact ((hSN_diff.differentiableAt (isClosed_singleton.isOpen_compl.mem_nhds hψw_ne)).hasDerivAt.comp w
              (hψ_diff_Ann.differentiableAt (hAnn_open.mem_nhds hw)).hasDerivAt).deriv
          rw [hchain, norm_mul, mul_pow, mul_comm]
        -- Step 1a(ii): `∫_{ψ '' Ann} ‖SN'‖² ≤ boundary integral on |ζ| = t ≤ π * ∑_{n=1}^N ‖z‖^(2n)/n * t⁻¹^(2n)`
        have h3 := exterior_dirichlet_le_boundary_integral hφ_diff hφ_inj hφ0 hSN_diff hSN_decay
          ht0 ht1 hψ_open hψ_bdd hψ_disj
        -- Decompose `SN N ∘ φ = ∑_{n=1}^N (z^n / n) ζ⁻¹^n + H(ζ)` with `H` holomorphic on `𝔻`!
        have hex_H : ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball 0 1) ∧
            ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ ≠ 0 →
              SN N (φ ζ) = (∑ n ∈ Finset.Icc 1 N, (z ^ n / (n : ℂ)) * ζ⁻¹ ^ n) + H ζ := by
          have hall : ∀ n : ℕ, 1 ≤ n → ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 1) ∧
              ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ ≠ 0 → faberPoly φ ξ n (φ ζ) = ζ⁻¹ ^ n + h ζ :=
            fun n hn => faberPoly_laurent_holomorphic hφ_diff hφ_inj hφ0 hn
          let hn_fn : ℕ → ℂ → ℂ := fun n =>
            if hn : 1 ≤ n then Classical.choose (hall n hn) else fun _ => 0
          refine ⟨fun ζ => ∑ n ∈ Finset.Icc 1 N, hn_fn n ζ * (z ^ n / (n : ℂ)), ?_, ?_⟩
          · refine DifferentiableOn.fun_sum (fun n hn => ?_)
            have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have hd : DifferentiableOn ℂ (hn_fn n) (Metric.ball 0 1) := by
              dsimp [hn_fn]; rw [dif_pos h1]; exact (Classical.choose_spec (hall n h1)).1
            exact hd.mul (differentiableOn_const _)
          · intro ζ hζ hζ_ne
            dsimp [SN]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun n hn => ?_)
            have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            have heq : faberPoly φ ξ n (φ ζ) = ζ⁻¹ ^ n + hn_fn n ζ := by
              dsimp [hn_fn]; rw [dif_pos h1]; exact (Classical.choose_spec (hall n h1)).2 ζ hζ hζ_ne
            rw [heq]; ring
        obtain ⟨H, hH_diff, hH_eq⟩ := hex_H
        have h4 := parseval_laurent_boundary (N := N) (c := fun n => z ^ n / (n : ℂ)) hH_diff ht0 ht1
        have hcongr_bdry :
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                star (SN N (φ ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) *
                deriv (fun ζ => SN N (φ ζ)) ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
                star ((∑ n ∈ Finset.Icc 1 N, (z ^ n / (n : ℂ)) * ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ ^ n) +
                  H ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
                deriv (fun ζ => (∑ n ∈ Finset.Icc 1 N, (z ^ n / (n : ℂ)) * ζ⁻¹ ^ n) + H ζ)
                  ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
          refine intervalIntegral.integral_congr (fun θ _ => ?_)
          set ζ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hζ_norm : ‖ζ‖ = t := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht0),
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right, hζ_norm]; exact ht1
          have hζ_ne : ζ ≠ 0 := norm_pos_iff.mp (by rw [hζ_norm]; exact ht0)
          have hev : (fun u => SN N (φ u)) =ᶠ[𝓝 ζ]
              fun u => (∑ n ∈ Finset.Icc 1 N, (z ^ n / (n : ℂ)) * u⁻¹ ^ n) + H u := by
            have hopen : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
            exact Filter.eventually_of_mem (hopen.mem_nhds ⟨hζ_ball, hζ_ne⟩) (fun u hu => hH_eq u hu.1 hu.2)
          rw [hH_eq ζ hζ_ball hζ_ne, hev.deriv_eq]
        rw [hcongr_bdry] at h3
        have hcomb : Real.pi * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)) ≤
            Real.pi * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖z ^ n / (n : ℂ)‖ ^ 2 * t⁻¹ ^ (2 * n) := by
          linarith [h1, h2, h3, h4]
        have hdiv_pi := le_of_mul_le_mul_left hcomb Real.pi_pos
        refine le_trans hdiv_pi (le_of_eq ?_)
        refine Finset.sum_congr rfl (fun n hn => ?_)
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, ← pow_mul, mul_comm n 2]
        field_simp [hn_ne]
      -- Pass `r₀ ↓ 0`, `r ↑ 1`, `t ↑ 1`!
      have ht_lim : ∀ (r₀ r : ℝ), 0 < r₀ → r₀ < r → r < 1 →
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)) ≤
            ∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ) := by
        intro r₀ r hr₀ hr₀r hr1
        have htend : Tendsto (fun t : ℝ => ∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ) * t⁻¹ ^ (2 * n))
            (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ))) := by
          refine tendsto_finset_sum (Finset.Icc 1 N) (fun n _ => ?_)
          have hinv : ContinuousAt (fun t : ℝ => t⁻¹ ^ (2 * n)) (1 : ℝ) :=
            (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).pow (2 * n)
          simpa using (tendsto_const_nhds.mul (hinv.tendsto.mono_left nhdsWithin_le_nhds))
        exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
          (fun t ht => hstep r₀ r t hr₀ hr₀r hr1 ht.1 ht.2))
      have hr₀_lim : ∀ r : ℝ, 0 < r → r < 1 →
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * r ^ (2 * k) ≤
            ∑ n ∈ Finset.Icc 1 N, ‖z‖ ^ (2 * n) / (n : ℝ) := by
        intro r hr0 hr1
        have htend : Tendsto (fun r₀ : ℝ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k)))
            (𝓝[>] 0) (𝓝 (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * r ^ (2 * k))) := by
          have hc : Continuous (fun r₀ : ℝ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - r₀ ^ (2 * k))) := by
            fun_prop
          have hval : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * (r ^ (2 * k) - (0 : ℝ) ^ (2 * k)) =
              ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * r ^ (2 * k) := by
            refine Finset.sum_congr rfl (fun k hk => ?_)
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [zero_pow (by omega), sub_zero]
          simpa [hval] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT hr0)
          (fun r₀ hr₀ => ht_lim r₀ r hr₀.1 hr₀.2 hr1))
      have htend_r : Tendsto (fun r : ℝ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * r ^ (2 * k))
          (𝓝[<] 1) (𝓝 (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2)) := by
        have hc : Continuous (fun r : ℝ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 * r ^ (2 * k)) := by
          fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto htend_r (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
        (fun r hr => hr₀_lim r hr.1 hr.2))
    -- Step 1b: Cauchy–Schwarz on the Taylor series `G v = ∑_{k=1}^∞ aG k * v^k`!
    have hlog_sum : ∀ (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ),
        ∑ k ∈ Finset.Icc 1 K, x ^ k / (k : ℝ) ≤ Real.log (1 / (1 - x)) := by
      intro x hx0 hx1 K
      have h1mx : 0 < 1 - x := sub_pos.mpr hx1
      have hftc : Real.log (1 / (1 - x)) = ∫ s in (0 : ℝ)..x, (1 - s)⁻¹ := by
        have hd : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (1 - s)⁻¹ s := by
          intro s hs
          rw [Set.uIcc_of_le hx0] at hs
          have h1ms : 1 - s ≠ 0 := ne_of_gt (by linarith [hs.2])
          have h1 : HasDerivAt (fun t : ℝ => -Real.log (1 - t)) (-(-1 / (1 - s))) s :=
            (((hasDerivAt_id s).const_sub (1 : ℝ)).log h1ms).neg
          refine h1.congr_deriv ?_
          field_simp [h1ms]
        have hc : ContinuousOn (fun s : ℝ => (1 - s)⁻¹) (Set.uIcc 0 x) := by
          rw [Set.uIcc_of_le hx0]
          exact (continuousOn_const.sub continuousOn_id).inv₀ (fun s hs => ne_of_gt (show (0 : ℝ) < 1 - s by linarith [hs.2]))
        have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
        rw [sub_zero, Real.log_one, neg_zero, sub_zero] at h1
        rw [one_div, Real.log_inv, h1]
      rw [hftc]
      have hgeom_le : ∀ s ∈ Set.Icc (0 : ℝ) x, ∑ k ∈ Finset.range K, s ^ k ≤ (1 - s)⁻¹ := by
        intro s hs
        have h1ms : 0 < 1 - s := by linarith [hs.2]
        rw [geom_sum_eq (ne_of_lt (by linarith [hs.2] : s < 1))]
        have h1 : (s ^ K - 1) / (s - 1) = (1 - s ^ K) / (1 - s) := by
          field_simp [ne_of_gt h1ms, show s - 1 ≠ 0 by linarith]; ring
        rw [h1, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hs.1 K]) (le_of_lt h1ms)
      have hint_sum : (∫ s in (0 : ℝ)..x, ∑ k ∈ Finset.range K, s ^ k) =
          ∑ k ∈ Finset.Icc 1 K, x ^ k / (k : ℝ) := by
        rw [intervalIntegral.integral_finset_sum (fun k _ => (continuous_pow k).intervalIntegrable _ _)]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ _ k₂ _ h; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _
          rw [integral_pow_real, zero_pow (Nat.succ_ne_zero k), sub_zero]
      rw [← hint_sum]
      exact intervalIntegral.integral_mono_on hx0
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hx0]
          exact (continuousOn_const.sub continuousOn_id).inv₀ (fun s hs => ne_of_gt (show (0 : ℝ) < 1 - s by linarith [hs.2]))))
        hgeom_le
    -- Taylor partial sums of `G` at `v` converge to `G v = SN N (ψ v)`
    have hG_sum := Complex.hasSum_taylorSeries_on_ball hG_diff hv
    have hG_partial : Tendsto (fun M => ∑ k ∈ Finset.Icc 1 M, aG k * v ^ k) atTop (𝓝 (G v)) := by
      have hterm : ∀ k : ℕ, ((k.factorial : ℂ)⁻¹ • (v - 0) ^ k • iteratedDeriv k G 0) = aG k * v ^ k := by
        intro k
        dsimp [aG]
        simp only [sub_zero, smul_eq_mul]
        ring
      have h0 : aG 0 = 0 := by simp [aG, hG0]
      have hshift : ∀ M : ℕ,
          ∑ k ∈ Finset.range (M + 1), ((k.factorial : ℂ)⁻¹ • (v - 0) ^ k • iteratedDeriv k G 0) =
          ∑ k ∈ Finset.Icc 1 M, aG k * v ^ k := by
        intro M
        simp_rw [hterm]
        rw [Finset.sum_range_succ', h0, zero_mul, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k₁ _ k₂ _ h; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      exact (hG_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr hshift
    rw [← hG_eq v hv hv_ne]
    refine le_of_tendsto ((continuous_norm.tendsto _).comp hG_partial) (Filter.Eventually.of_forall (fun M => ?_))
    -- Cauchy–Schwarz on `∑_{k=1}^M ‖aG k‖ * ‖v‖^k`
    have hcs_sq : (∑ k ∈ Finset.Icc 1 M, ‖aG k‖ * ‖v‖ ^ k) ^ 2 ≤
        (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2) *
          (∑ k ∈ Finset.Icc 1 M, ‖v‖ ^ (2 * k) / (k : ℝ)) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M)
        (fun k => Real.sqrt (k : ℝ) * ‖aG k‖)
        (fun k => ‖v‖ ^ k / Real.sqrt (k : ℝ))
      have hlhs : ∑ k ∈ Finset.Icc 1 M, (Real.sqrt (k : ℝ) * ‖aG k‖) * (‖v‖ ^ k / Real.sqrt (k : ℝ)) =
          ∑ k ∈ Finset.Icc 1 M, ‖aG k‖ * ‖v‖ ^ k := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hsqne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hkpos)
        field_simp [hsqne]
      have hrhs1 : ∑ k ∈ Finset.Icc 1 M, (Real.sqrt (k : ℝ) * ‖aG k‖) ^ 2 =
          ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      have hrhs2 : ∑ k ∈ Finset.Icc 1 M, (‖v‖ ^ k / Real.sqrt (k : ℝ)) ^ 2 =
          ∑ k ∈ Finset.Icc 1 M, ‖v‖ ^ (2 * k) / (k : ℝ) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k), ← pow_mul, mul_comm k 2]
      rw [hlhs, hrhs1, hrhs2] at h1
      exact h1
    have hbound1 : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * ‖aG k‖ ^ 2 ≤ Real.log (1 / (1 - ‖z‖ ^ 2)) := by
      refine le_trans (hdir_bound M) ?_
      have hpow : ∀ n : ℕ, ‖z‖ ^ (2 * n) / (n : ℝ) = (‖z‖ ^ 2) ^ n / (n : ℝ) := fun n => by
        rw [← pow_mul]
      simp_rw [hpow]
      exact hlog_sum (‖z‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg z]) N
    have hbound2 : ∑ k ∈ Finset.Icc 1 M, ‖v‖ ^ (2 * k) / (k : ℝ) ≤ Real.log (1 / (1 - ‖v‖ ^ 2)) := by
      have hpow : ∀ k : ℕ, ‖v‖ ^ (2 * k) / (k : ℝ) = (‖v‖ ^ 2) ^ k / (k : ℝ) := fun k => by
        rw [← pow_mul]
      simp_rw [hpow]
      exact hlog_sum (‖v‖ ^ 2) (sq_nonneg _) (by nlinarith [norm_nonneg v]) M
    have htri : ‖∑ k ∈ Finset.Icc 1 M, aG k * v ^ k‖ ≤ ∑ k ∈ Finset.Icc 1 M, ‖aG k‖ * ‖v‖ ^ k := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun k _ => by rw [norm_mul, norm_pow]))
    have hprod_le : (∑ k ∈ Finset.Icc 1 M, ‖aG k‖ * ‖v‖ ^ k) ^ 2 ≤
        Real.log (1 / (1 - ‖z‖ ^ 2)) * Real.log (1 / (1 - ‖v‖ ^ 2)) :=
      le_trans hcs_sq (mul_le_mul hbound1 hbound2
        (Finset.sum_nonneg (fun _ _ => by positivity))
        (Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ (by nlinarith [norm_nonneg z]) |>.mpr (by nlinarith [norm_nonneg z]))))
    exact le_trans htri (Real.le_sqrt_of_sq_le hprod_le)
  -- Step 2: Show `SN N (ψ v) → L` where `exp(-L) = (ψ v - φ z) / (ψ v - ξ)`!
  set L : ℂ := ∫ t in (0 : ℝ)..1, z * deriv φ ((t : ℂ) * z) / (ψ v - φ ((t : ℂ) * z))
  have hSN_lim : Tendsto (fun N => SN N (ψ v)) atTop (𝓝 L) := by
    have hquot_diff : DifferentiableOn ℂ (fun u => deriv φ u / (ψ v - φ u)) (Metric.ball 0 1) :=
      ((hφ_diff.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn).div
        ((differentiableOn_const (ψ v)).sub hφ_diff) (fun u hu => sub_ne_zero.mpr (hψv_ne_φ u hu))
    set rz : ℝ := (‖z‖ + 1) / 2
    have hrz0 : 0 < rz := by dsimp [rz]; linarith [norm_nonneg z]
    have hrz1 : rz < 1 := by dsimp [rz]; linarith
    -- Uniformly bounded Taylor partial sums on `[0, 1]` allow swapping `lim_{N → ∞}` and `∫_0^1`
    obtain ⟨B0, hB0⟩ := ((isCompact_closedBall (0 : ℂ) rz).image_of_continuousOn
      (hquot_diff.continuousOn.mono (Metric.closedBall_subset_ball hrz1))).isBounded.subset_closedBall (0 : ℂ)
    set B := max B0 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hz_rz : ‖z‖ / rz < 1 := (div_lt_one hrz0).mpr (by dsimp [rz]; linarith)
    have hSN_int : ∀ N : ℕ, SN N (ψ v) =
        ∫ t in (0 : ℝ)..1, ∑ n ∈ Finset.Icc 1 N, faberPoly φ ξ n (ψ v) * (z ^ n * (t : ℂ) ^ (n - 1)) := by
      intro N
      have hci : ∀ n ∈ Finset.Icc 1 N,
          IntervalIntegrable (fun t : ℝ => faberPoly φ ξ n (ψ v) * (z ^ n * (t : ℂ) ^ (n - 1))) volume 0 1 :=
        fun n _ => (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hci]
      dsimp [SN]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hpow_int : (∫ t in (0 : ℝ)..1, ((t : ℂ) ^ (n - 1))) = ((n : ℂ))⁻¹ := by
        have hreal : (∫ t in (0 : ℝ)..1, t ^ (n - 1)) = ((n : ℝ))⁻¹ := by
          rw [integral_pow_real, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.sub_add_cancel hn1, one_div]
        have hcomp := Complex.ofRealCLM.intervalIntegral_comp_comm
          ((continuous_pow (n - 1)).intervalIntegrable (μ := volume) (0 : ℝ) 1)
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_pow, Function.comp_apply] at hcomp
        rw [hcomp, hreal, Complex.ofReal_inv, Complex.ofReal_natCast]
      rw [hpow_int]; ring
    simp_rw [hSN_int]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => ‖z‖ * B / (1 - ‖z‖ / rz)) ?_ ?_ intervalIntegrable_const ?_
    · exact Filter.Eventually.of_forall (fun N => (continuous_finsetSum _ (fun _ _ => by fun_prop)).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall (fun N => Filter.Eventually.of_forall (fun t ht => ?_))
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hfp_le : ∀ n : ℕ, 1 ≤ n → ‖faberPoly φ ξ n (ψ v)‖ ≤ B / rz ^ (n - 1) := by
        intro n hn
        rw [faberPoly_eq_taylor_coeff hφ_diff hφ0 hψv_ne_ξ hn, norm_mul, norm_inv, Complex.norm_natCast]
        have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n - 1) hrz0
          (hquot_diff.diffContOnCl_ball (Metric.closedBall_subset_ball hrz1))
          (fun w hw => le_trans (by
            have h := hB0 ⟨w, Metric.sphere_subset_closedBall hw, rfl⟩
            simpa [Metric.mem_closedBall, dist_zero_right] using h) (le_max_left B0 0))
        have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - 1)
        calc
          ((n - 1).factorial : ℝ)⁻¹ * ‖iteratedDeriv (n - 1) (fun u => deriv φ u / (ψ v - φ u)) 0‖
              ≤ ((n - 1).factorial : ℝ)⁻¹ * (((n - 1).factorial : ℝ) * B / rz ^ (n - 1)) :=
                mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt hfac_pos))
          _ = B / rz ^ (n - 1) := by field_simp [ne_of_gt hfac_pos]
      calc
        ‖∑ n ∈ Finset.Icc 1 N, faberPoly φ ξ n (ψ v) * (z ^ n * (t : ℂ) ^ (n - 1))‖
            ≤ ∑ n ∈ Finset.Icc 1 N, ‖faberPoly φ ξ n (ψ v) * (z ^ n * (t : ℂ) ^ (n - 1))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z‖ * B * (‖z‖ / rz) ^ (n - 1) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
            rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt ht.1), div_pow]
            have ht_pow : t ^ (n - 1) ≤ 1 := pow_le_one₀ (le_of_lt ht.1) ht.2
            have hz_pow : ‖z‖ ^ n = ‖z‖ * ‖z‖ ^ (n - 1) := by
              conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
              ring
            calc
              ‖faberPoly φ ξ n (ψ v)‖ * (‖z‖ ^ n * t ^ (n - 1))
                  ≤ (B / rz ^ (n - 1)) * (‖z‖ ^ n * 1) :=
                    mul_le_mul (hfp_le n hn1) (mul_le_mul_of_nonneg_left ht_pow (pow_nonneg (norm_nonneg z) n))
                      (mul_nonneg (pow_nonneg (norm_nonneg z) n) (pow_nonneg (le_of_lt ht.1) _))
                      (div_nonneg hB_nn (pow_nonneg (le_of_lt hrz0) _))
              _ = ‖z‖ * B * (‖z‖ ^ (n - 1) / rz ^ (n - 1)) := by rw [hz_pow]; ring
        _ = ‖z‖ * B * ∑ m ∈ Finset.range N, (‖z‖ / rz) ^ m := by
            rw [← Finset.mul_sum]; congr 1
            refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
            · intro n hn; rw [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
            · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
            · intro m hm; rw [Finset.mem_range] at hm
              exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
        _ ≤ ‖z‖ * B / (1 - ‖z‖ / rz) := by
            rw [geom_sum_eq (ne_of_lt hz_rz)]
            rw [show ‖z‖ * B / (1 - ‖z‖ / rz) = ‖z‖ * B * (1 - ‖z‖ / rz)⁻¹ from div_eq_mul_inv _ _]
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg z) hB_nn)
            have h1m : 0 < 1 - ‖z‖ / rz := sub_pos.mpr hz_rz
            have h1 : ((‖z‖ / rz) ^ N - 1) / (‖z‖ / rz - 1) = (1 - (‖z‖ / rz) ^ N) / (1 - ‖z‖ / rz) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [h1, inv_eq_one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (div_nonneg (norm_nonneg z) (le_of_lt hrz0)) N])
              (le_of_lt h1m)
    · refine Filter.Eventually.of_forall (fun t ht => ?_)
      rw [Set.uIoc_of_le zero_le_one] at ht
      have htz_ball : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht.1)]
        nlinarith [ht.2, norm_nonneg z, hz1]
      have hsum_t := Complex.hasSum_taylorSeries_on_ball hquot_diff htz_ball
      have hterm_t : ∀ m : ℕ,
          ((m.factorial : ℂ)⁻¹ • ((t : ℂ) * z - 0) ^ m •
              iteratedDeriv m (fun u => deriv φ u / (ψ v - φ u)) 0) =
            faberPoly φ ξ (m + 1) (ψ v) * ((t : ℂ) * z) ^ m := by
        intro m
        rw [faberPoly_eq_taylor_coeff hφ_diff hφ0 hψv_ne_ξ (Nat.succ_pos m)]
        simp only [Nat.succ_sub_one, sub_zero, smul_eq_mul]
        ring
      have hbij : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, faberPoly φ ξ n (ψ v) * (z ^ n * (t : ℂ) ^ (n - 1)) =
          z * ∑ m ∈ Finset.range N,
            ((m.factorial : ℂ)⁻¹ • ((t : ℂ) * z - 0) ^ m •
              iteratedDeriv m (fun u => deriv φ u / (ψ v - φ u)) 0) := by
        intro N
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
        · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [hterm_t (n - 1), Nat.sub_add_cancel hn1, mul_pow]
          have hz_pow : z ^ n = z * z ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
            ring
          rw [hz_pow]; ring
      simp_rw [hbij]
      simpa [mul_div_assoc] using hsum_t.tendsto_sum_nat.const_mul z
  -- Step 3: Prove `Complex.exp (-L) = (ψ v - φ z) / (ψ v - ξ)` by differentiating `s ↦ (ψ v - φ(s z)) * exp(L_s)`!
  have hexp_L : Complex.exp (-L) = (ψ v - φ z) / (ψ v - ξ) := by
    let F_seg : ℝ → ℂ := fun s =>
      (ψ v - φ ((s : ℂ) * z)) *
        Complex.exp (∫ t in (0 : ℝ)..s, z * deriv φ ((t : ℂ) * z) / (ψ v - φ ((t : ℂ) * z)))
    have hcont_open : ContinuousOn (fun t : ℝ => z * deriv φ ((t : ℂ) * z) / (ψ v - φ ((t : ℂ) * z)))
        {t : ℝ | |t| * ‖z‖ < 1} := by
      have hmaps : MapsTo (fun t : ℝ => (t : ℂ) * z) {t : ℝ | |t| * ‖z‖ < 1} (Metric.ball 0 1) := fun t ht => by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact ht
      exact (continuousOn_const.mul ((hφ_diff.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps)).div
        (continuousOn_const.sub (hφ_diff.continuousOn.comp
          (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps))
        (fun t ht => sub_ne_zero.mpr (hψv_ne_φ _ (hmaps ht)))
    have hopen_set : IsOpen {t : ℝ | |t| * ‖z‖ < 1} :=
      isOpen_lt (continuous_abs.mul continuous_const) continuous_const
    have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ {t : ℝ | |t| * ‖z‖ < 1} := fun t ht => by
      change |t| * ‖z‖ < 1
      rw [abs_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg z, hz1]
    have hcont_int : ContinuousOn (fun t : ℝ => z * deriv φ ((t : ℂ) * z) / (ψ v - φ ((t : ℂ) * z))) (Set.Icc 0 1) :=
      hcont_open.mono hIcc_sub
    have hderiv0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F_seg 0 (Set.Icc 0 1) s := by
      intro s hs
      have hsz_ball : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        nlinarith [hs.2, norm_nonneg z, hz1]
      have h1 : HasDerivAt (fun t : ℝ => ψ v - φ ((t : ℂ) * z)) (-(deriv φ ((s : ℂ) * z) * z)) s := by
        have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z s := by
          simpa [one_mul] using (hasDerivAt_id s).ofReal_comp.mul_const z
        have hφ_c := (hφ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hsz_ball)).hasDerivAt.complexToReal_fderiv.comp_hasDerivAt s hlin
        simpa [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul] using hφ_c.const_sub (ψ v)
      have h2_at : HasDerivAt
          (fun u : ℝ => ∫ t in (0 : ℝ)..u, z * deriv φ ((t : ℂ) * z) / (ψ v - φ ((t : ℂ) * z)))
          (z * deriv φ ((s : ℂ) * z) / (ψ v - φ ((s : ℂ) * z))) s := by
        refine intervalIntegral.integral_hasDerivAt_right ?_ ?_
          (hcont_open.continuousAt (hopen_set.mem_nhds (hIcc_sub hs)))
        · exact (hcont_int.mono (by rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2)).intervalIntegrable
        · exact ContinuousOn.stronglyMeasurableAtFilter hopen_set hcont_open s (hIcc_sub hs)
      have h2 := h2_at.hasDerivWithinAt (s := Set.Icc 0 1)
      have h3 := (h1.hasDerivWithinAt).mul h2.cexp
      convert h3 using 1
      have hne : ψ v - φ ((s : ℂ) * z) ≠ 0 := sub_ne_zero.mpr (hψv_ne_φ _ hsz_ball)
      field_simp [hne]
      ring
    have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun s hs => (hderiv0 s hs).differentiableWithinAt)
      (fun s hs => by
        rw [(hderiv0 s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
        ext; simp)
      (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    have hF1 : F_seg 1 = (ψ v - φ z) * Complex.exp L := by simp [F_seg, L]
    have hF0 : F_seg 0 = ψ v - ξ := by simp [F_seg, hφ0]
    rw [hF1, hF0] at hconst
    have hne : ψ v - ξ ≠ 0 := sub_ne_zero.mpr hψv_ne_ξ
    rw [Complex.exp_neg, eq_div_iff hne]
    calc
      (Complex.exp L)⁻¹ * (ψ v - ξ) = (Complex.exp L)⁻¹ * ((ψ v - φ z) * Complex.exp L) := by rw [← hconst]
      _ = ψ v - φ z := by
            rw [mul_left_comm, inv_mul_cancel₀ (Complex.exp_ne_zero L), mul_one]
  -- Step 4: Conclude `√((1 - |z|²)(1 - |v|²)) ≤ ‖ψ v - φ z‖ / ‖ψ v - ξ‖`!
  have hL_le : ‖L‖ ≤ Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)) * Real.log (1 / (1 - ‖v‖ ^ 2))) :=
    le_of_tendsto ((continuous_norm.tendsto L).comp hSN_lim) (Filter.Eventually.of_forall hSN_bound)
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h1v : 0 < 1 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have hlogz_nn : 0 ≤ Real.log (1 / (1 - ‖z‖ ^ 2)) :=
    Real.log_nonneg ((one_le_div h1z).mpr (by nlinarith [norm_nonneg z]))
  have hlogv_nn : 0 ≤ Real.log (1 / (1 - ‖v‖ ^ 2)) :=
    Real.log_nonneg ((one_le_div h1v).mpr (by nlinarith [norm_nonneg v]))
  have ham_gm : Real.sqrt (Real.log (1 / (1 - ‖z‖ ^ 2)) * Real.log (1 / (1 - ‖v‖ ^ 2))) ≤
      (Real.log (1 / (1 - ‖z‖ ^ 2)) + Real.log (1 / (1 - ‖v‖ ^ 2))) / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (Real.log (1 / (1 - ‖z‖ ^ 2)) - Real.log (1 / (1 - ‖v‖ ^ 2)))]
  have hL_amgm : ‖L‖ ≤ Real.log (1 / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2))) := by
    refine le_trans hL_le (le_trans ham_gm (le_of_eq ?_))
    rw [← Real.log_mul (ne_of_gt (div_pos one_pos h1z)) (ne_of_gt (div_pos one_pos h1v)),
      one_div_mul_one_div, Real.log_div one_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (mul_pos h1z h1v))),
      Real.log_one, zero_sub, Real.log_sqrt (le_of_lt (mul_pos h1z h1v)),
      Real.log_div one_ne_zero (ne_of_gt (mul_pos h1z h1v)), Real.log_one, zero_sub]
    ring
  have hre_ge : -Real.log (1 / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2))) ≤ (-L).re := by
    rw [Complex.neg_re]
    linarith [Complex.re_le_norm L]
  have hexp_ge : Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2)) ≤ ‖Complex.exp (-L)‖ := by
    rw [Complex.norm_exp]
    have hsqrt_pos : 0 < Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2)) :=
      Real.sqrt_pos.mpr (mul_pos h1z h1v)
    have hlhs : Real.exp (-Real.log (1 / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2)))) =
        Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hsqrt_pos]
    rw [← hlhs]
    exact Real.exp_le_exp.mpr hre_ge
  rwa [hexp_L, norm_div] at hexp_ge

/-- **Lemma 2.1 (`lem:grunsky`) boundary form:** when `φ : 𝔻 → Ω` (`φ 0 = ξ`) and
    `ψ(v) = ξ + (g v)⁻¹ : 𝔻 \ {0} → Ω*` extend differentiably across `e_i, e_o ∈ 𝕋` with
    `φ(e_i) = ψ(e_o) = b`, `‖b - ξ‖² ≤ ‖φ'(e_i)‖ * ‖ψ'(e_o)‖`. -/
theorem two_sided_green_bound {Ω Ωstar : Set ℂ} (hdisj : Disjoint Ω Ωstar)
    {φ g : ℂ → ℂ} {ξ b e_i e_o : ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1))
    (hφ_maps : MapsTo φ (Metric.ball 0 1) Ω)
    (hφ0 : φ 0 = ξ)
    (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_inj : InjOn g (Metric.ball 0 1))
    (hg0 : g 0 = 0)
    (hψ_maps : ∀ v ∈ Metric.ball (0 : ℂ) 1, v ≠ 0 → ξ + (g v)⁻¹ ∈ Ωstar)
    (he_i : ‖e_i‖ = 1) (he_o : ‖e_o‖ = 1)
    (hφ_ext : DifferentiableAt ℂ φ e_i) (hφ_val : φ e_i = b)
    (hψ_ext : DifferentiableAt ℂ (fun v => ξ + (g v)⁻¹) e_o)
    (hψ_val : ξ + (g e_o)⁻¹ = b) :
    ‖b - ξ‖ ^ 2 ≤ ‖deriv φ e_i‖ * ‖deriv (fun v => ξ + (g v)⁻¹) e_o‖ := by
  set ψ : ℂ → ℂ := fun v => ξ + (g v)⁻¹
  have hψ_eq : ψ e_o = b := hψ_val
  have hmg := mixed_grunsky_inequality hdisj hφ_diff hφ_inj hφ_maps hφ0 hg_diff hg_inj hg0 hψ_maps
  by_cases hdi : deriv φ e_i = 0
  · -- Take `z_ε = (1 - ε) e_i`, `v_ε = (1 - ε) e_o`, wait: if `φ'(e_i) = 0` then `|φ(z_ε) - b| = o(ε)`
    -- Take `z_ε = (1 - ε) e_i`, `v_ε = (1 - ε²) e_o`: LHS ≥ ε^(3/2), RHS = o(ε) + O(ε²) = o(ε^(3/2))!
    -- Even simpler: take `z_ε = (1 - ε) e_i`, `v_ε = (1 - ε * t) e_o` for fixed `t > 0` then `t ↓ 0`!
    have hfor_t : ∀ t : ℝ, 0 < t → ‖b - ξ‖ ≤ t * ‖deriv ψ e_o‖ / Real.sqrt t := by
      intro t ht
      have h_ineq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          Real.sqrt ((2 - ε) * (2 - t * ε) * t) ≤
            (‖ψ (((1 - t * ε : ℝ) : ℂ) * e_o) - b‖ / ε + ‖φ (((1 - ε : ℝ) : ℂ) * e_i) - b‖ / ε) /
              ‖ψ (((1 - t * ε : ℝ) : ℂ) * e_o) - ξ‖ := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (1 / (2 * t)) by positivity)] with ε hε
        have hε0 : 0 < ε := hε.1
        have hε1 : ε < 1 / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
        have htε1 : t * ε < 1 / 2 := by
          have : ε < 1 / (2 * t) := lt_of_lt_of_le hε.2 (min_le_right _ _)
          have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * t)).mp this
          linarith
        set zε : ℂ := ((1 - ε : ℝ) : ℂ) * e_i
        set vε : ℂ := ((1 - t * ε : ℝ) : ℂ) * e_o
        have hz_norm : ‖zε‖ = 1 - ε := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he_i, mul_one]
        have hv_norm : ‖vε‖ = 1 - t * ε := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he_o, mul_one]
        have hz_mem : zε ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right, hz_norm]; linarith
        have hv_mem : vε ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right, hv_norm]; nlinarith
        have hv_ne : vε ≠ 0 := norm_pos_iff.mp (by rw [hv_norm]; linarith)
        have h1 := hmg zε hz_mem vε hv_mem hv_ne
        have hlhs : Real.sqrt ((1 - ‖zε‖ ^ 2) * (1 - ‖vε‖ ^ 2)) =
            ε * Real.sqrt ((2 - ε) * (2 - t * ε) * t) := by
          rw [hz_norm, hv_norm]
          have hfac : (1 - (1 - ε) ^ 2) * (1 - (1 - t * ε) ^ 2) = ε ^ 2 * ((2 - ε) * (2 - t * ε) * t) := by ring
          rw [hfac, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq (le_of_lt hε0)]
        have htri : ‖ψ vε - φ zε‖ ≤ ‖ψ vε - b‖ + ‖φ zε - b‖ := by
          calc
            ‖ψ vε - φ zε‖ = ‖(ψ vε - b) - (φ zε - b)‖ := by ring_nf
            _ ≤ ‖ψ vε - b‖ + ‖φ zε - b‖ := norm_sub_le _ _
        rw [hlhs] at h1
        have h2 := le_trans h1 (div_le_div_of_nonneg_right htri (norm_nonneg _))
        have hdiv := div_le_div_of_nonneg_right h2 (le_of_lt hε0)
        rw [mul_div_cancel_left₀ _ (ne_of_gt hε0)] at hdiv
        refine le_trans hdiv (le_of_eq ?_)
        ring
      -- Pass `ε ↓ 0`!
      have hlhs_lim : Tendsto (fun ε : ℝ => Real.sqrt ((2 - ε) * (2 - t * ε) * t))
          (𝓝[>] 0) (𝓝 (2 * Real.sqrt t)) := by
        have hc : ContinuousAt (fun ε : ℝ => Real.sqrt ((2 - ε) * (2 - t * ε) * t)) 0 := by fun_prop
        have hval : Real.sqrt ((2 - (0 : ℝ)) * (2 - t * 0) * t) = 2 * Real.sqrt t := by
          have : (2 - (0 : ℝ)) * (2 - t * 0) * t = 2 ^ 2 * t := by ring
          rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hφ_slope : Tendsto (fun ε : ℝ => ‖φ (((1 - ε : ℝ) : ℂ) * e_i) - b‖ / ε) (𝓝[>] 0) (𝓝 0) := by
        have hline : HasDerivAt (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * e_i) (-e_i) (0 : ℝ) := by
          have h1 : HasDerivAt (fun ε : ℝ => ((1 - ε : ℝ) : ℂ)) (-1) (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).ofReal_comp
          simpa using h1.mul_const e_i
        have hcomp : HasDerivAt (fun ε : ℝ => φ (((1 - ε : ℝ) : ℂ) * e_i)) 0 (0 : ℝ) := by
          have hφ_at : HasFDerivAt φ (deriv φ e_i • (1 : ℂ →L[ℝ] ℂ)) (((1 - (0 : ℝ) : ℝ) : ℂ) * e_i) := by
            simpa using hφ_ext.hasDerivAt.complexToReal_fderiv
          have hc := hφ_at.comp_hasDerivAt (0 : ℝ) hline
          exact hc.congr_deriv (by simp [hdi, smul_eq_mul])
        have htend := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
        have hnorm := (continuous_norm.tendsto 0).comp (htend.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)))
        rw [norm_zero] at hnorm
        refine hnorm.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Function.comp_apply, sub_zero, zero_add, Complex.ofReal_one,
          one_mul, hφ_val, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, inv_mul_eq_div]
      have hψ_slope : Tendsto (fun ε : ℝ => ‖ψ (((1 - t * ε : ℝ) : ℂ) * e_o) - b‖ / ε)
          (𝓝[>] 0) (𝓝 (t * ‖deriv ψ e_o‖)) := by
        have hline : HasDerivAt (fun ε : ℝ => ((1 - t * ε : ℝ) : ℂ) * e_o) (-(t : ℂ) * e_o) (0 : ℝ) := by
          have h1 : HasDerivAt (fun ε : ℝ => ((1 - t * ε : ℝ) : ℂ)) (-(t : ℂ)) (0 : ℝ) := by
            simpa [mul_one] using (((hasDerivAt_id (0 : ℝ)).const_mul t).const_sub 1).ofReal_comp
          simpa using h1.mul_const e_o
        have hcomp : HasDerivAt (fun ε : ℝ => ψ (((1 - t * ε : ℝ) : ℂ) * e_o))
            (deriv ψ e_o * (-(t : ℂ) * e_o)) (0 : ℝ) := by
          have hψ_at : HasFDerivAt ψ (deriv ψ e_o • (1 : ℂ →L[ℝ] ℂ)) (((1 - t * (0 : ℝ) : ℝ) : ℂ) * e_o) := by
            simpa using hψ_ext.hasDerivAt.complexToReal_fderiv
          have hc := hψ_at.comp_hasDerivAt (0 : ℝ) hline
          exact hc.congr_deriv (by simp [smul_eq_mul])
        have htend := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
        have hnorm := (continuous_norm.tendsto _).comp (htend.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)))
        have hval : ‖deriv ψ e_o * (-(t : ℂ) * e_o)‖ = t * ‖deriv ψ e_o‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht), he_o, mul_one, mul_comm]
        rw [hval] at hnorm
        refine hnorm.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Function.comp_apply, sub_zero, zero_add, mul_zero,
          Complex.ofReal_one, one_mul, hψ_eq, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hε, inv_mul_eq_div]
      by_cases hbξ : b = ξ
      · subst hbξ; simp; positivity
      have hψ_den : Tendsto (fun ε : ℝ => ‖ψ (((1 - t * ε : ℝ) : ℂ) * e_o) - ξ‖)
          (𝓝[>] 0) (𝓝 ‖b - ξ‖) := by
        have hline : Tendsto (fun ε : ℝ => ((1 - t * ε : ℝ) : ℂ) * e_o) (𝓝[>] 0) (𝓝 e_o) := by
          have hc : Continuous (fun ε : ℝ => ((1 - t * ε : ℝ) : ℂ) * e_o) := by fun_prop
          simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        have h1 := ((hψ_ext.continuousAt.sub (continuousAt_const (y := ξ))).norm.tendsto).comp hline
        simpa only [Function.comp_def, Pi.sub_apply, hψ_eq] using h1
      have hrhs_lim := (hψ_slope.add hφ_slope).div hψ_den (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hbξ))
      have hle := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim h_ineq
      rw [add_zero] at hle
      have h1 := (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hbξ))).mp hle
      rw [le_div_iff₀ (Real.sqrt_pos.mpr ht)]
      nlinarith [Real.sqrt_nonneg t, norm_nonneg (b - ξ)]
    -- Letting `t ↓ 0` forces `‖b - ξ‖ ≤ 0`!
    have h0 : ‖b - ξ‖ ≤ 0 := by
      have htend : Tendsto (fun t : ℝ => t * ‖deriv ψ e_o‖ / Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
        have heq : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖deriv ψ e_o‖ / Real.sqrt t = Real.sqrt t * ‖deriv ψ e_o‖ := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hs : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
          field_simp [hs]
          rw [Real.sq_sqrt (le_of_lt ht)]; ring
        have hlim : Tendsto (fun t : ℝ => Real.sqrt t * ‖deriv ψ e_o‖) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
        exact hlim.congr' (heq.mono (fun _ h => h.symm))
      exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hfor_t)
    have hb0 : ‖b - ξ‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [hb0, zero_pow two_ne_zero]; positivity
  by_cases hdo : deriv ψ e_o = 0
  · -- Symmetric argument when `deriv ψ e_o = 0`: take `z_ε = (1 - t * ε) e_i`, `v_ε = (1 - ε) e_o`
    have hfor_t : ∀ t : ℝ, 0 < t → ‖b - ξ‖ ≤ t * ‖deriv φ e_i‖ / Real.sqrt t := by
      intro t ht
      have h_ineq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          Real.sqrt ((2 - t * ε) * (2 - ε) * t) ≤
            (‖ψ (((1 - ε : ℝ) : ℂ) * e_o) - b‖ / ε + ‖φ (((1 - t * ε : ℝ) : ℂ) * e_i) - b‖ / ε) /
              ‖ψ (((1 - ε : ℝ) : ℂ) * e_o) - ξ‖ := by
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 2) (1 / (2 * t)) by positivity)] with ε hε
        have hε0 : 0 < ε := hε.1
        have hε1 : ε < 1 / 2 := lt_of_lt_of_le hε.2 (min_le_left _ _)
        have htε1 : t * ε < 1 / 2 := by
          have : ε < 1 / (2 * t) := lt_of_lt_of_le hε.2 (min_le_right _ _)
          have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * t)).mp this; linarith
        set zε : ℂ := ((1 - t * ε : ℝ) : ℂ) * e_i
        set vε : ℂ := ((1 - ε : ℝ) : ℂ) * e_o
        have hz_norm : ‖zε‖ = 1 - t * ε := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he_i, mul_one]
        have hv_norm : ‖vε‖ = 1 - ε := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he_o, mul_one]
        have hz_mem : zε ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right, hz_norm]; nlinarith
        have hv_mem : vε ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right, hv_norm]; linarith
        have hv_ne : vε ≠ 0 := norm_pos_iff.mp (by rw [hv_norm]; linarith)
        have h1 := hmg zε hz_mem vε hv_mem hv_ne
        have hlhs : Real.sqrt ((1 - ‖zε‖ ^ 2) * (1 - ‖vε‖ ^ 2)) =
            ε * Real.sqrt ((2 - t * ε) * (2 - ε) * t) := by
          rw [hz_norm, hv_norm]
          have hfac : (1 - (1 - t * ε) ^ 2) * (1 - (1 - ε) ^ 2) = ε ^ 2 * ((2 - t * ε) * (2 - ε) * t) := by ring
          rw [hfac, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq (le_of_lt hε0)]
        have htri : ‖ψ vε - φ zε‖ ≤ ‖ψ vε - b‖ + ‖φ zε - b‖ := by
          calc
            ‖ψ vε - φ zε‖ = ‖(ψ vε - b) - (φ zε - b)‖ := by ring_nf
            _ ≤ ‖ψ vε - b‖ + ‖φ zε - b‖ := norm_sub_le _ _
        rw [hlhs] at h1
        have h2 := le_trans h1 (div_le_div_of_nonneg_right htri (norm_nonneg _))
        have hdiv := div_le_div_of_nonneg_right h2 (le_of_lt hε0)
        rw [mul_div_cancel_left₀ _ (ne_of_gt hε0)] at hdiv
        refine le_trans hdiv (le_of_eq ?_); ring
      have hlhs_lim : Tendsto (fun ε : ℝ => Real.sqrt ((2 - t * ε) * (2 - ε) * t))
          (𝓝[>] 0) (𝓝 (2 * Real.sqrt t)) := by
        have hc : ContinuousAt (fun ε : ℝ => Real.sqrt ((2 - t * ε) * (2 - ε) * t)) 0 := by fun_prop
        have hval : Real.sqrt ((2 - t * (0 : ℝ)) * (2 - 0) * t) = 2 * Real.sqrt t := by
          have : (2 - t * (0 : ℝ)) * (2 - 0) * t = 2 ^ 2 * t := by ring
          rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hψ_slope : Tendsto (fun ε : ℝ => ‖ψ (((1 - ε : ℝ) : ℂ) * e_o) - b‖ / ε) (𝓝[>] 0) (𝓝 0) := by
        have hline : HasDerivAt (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * e_o) (-e_o) (0 : ℝ) := by
          have h1 : HasDerivAt (fun ε : ℝ => ((1 - ε : ℝ) : ℂ)) (-1) (0 : ℝ) := by
            simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).ofReal_comp
          simpa using h1.mul_const e_o
        have hcomp : HasDerivAt (fun ε : ℝ => ψ (((1 - ε : ℝ) : ℂ) * e_o)) 0 (0 : ℝ) := by
          have hψ_at : HasFDerivAt ψ (deriv ψ e_o • (1 : ℂ →L[ℝ] ℂ)) (((1 - (0 : ℝ) : ℝ) : ℂ) * e_o) := by
            simpa using hψ_ext.hasDerivAt.complexToReal_fderiv
          have hc := hψ_at.comp_hasDerivAt (0 : ℝ) hline
          exact hc.congr_deriv (by simp [hdo, smul_eq_mul])
        have htend := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
        have hnorm := (continuous_norm.tendsto 0).comp (htend.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)))
        rw [norm_zero] at hnorm
        refine hnorm.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Function.comp_apply, sub_zero, zero_add, Complex.ofReal_one,
          one_mul, hψ_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, inv_mul_eq_div]
      have hφ_slope : Tendsto (fun ε : ℝ => ‖φ (((1 - t * ε : ℝ) : ℂ) * e_i) - b‖ / ε)
          (𝓝[>] 0) (𝓝 (t * ‖deriv φ e_i‖)) := by
        have hline : HasDerivAt (fun ε : ℝ => ((1 - t * ε : ℝ) : ℂ) * e_i) (-(t : ℂ) * e_i) (0 : ℝ) := by
          have h1 : HasDerivAt (fun ε : ℝ => ((1 - t * ε : ℝ) : ℂ)) (-(t : ℂ)) (0 : ℝ) := by
            simpa [mul_one] using (((hasDerivAt_id (0 : ℝ)).const_mul t).const_sub 1).ofReal_comp
          simpa using h1.mul_const e_i
        have hcomp : HasDerivAt (fun ε : ℝ => φ (((1 - t * ε : ℝ) : ℂ) * e_i))
            (deriv φ e_i * (-(t : ℂ) * e_i)) (0 : ℝ) := by
          have hφ_at : HasFDerivAt φ (deriv φ e_i • (1 : ℂ →L[ℝ] ℂ)) (((1 - t * (0 : ℝ) : ℝ) : ℂ) * e_i) := by
            simpa using hφ_ext.hasDerivAt.complexToReal_fderiv
          have hc := hφ_at.comp_hasDerivAt (0 : ℝ) hline
          exact hc.congr_deriv (by simp [smul_eq_mul])
        have htend := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
        have hnorm := (continuous_norm.tendsto _).comp (htend.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)))
        have hval : ‖deriv φ e_i * (-(t : ℂ) * e_i)‖ = t * ‖deriv φ e_i‖ := by
          rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht), he_i, mul_one, mul_comm]
        rw [hval] at hnorm
        refine hnorm.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Function.comp_apply, sub_zero, zero_add, mul_zero,
          Complex.ofReal_one, one_mul, hφ_val, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hε, inv_mul_eq_div]
      by_cases hbξ : b = ξ
      · subst hbξ; simp; positivity
      have hψ_den : Tendsto (fun ε : ℝ => ‖ψ (((1 - ε : ℝ) : ℂ) * e_o) - ξ‖)
          (𝓝[>] 0) (𝓝 ‖b - ξ‖) := by
        have hline : Tendsto (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * e_o) (𝓝[>] 0) (𝓝 e_o) := by
          have hc : Continuous (fun ε : ℝ => ((1 - ε : ℝ) : ℂ) * e_o) := by fun_prop
          simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
        have h1 := ((hψ_ext.continuousAt.sub (continuousAt_const (y := ξ))).norm.tendsto).comp hline
        simpa only [Function.comp_def, Pi.sub_apply, hψ_eq] using h1
      have hrhs_lim := (hψ_slope.add hφ_slope).div hψ_den (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hbξ))
      have hle := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim h_ineq
      rw [zero_add] at hle
      have h1 := (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hbξ))).mp hle
      rw [le_div_iff₀ (Real.sqrt_pos.mpr ht)]
      nlinarith [Real.sqrt_nonneg t, norm_nonneg (b - ξ)]
    have h0 : ‖b - ξ‖ ≤ 0 := by
      have htend : Tendsto (fun t : ℝ => t * ‖deriv φ e_i‖ / Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
        have heq : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖deriv φ e_i‖ / Real.sqrt t = Real.sqrt t * ‖deriv φ e_i‖ := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hs : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
          field_simp [hs]; rw [Real.sq_sqrt (le_of_lt ht)]
        have hlim : Tendsto (fun t : ℝ => Real.sqrt t * ‖deriv φ e_i‖) (𝓝[>] 0) (𝓝 0) := by
          simpa using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
        exact hlim.congr' (heq.mono (fun _ h => h.symm))
      exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin hfor_t)
    have hb0 : ‖b - ξ‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [hb0, zero_pow two_ne_zero]; positivity
  -- Main case: both `‖φ'(e_i)‖ > 0` and `‖ψ'(e_o)‖ > 0`!
  -- Set `z_ε = (1 - ε / ‖φ'(e_i)‖) e_i`, `v_ε = (1 - ε / ‖ψ'(e_o)‖) e_o` as `ε ↓ 0`!
  by_cases hbξ : b = ξ
  · subst hbξ; simp; positivity
  set ai : ℝ := ‖deriv φ e_i‖
  set ao : ℝ := ‖deriv ψ e_o‖
  have hai : 0 < ai := norm_pos_iff.mpr hdi
  have hao : 0 < ao := norm_pos_iff.mpr hdo
  have h_ineq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      Real.sqrt ((2 - ε / ai) * (2 - ε / ao) / (ai * ao)) ≤
        (‖ψ (((1 - ε / ao : ℝ) : ℂ) * e_o) - b‖ / ε + ‖φ (((1 - ε / ai : ℝ) : ℂ) * e_i) - b‖ / ε) /
          ‖ψ (((1 - ε / ao : ℝ) : ℂ) * e_o) - ξ‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (ai / 2) (ao / 2) by positivity)] with ε hε
    have hε0 : 0 < ε := hε.1
    have hε_ai : ε / ai < 1 / 2 := (div_lt_iff₀ hai).mpr (by linarith [lt_of_lt_of_le hε.2 (min_le_left _ _)])
    have hε_ao : ε / ao < 1 / 2 := (div_lt_iff₀ hao).mpr (by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)])
    set zε : ℂ := ((1 - ε / ai : ℝ) : ℂ) * e_i
    set vε : ℂ := ((1 - ε / ao : ℝ) : ℂ) * e_o
    have hz_norm : ‖zε‖ = 1 - ε / ai := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he_i, mul_one]
    have hv_norm : ‖vε‖ = 1 - ε / ao := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), he_o, mul_one]
    have hz_mem : zε ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right, hz_norm]; linarith [div_pos hε0 hai]
    have hv_mem : vε ∈ Metric.ball (0 : ℂ) 1 := by rw [Metric.mem_ball, dist_zero_right, hv_norm]; linarith [div_pos hε0 hao]
    have hv_ne : vε ≠ 0 := norm_pos_iff.mp (by rw [hv_norm]; linarith)
    have h1 := hmg zε hz_mem vε hv_mem hv_ne
    have hlhs : Real.sqrt ((1 - ‖zε‖ ^ 2) * (1 - ‖vε‖ ^ 2)) =
        ε * Real.sqrt ((2 - ε / ai) * (2 - ε / ao) / (ai * ao)) := by
      rw [hz_norm, hv_norm]
      have hfac : (1 - (1 - ε / ai) ^ 2) * (1 - (1 - ε / ao) ^ 2) =
          ε ^ 2 * ((2 - ε / ai) * (2 - ε / ao) / (ai * ao)) := by
        field_simp [ne_of_gt hai, ne_of_gt hao]; ring
      rw [hfac, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq (le_of_lt hε0)]
    have htri : ‖ψ vε - φ zε‖ ≤ ‖ψ vε - b‖ + ‖φ zε - b‖ := by
      calc
        ‖ψ vε - φ zε‖ = ‖(ψ vε - b) - (φ zε - b)‖ := by ring_nf
        _ ≤ ‖ψ vε - b‖ + ‖φ zε - b‖ := norm_sub_le _ _
    rw [hlhs] at h1
    have h2 := le_trans h1 (div_le_div_of_nonneg_right htri (norm_nonneg _))
    have hdiv := div_le_div_of_nonneg_right h2 (le_of_lt hε0)
    rw [mul_div_cancel_left₀ _ (ne_of_gt hε0)] at hdiv
    refine le_trans hdiv (le_of_eq ?_); ring
  have hlhs_lim : Tendsto (fun ε : ℝ => Real.sqrt ((2 - ε / ai) * (2 - ε / ao) / (ai * ao)))
      (𝓝[>] 0) (𝓝 (2 / Real.sqrt (ai * ao))) := by
    have hc : ContinuousAt (fun ε : ℝ => Real.sqrt ((2 - ε / ai) * (2 - ε / ao) / (ai * ao))) 0 := by fun_prop
    have hval : Real.sqrt ((2 - (0 : ℝ) / ai) * (2 - 0 / ao) / (ai * ao)) = 2 / Real.sqrt (ai * ao) := by
      have : (2 - (0 : ℝ) / ai) * (2 - 0 / ao) / (ai * ao) = 2 ^ 2 / (ai * ao) := by ring
      rw [this, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    simpa [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hφ_slope : Tendsto (fun ε : ℝ => ‖φ (((1 - ε / ai : ℝ) : ℂ) * e_i) - b‖ / ε) (𝓝[>] 0) (𝓝 1) := by
    have hline : HasDerivAt (fun ε : ℝ => ((1 - ε / ai : ℝ) : ℂ) * e_i) (-(ai⁻¹ : ℂ) * e_i) (0 : ℝ) := by
      have h1 : HasDerivAt (fun ε : ℝ => ((1 - ε / ai : ℝ) : ℂ)) (-(ai⁻¹ : ℂ)) (0 : ℝ) := by
        simpa [div_eq_mul_inv] using (((hasDerivAt_id (0 : ℝ)).div_const ai).const_sub 1).ofReal_comp
      simpa using h1.mul_const e_i
    have hcomp : HasDerivAt (fun ε : ℝ => φ (((1 - ε / ai : ℝ) : ℂ) * e_i))
        (deriv φ e_i * (-(ai⁻¹ : ℂ) * e_i)) (0 : ℝ) := by
      have hφ_at : HasFDerivAt φ (deriv φ e_i • (1 : ℂ →L[ℝ] ℂ)) (((1 - (0 : ℝ) / ai : ℝ) : ℂ) * e_i) := by
        simpa using hφ_ext.hasDerivAt.complexToReal_fderiv
      have hc := hφ_at.comp_hasDerivAt (0 : ℝ) hline
      exact hc.congr_deriv (by simp [smul_eq_mul])
    have htend := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    have hnorm := (continuous_norm.tendsto _).comp (htend.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)))
    have hval : ‖deriv φ e_i * (-(ai⁻¹ : ℂ) * e_i)‖ = 1 := by
      rw [norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hai),
        he_i, mul_one, mul_inv_cancel₀ (ne_of_gt hai)]
    rw [hval] at hnorm
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, sub_zero, zero_add, zero_div,
      Complex.ofReal_one, one_mul, hφ_val, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hε, inv_mul_eq_div]
  have hψ_slope : Tendsto (fun ε : ℝ => ‖ψ (((1 - ε / ao : ℝ) : ℂ) * e_o) - b‖ / ε) (𝓝[>] 0) (𝓝 1) := by
    have hline : HasDerivAt (fun ε : ℝ => ((1 - ε / ao : ℝ) : ℂ) * e_o) (-(ao⁻¹ : ℂ) * e_o) (0 : ℝ) := by
      have h1 : HasDerivAt (fun ε : ℝ => ((1 - ε / ao : ℝ) : ℂ)) (-(ao⁻¹ : ℂ)) (0 : ℝ) := by
        simpa [div_eq_mul_inv] using (((hasDerivAt_id (0 : ℝ)).div_const ao).const_sub 1).ofReal_comp
      simpa using h1.mul_const e_o
    have hcomp : HasDerivAt (fun ε : ℝ => ψ (((1 - ε / ao : ℝ) : ℂ) * e_o))
        (deriv ψ e_o * (-(ao⁻¹ : ℂ) * e_o)) (0 : ℝ) := by
      have hψ_at : HasFDerivAt ψ (deriv ψ e_o • (1 : ℂ →L[ℝ] ℂ)) (((1 - (0 : ℝ) / ao : ℝ) : ℂ) * e_o) := by
        simpa using hψ_ext.hasDerivAt.complexToReal_fderiv
      have hc := hψ_at.comp_hasDerivAt (0 : ℝ) hline
      exact hc.congr_deriv (by simp [smul_eq_mul])
    have htend := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
    have hnorm := (continuous_norm.tendsto _).comp (htend.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx)))
    have hval : ‖deriv ψ e_o * (-(ao⁻¹ : ℂ) * e_o)‖ = 1 := by
      rw [norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hao),
        he_o, mul_one, mul_inv_cancel₀ (ne_of_gt hao)]
    rw [hval] at hnorm
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Function.comp_apply, sub_zero, zero_add, zero_div,
      Complex.ofReal_one, one_mul, hψ_eq, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hε, inv_mul_eq_div]
  have hψ_den : Tendsto (fun ε : ℝ => ‖ψ (((1 - ε / ao : ℝ) : ℂ) * e_o) - ξ‖) (𝓝[>] 0) (𝓝 ‖b - ξ‖) := by
    have hline : Tendsto (fun ε : ℝ => ((1 - ε / ao : ℝ) : ℂ) * e_o) (𝓝[>] 0) (𝓝 e_o) := by
      have hc : Continuous (fun ε : ℝ => ((1 - ε / ao : ℝ) : ℂ) * e_o) := by fun_prop
      simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have h1 := ((hψ_ext.continuousAt.sub (continuousAt_const (y := ξ))).norm.tendsto).comp hline
    simpa only [Function.comp_def, Pi.sub_apply, hψ_eq] using h1
  have hrhs_lim := (hψ_slope.add hφ_slope).div hψ_den (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hbξ))
  have hle := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim h_ineq
  have h2_eq : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h2_eq, div_le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hai hao))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hbξ))] at hle
  have hsqrt_ge : ‖b - ξ‖ ≤ Real.sqrt (ai * ao) := by linarith
  calc
    ‖b - ξ‖ ^ 2 ≤ (Real.sqrt (ai * ao)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsqrt_ge 2
    _ = ai * ao := Real.sq_sqrt (le_of_lt (mul_pos hai hao))

/-! ### Part 4: Harmonic Maximum Principle, Odd Schwarz Reflection & Corollary 2.2 -/

private lemma harmonic_le_zero_of_boundary {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {u : ℂ → ℝ}
    (hu_harm : InnerProductSpace.HarmonicOnNhd u Ω)
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_bdry : ∀ w ∈ frontier Ω, u w ≤ 0) :
    ∀ w ∈ Ω, u w ≤ 0 := by
  intro w₀ hw₀
  by_contra hpos
  push Not at hpos
  have hcl_comp : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  obtain ⟨zmax, hzmax_cl, hzmax_max⟩ :=
    hcl_comp.exists_isMaxOn ⟨w₀, subset_closure hw₀⟩ hu_cont
  set M : ℝ := u zmax
  have hM_pos : 0 < M := lt_of_lt_of_le hpos (hzmax_max (subset_closure hw₀))
  have hzmax_in : zmax ∈ Ω := by
    by_contra hnot
    have hfront : zmax ∈ frontier Ω := ⟨hzmax_cl, by rwa [hΩ_open.interior_eq]⟩
    linarith [hu_bdry zmax hfront]
  set C : Set ℂ := connectedComponentIn Ω zmax
  have hC_open : IsOpen C := hΩ_open.connectedComponentIn
  have hC_conn : IsConnected C := ⟨⟨zmax, mem_connectedComponentIn hzmax_in⟩, isPreconnected_connectedComponentIn⟩
  have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω zmax
  -- `{z ∈ C | u z = M}` is both open and closed in `C`, hence equals `C`!
  have hS_open : IsOpen {z ∈ C | u z = M} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzC, huz⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hC_open z hzC
    have hharm_ball : InnerProductSpace.HarmonicOnNhd u (Metric.ball z r) :=
      hu_harm.mono (hball.trans hC_sub)
    obtain ⟨F, hF_an, hF_re⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hharm_ball
    have hmax_exp : IsMaxOn (norm ∘ fun w => Complex.exp (F w)) (Metric.ball z r) z := by
      intro w hw
      show ‖Complex.exp (F w)‖ ≤ ‖Complex.exp (F z)‖
      have hw' : (F w).re = u w := hF_re hw
      have hz' : (F z).re = u z := hF_re (Metric.mem_ball_self hr)
      rw [Complex.norm_exp, Complex.norm_exp, hw', hz', huz]
      exact Real.exp_le_exp.mpr (hzmax_max (subset_closure (hC_sub (hball hw))))
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball z r).isPreconnected Metric.isOpen_ball
      (hF_an.cexp.differentiableOn) (Metric.mem_ball_self hr) hmax_exp
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z hr) (fun w hw => ⟨hball hw, ?_⟩)
    have h1 := congr_arg (fun c : ℂ => Real.log ‖c‖) (hconst hw)
    simp only [Function.const_apply, Complex.norm_exp, Real.log_exp, hF_re hw, hF_re (Metric.mem_ball_self hr), huz] at h1
    exact h1
  have hS_compl_open : IsOpen {z ∈ C | u z ≠ M} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzC, huz⟩
    have hc : ContinuousAt u z := (hu_cont z (subset_closure (hC_sub hzC))).continuousAt
      (Filter.mem_of_superset (hΩ_open.mem_nhds (hC_sub hzC)) subset_closure)
    exact Filter.inter_mem (hC_open.mem_nhds hzC) (hc.eventually_ne huz)
  have hC_const : ∀ z ∈ C, u z = M := by
    intro z hzC
    by_contra hne
    have hcov : C ⊆ {w ∈ C | u w = M} ∪ {w ∈ C | u w ≠ M} := fun w hw => by
      by_cases h : u w = M <;> [exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩]
    rcases hC_conn.isPreconnected _ _ hS_open hS_compl_open hcov
        ⟨zmax, mem_connectedComponentIn hzmax_in, mem_connectedComponentIn hzmax_in, rfl⟩
        ⟨z, hzC, hzC, hne⟩ with ⟨w, _, ⟨_, h1⟩, ⟨_, h2⟩⟩
    exact h2 h1
  -- `frontier C` is nonempty (since `C` is nonempty and bounded in `ℂ`) and contained in `frontier Ω`!
  have hC_bdd : Bornology.IsBounded C := hΩ_bdd.subset hC_sub
  have hfront_ne : (frontier C).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hclopen : IsClopen C :=
      ⟨isClosed_of_closure_subset (fun x hx => by
        by_contra hnot
        have hxf : x ∈ frontier C := ⟨hx, fun hi => hnot (interior_subset hi)⟩
        rw [hempty] at hxf; exact hxf), hC_open⟩
    have hC_univ : C = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hC_conn.nonempty.ne_empty
    obtain ⟨R, hR⟩ := hC_bdd.subset_closedBall (0 : ℂ)
    have hbig : ((max R 0 + 1 : ℝ) : ℂ) ∈ C := by rw [hC_univ]; trivial
    have hle : ‖((max R 0 + 1 : ℝ) : ℂ)‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hbig
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith [le_max_left R 0]
  obtain ⟨b, hb_front⟩ := hfront_ne
  have hb_clΩ : b ∈ closure Ω := closure_mono hC_sub hb_front.1
  have hb_notin_Ω : b ∉ Ω := by
    intro hbΩ
    -- If `b ∈ Ω`, then a small ball around `b` lies in `Ω` and meets `C`, so `b ∈ C = interior C`, contradicting `b ∈ frontier C`!
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ_open b hbΩ
    obtain ⟨y, hyC, hy_dist⟩ := Metric.mem_closure_iff.mp hb_front.1 r hr
    have hy_ball : y ∈ Metric.ball b r := by rw [Metric.mem_ball, dist_comm]; exact hy_dist
    have hball_conn : IsPreconnected (Metric.ball b r) := (convex_ball b r).isPreconnected
    have hU_conn : IsPreconnected (C ∪ Metric.ball b r) :=
      hC_conn.isPreconnected.union y hyC hy_ball hball_conn
    have hbC : b ∈ C :=
      hU_conn.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hzmax_in))
        (union_subset hC_sub hball) (Or.inr (Metric.mem_ball_self hr))
    exact hb_front.2 (by rwa [hC_open.interior_eq])
  have hb_frontΩ : b ∈ frontier Ω := ⟨hb_clΩ, by rwa [hΩ_open.interior_eq]⟩
  have hub_eq : u b = M := by
    have hlim : Tendsto u (𝓝[C] b) (𝓝 (u b)) :=
      (hu_cont b hb_clΩ).mono_left (nhdsWithin_mono b (hC_sub.trans subset_closure))
    haveI : (𝓝[C] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb_front.1
    have hconst_lim : Tendsto u (𝓝[C] b) (𝓝 M) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz => (hC_const z hz).symm))
    exact tendsto_nhds_unique hlim hconst_lim
  linarith [hu_bdry b hb_frontΩ]

/-- Odd Schwarz reflection across the imaginary axis on a half-disc `B(0, η) ∩ {Re u > 0}`:
    for a harmonic function `h` on the half-disc that is continuous up to its closure and vanishes
    on `Re u = 0`, the right-hand radial derivative at `0` exists and equals the explicit
    semicircle Poisson integral `(2 / (π η)) ∫_{-π/2}^{π/2} cos θ * h(η e^{i θ}) dθ`. -/
private lemma odd_reflection_radial_deriv_eq_semicircle_integral {η : ℝ} (hη : 0 < η)
    {h : ℂ → ℝ}
    (hh_harm : InnerProductSpace.HarmonicOnNhd h (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}))
    (hh_cont : ContinuousOn h (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}))
    (hh_zero : ∀ y : ℝ, |y| ≤ η → h ((y : ℂ) * Complex.I) = 0) :
    Tendsto (fun t : ℝ => h (t : ℂ) / t) (𝓝[>] 0)
      (𝓝 ((2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
  let htilde : ℂ → ℝ := fun u => if 0 ≤ u.re then h u else -h (-star u)
  have htilde_odd : ∀ u : ℂ, ‖u‖ ≤ η → htilde (-star u) = -htilde u := by
    intro u hu
    dsimp [htilde]
    rcases lt_trichotomy u.re 0 with hlt | heq | hgt
    · rw [if_pos (by linarith), if_neg (not_le.mpr hlt), neg_neg]
    · set y : ℝ := u.im
      have hu_im : u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [heq, y]
      have hneg_im : -(starRingEnd ℂ) u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [heq, y]
      have hle : |y| ≤ η := le_trans (Complex.abs_im_le_norm u) hu
      rw [if_pos (by linarith), if_pos (by linarith), hneg_im, hu_im, hh_zero y hle, neg_zero]
    · rw [if_neg (by linarith), if_pos (le_of_lt hgt)]
      have hinv : -(starRingEnd ℂ) (-(starRingEnd ℂ) u) = u := by simp
      rw [hinv]
  have htilde_cont : ContinuousOn htilde (Metric.closedBall 0 η) := by
    have hleft_cl : IsClosed (Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 ≤ u.re}) :=
      Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re)
    have hright_cl : IsClosed (Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | u.re ≤ 0}) :=
      Metric.isClosed_closedBall.inter (isClosed_le Complex.continuous_re continuous_const)
    have hright_cont : ContinuousOn (fun u => -h (-star u)) (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      refine (hh_cont.comp (Complex.continuous_conj.neg).continuousOn ?_).neg
      intro u hu
      refine ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1, ?_⟩
      change 0 ≤ (-star u).re
      simp only [Complex.neg_re, Complex.star_def, Complex.conj_re]
      have hu2 : u.re ≤ 0 := hu.2
      linarith
    have hcov : Metric.closedBall (0 : ℂ) η =
        (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) ∪ (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      ext u; constructor
      · intro hu; rcases le_total 0 u.re with h1 | h2 <;> [exact Or.inl ⟨hu, h1⟩; exact Or.inr ⟨hu, h2⟩]
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have h1 : ContinuousOn htilde (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) :=
      hh_cont.congr (fun u hu => by dsimp [htilde]; rw [if_pos (show 0 ≤ u.re from hu.2)])
    have h2 : ContinuousOn htilde (Metric.closedBall 0 η ∩ {u : ℂ | u.re ≤ 0}) := by
      refine hright_cont.congr (fun u hu => ?_)
      dsimp [htilde]
      split_ifs with h0
      · have hre0 : u.re = 0 := le_antisymm hu.2 h0
        set y : ℝ := u.im
        have hu_im : u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0, y]
        have hneg_im : -(starRingEnd ℂ) u = (y : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre0, y]
        have hle : |y| ≤ η := le_trans (Complex.abs_im_le_norm u)
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1)
        rw [hneg_im, hu_im, hh_zero y hle, neg_zero]
      · rfl
    rw [hcov]
    exact h1.union_of_isClosed h2 hleft_cl hright_cl
  -- Poisson integral `P(u)` of `htilde` on `ball 0 η`
  let P : ℂ → ℝ := fun u =>
    if u ∈ Metric.ball (0 : ℂ) η then Real.circleAverage (poissonKernel 0 u • htilde) 0 η else htilde u
  have htilde_ci : CircleIntegrable (fun z : ℂ => (htilde z : ℂ)) 0 η :=
    (Complex.continuous_ofReal.comp_continuousOn
      (htilde_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable (le_of_lt hη)
  have hP_harm : InnerProductSpace.HarmonicOnNhd P (Metric.ball 0 η) := by
    let F : ℂ → ℂ := fun u =>
      Real.circleAverage (fun z => herglotzRieszKernel 0 u z • (htilde z : ℂ)) 0 η
    have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 η) :=
      (differentiableOn_circleAverage_herglotzRieszKernel_smul htilde_ci).mono (fun w hw => by
        rw [Set.mem_compl_iff, Metric.mem_sphere, dist_zero_right, abs_of_pos hη]
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact ne_of_lt hw)
    have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 η) := hF_diff.analyticOnNhd Metric.isOpen_ball
    intro u hu
    have hev : P =ᶠ[𝓝 u] fun w => (F w).re := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) (fun w hw => ?_)
      dsimp only [P, F]
      rw [if_pos hw, re_circleAverage_herglotzRieszKernel_smul
        ((htilde_cont.mono Metric.sphere_subset_closedBall).circleIntegrable (le_of_lt hη))
        (by rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hη]; rw [Metric.mem_ball, dist_zero_right] at hw; exact ne_of_lt hw)]
      refine Real.circleAverage_congr_sphere (fun z _ => ?_)
      simp [poissonKernel_eq_re_herglotzRieszKernel]
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hF_an u hu).harmonicAt_re
  -- Symmetry `P (-star u) = -P u` on `ball 0 η`, hence `P (i y) = 0` for `|y| < η`
  have hP_odd : ∀ u ∈ Metric.ball (0 : ℂ) η, P (-star u) = -P u := by
    intro u hu
    have hu_neg : -(starRingEnd ℂ) u ∈ Metric.ball (0 : ℂ) η := by
      simpa [Metric.mem_ball, dist_zero_right] using hu
    dsimp [P]
    rw [if_pos hu_neg, if_pos hu]
    simp only [Real.circleAverage, smul_eq_mul, Pi.mul_apply]
    rw [← mul_neg, ← intervalIntegral.integral_neg]
    congr 1
    -- Change of variables `θ ↦ π - θ` on `[0, 2π]` sends `circleMap 0 η θ ↦ -star (circleMap 0 η θ)`!
    have hper : Function.Periodic
        (fun θ : ℝ => poissonKernel 0 (-star u) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) (2 * Real.pi) := by
      intro θ
      have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
      have hcm : circleMap 0 η (θ + 2 * Real.pi) = circleMap 0 η θ := by
        simp only [circleMap, h1]
      dsimp only; rw [hcm]
    have href : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (-star u) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (-star u) (circleMap 0 η (Real.pi - θ)) * htilde (circleMap 0 η (Real.pi - θ)) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun φ : ℝ => poissonKernel 0 (-star u) (circleMap 0 η φ) * htilde (circleMap 0 η φ)) Real.pi
        (a := 0) (b := 2 * Real.pi)
      have h2 : Real.pi - 2 * Real.pi = -Real.pi := by ring
      have h3 : Real.pi - 0 = Real.pi := by ring
      rw [h2, h3] at h1
      have h4 := hper.intervalIntegral_add_eq (-Real.pi) 0
      have h5 : -Real.pi + 2 * Real.pi = Real.pi := by ring
      have h6 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
      rw [h5, h6] at h4
      linarith [h1, h4]
    simp only [Complex.star_def] at href
    rw [href]
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    have hcm_ref : circleMap 0 η (Real.pi - θ) = -star (circleMap 0 η θ) := by
      simp only [circleMap, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal]
      have hexp : Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) =
          -starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
        simp [map_mul, Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv, Complex.exp_neg]
      rw [hexp]; ring
    have hcm_norm : ‖circleMap 0 η θ‖ = η := by simp [abs_of_pos hη]
    rw [hcm_ref, htilde_odd (circleMap 0 η θ) (le_of_eq hcm_norm)]
    have hpk : poissonKernel 0 (-star u) (-star (circleMap 0 η θ)) = poissonKernel 0 u (circleMap 0 η θ) := by
      simp only [poissonKernel_def, sub_zero, norm_neg, norm_star]
      have hsub : -star (circleMap 0 η θ) - -star u = -star (circleMap 0 η θ - u) := by
        simp [map_sub]; ring
      rw [hsub, norm_neg, norm_star]
    simp only [Complex.star_def] at hpk ⊢
    rw [hpk]; ring
  have hP_imag_zero : ∀ y : ℝ, |y| < η → P ((y : ℂ) * Complex.I) = 0 := by
    intro y hy
    have hmem : (y : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) η := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one]; exact hy
    have hself : -star ((y : ℂ) * Complex.I) = (y : ℂ) * Complex.I := by
      simp [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have h1 := hP_odd ((y : ℂ) * Complex.I) hmem
    rw [hself] at h1
    linarith
  -- Boundary continuity of `P` on `closedBall 0 η`: standard approximate-identity estimate for `poissonKernel`
  have hP_cont : ContinuousOn P (Metric.closedBall 0 η) := by
    intro ζ hζ
    by_cases hζ_in : ζ ∈ Metric.ball (0 : ℂ) η
    · exact ((hP_harm ζ hζ_in).1.continuousAt).continuousWithinAt
    · have hζ_sph : ζ ∈ Metric.sphere (0 : ℂ) η := by
        rw [Metric.mem_closedBall, dist_zero_right] at hζ
        rw [Metric.mem_ball, dist_zero_right] at hζ_in
        rw [Metric.mem_sphere, dist_zero_right]; linarith
      have hPζ : P ζ = htilde ζ := by dsimp [P]; rw [if_neg hζ_in]
      obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) η).image_of_continuousOn htilde_cont).isBounded.subset_closedBall (0 : ℝ)
      have hM_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) η, |htilde z| ≤ max M 1 := fun z hz =>
        le_trans (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨z, hz, rfl⟩) (le_max_left _ _)
      rw [ContinuousWithinAt, hPζ, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp (htilde_cont ζ hζ) (ε / 2) (half_pos hε)
      have hδ_rad : 0 < min (δ / 2) (ε * (δ / 2) ^ 2 / (16 * η * max M 1)) := by
        refine lt_min (half_pos hδ) (div_pos (by positivity) ?_)
        have : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        positivity
      refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds ζ hδ_rad)) ?_
      rintro u ⟨hu_cb, hu_near⟩
      by_cases hu_ball : u ∈ Metric.ball (0 : ℂ) η
      · have hpk_cont : ContinuousOn (poissonKernel 0 u) (Metric.sphere 0 η) := by
          have heq : poissonKernel 0 u = fun z => (‖z‖ ^ 2 - ‖u‖ ^ 2) / ‖z - u‖ ^ 2 := by
            ext z; simp [poissonKernel_def]
          rw [heq]
          refine ((continuousOn_id.norm.pow 2).sub continuousOn_const).div
            ((continuousOn_id.sub continuousOn_const).norm.pow 2) (fun z hz => ?_)
          have hzu : z - u ≠ 0 := by
            intro h0
            have h1 : z = u := sub_eq_zero.mp h0
            rw [Metric.mem_sphere, dist_zero_right] at hz
            rw [Metric.mem_ball, dist_zero_right] at hu_ball
            rw [h1] at hz; linarith
          exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hzu)
        have hpk_one : Real.circleAverage (poissonKernel 0 u) 0 η = 1 := by
          have h1 := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
            (f := fun _ : ℂ => (1 : ℝ)) (c := 0) (R := η) (InnerProductSpace.harmonicOnNhd_const 1) hu_ball
          have heq : (poissonKernel 0 u • fun _ : ℂ => (1 : ℝ)) = poissonKernel 0 u := funext fun _ => mul_one _
          rw [heq] at h1
          exact h1
        have hdiff : P u - htilde ζ =
            Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η := by
          dsimp [P]; rw [if_pos hu_ball]
          have hci1 : CircleIntegrable (fun z => poissonKernel 0 u z * htilde z) 0 η :=
            (hpk_cont.mul (htilde_cont.mono Metric.sphere_subset_closedBall)).circleIntegrable (le_of_lt hη)
          have hci2 : CircleIntegrable (fun z => poissonKernel 0 u z * htilde ζ) 0 η :=
            (hpk_cont.mul continuousOn_const).circleIntegrable (le_of_lt hη)
          have hsub : Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η =
              Real.circleAverage (fun z => poissonKernel 0 u z * htilde z) 0 η -
                Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η := by
            have heq : (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) =
                (fun z => poissonKernel 0 u z * htilde z) - (fun z => poissonKernel 0 u z * htilde ζ) := by
              ext z; simp [mul_sub]
            rw [heq, Real.circleAverage_sub hci1 hci2]
          have hconst : Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η = htilde ζ := by
            have h1 : Real.circleAverage (fun z => poissonKernel 0 u z * htilde ζ) 0 η =
                Real.circleAverage (poissonKernel 0 u) 0 η * htilde ζ := by
              simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_mul_const]
              ring
            rw [h1, hpk_one, one_mul]
          change Real.circleAverage (fun z => poissonKernel 0 u z * htilde z) 0 η - htilde ζ = _
          linarith [hsub, hconst]
        rw [Real.dist_eq, hdiff]
        have hu_norm_lt : ‖u‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hu_ball
        have hu_dist_δ : ‖u - ζ‖ < δ / 2 := by
          have := Metric.ball_subset_ball (min_le_left _ _) hu_near
          simpa [Metric.mem_ball, dist_eq_norm] using this
        have hu_dist_eps : ‖u - ζ‖ < ε * (δ / 2) ^ 2 / (16 * η * max M 1) := by
          have := Metric.ball_subset_ball (min_le_right _ _) hu_near
          simpa [Metric.mem_ball, dist_eq_norm] using this
        have hptwise : ∀ z ∈ Metric.sphere (0 : ℂ) η,
            |poissonKernel 0 u z * (htilde z - htilde ζ)| ≤
              poissonKernel 0 u z * (ε / 2) + (ε / 4) := by
          intro z hz
          have hz_norm : ‖z‖ = η := by simpa [Metric.mem_sphere, dist_zero_right] using hz
          have hpk_nn : 0 ≤ poissonKernel 0 u z := by
            simp only [poissonKernel_def, sub_zero, hz_norm]
            exact div_nonneg (by nlinarith [norm_nonneg u]) (sq_nonneg _)
          rw [abs_mul, abs_of_nonneg hpk_nn]
          by_cases hclose : dist z ζ < δ
          · have hlt := hδ_cont (Metric.sphere_subset_closedBall hz) hclose
            rw [Real.dist_eq] at hlt
            have h1 : poissonKernel 0 u z * |htilde z - htilde ζ| ≤ poissonKernel 0 u z * (ε / 2) :=
              mul_le_mul_of_nonneg_left (le_of_lt hlt) hpk_nn
            linarith
          · push Not at hclose
            have hzu_ge : δ / 2 ≤ ‖z - u‖ := by
              rw [dist_eq_norm] at hclose
              have htri : ‖z - ζ‖ ≤ ‖z - u‖ + ‖u - ζ‖ := by
                calc ‖z - ζ‖ = ‖(z - u) + (u - ζ)‖ := by ring_nf
                  _ ≤ ‖z - u‖ + ‖u - ζ‖ := norm_add_le _ _
              linarith
            have hpk_small : poissonKernel 0 u z ≤ 2 * η * ‖u - ζ‖ / (δ / 2) ^ 2 := by
              simp only [poissonKernel_def, sub_zero, hz_norm]
              have hnum : η ^ 2 - ‖u‖ ^ 2 ≤ 2 * η * ‖u - ζ‖ := by
                have h1 : η - ‖u‖ ≤ ‖u - ζ‖ := by
                  have := norm_sub_norm_le ζ u
                  rw [show ‖ζ‖ = η by simpa [Metric.mem_sphere, dist_zero_right] using hζ_sph, norm_sub_rev] at this
                  exact this
                nlinarith [norm_nonneg u, hη]
              exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos (half_pos hδ))
                (pow_le_pow_left₀ (le_of_lt (half_pos hδ)) hzu_ge 2)
            have hdiff_le : |htilde z - htilde ζ| ≤ 2 * max M 1 := by
              have h1 := hM_bound z (Metric.sphere_subset_closedBall hz)
              have h2 := hM_bound ζ hζ
              have := abs_sub (htilde z) (htilde ζ)
              linarith
            have hprod_le : poissonKernel 0 u z * |htilde z - htilde ζ| ≤ ε / 4 := by
              have hMpos : (0 : ℝ) < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
              have hlt1 := (lt_div_iff₀ (by positivity : 0 < 16 * η * max M 1)).mp hu_dist_eps
              calc
                poissonKernel 0 u z * |htilde z - htilde ζ|
                    ≤ (2 * η * ‖u - ζ‖ / (δ / 2) ^ 2) * (2 * max M 1) :=
                      mul_le_mul hpk_small hdiff_le (abs_nonneg _) (by positivity)
                _ = (4 * η * max M 1 * ‖u - ζ‖) / (δ / 2) ^ 2 := by ring
                _ ≤ ε / 4 := by
                      rw [div_le_div_iff₀ (sq_pos_of_pos (half_pos hδ)) (by norm_num : (0 : ℝ) < 4)]
                      linarith
            linarith [mul_nonneg hpk_nn (le_of_lt (half_pos hε))]
        have havg_le : |Real.circleAverage (fun z => poissonKernel 0 u z * (htilde z - htilde ζ)) 0 η| ≤
            Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2) + (ε / 4)) 0 η := by
          simp only [Real.circleAverage, smul_eq_mul]
          have h2pi : (0 : ℝ) < (2 * Real.pi)⁻¹ := inv_pos.mpr (by positivity)
          rw [abs_mul, abs_of_pos h2pi]
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt h2pi)
          refine le_trans (intervalIntegral.abs_integral_le_integral_abs (by positivity)) ?_
          have hc : Continuous (fun θ : ℝ => circleMap 0 η θ) := by fun_prop
          have hcm_sph : ∀ θ : ℝ, circleMap 0 η θ ∈ Metric.sphere (0 : ℂ) η := fun θ => by simp [abs_of_pos hη]
          have hpk_c : Continuous (fun θ : ℝ => poissonKernel 0 u (circleMap 0 η θ)) :=
            hpk_cont.comp_continuous hc hcm_sph
          have hh_c : Continuous (fun θ : ℝ => htilde (circleMap 0 η θ)) :=
            (htilde_cont.mono Metric.sphere_subset_closedBall).comp_continuous hc hcm_sph
          refine intervalIntegral.integral_mono_on (by positivity)
            ((hpk_c.mul (hh_c.sub continuous_const)).abs.intervalIntegrable _ _)
            (((hpk_c.mul continuous_const).add continuous_const).intervalIntegrable _ _)
            (fun θ _ => hptwise _ (hcm_sph θ))
        have havg_val : Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2) + (ε / 4)) 0 η =
            ε / 2 + ε / 4 := by
          have hci_pk : CircleIntegrable (fun z => poissonKernel 0 u z * (ε / 2)) 0 η :=
            (hpk_cont.mul continuousOn_const).circleIntegrable (le_of_lt hη)
          change Real.circleAverage ((fun z => poissonKernel 0 u z * (ε / 2)) + fun _ => ε / 4) 0 η = _
          rw [Real.circleAverage_add hci_pk (circleIntegrable_const (ε / 4) 0 η)]
          have h1 : Real.circleAverage (fun z => poissonKernel 0 u z * (ε / 2)) 0 η =
              Real.circleAverage (poissonKernel 0 u) 0 η * (ε / 2) := by
            simp only [Real.circleAverage, smul_eq_mul, intervalIntegral.integral_mul_const]; ring
          rw [h1, hpk_one, one_mul, Real.circleAverage_const]
        linarith [havg_le, havg_val]
      · have hPu : P u = htilde u := by dsimp [P]; rw [if_neg hu_ball]
        rw [hPu]
        have hu_δ : dist u ζ < δ := lt_trans (lt_of_lt_of_le (Metric.mem_ball.mp hu_near) (min_le_left _ _)) (half_lt_self hδ)
        exact lt_trans (hδ_cont hu_cb hu_δ) (half_lt_self hε)
  -- Identify `P = h` on the half-disc `Ω_+ = ball 0 η ∩ {Re u > 0}` by `harmonic_le_zero_of_boundary`!
  set Ωp : Set ℂ := Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}
  have hΩp_open : IsOpen Ωp := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hΩp_bdd : Bornology.IsBounded Ωp := Metric.isBounded_ball.subset inter_subset_left
  have hcl_sub : closure Ωp ⊆ Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re} :=
    closure_minimal (fun u hu => ⟨Metric.ball_subset_closedBall hu.1, le_of_lt (show 0 < u.re from hu.2)⟩)
      (Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_re))
  have hfront_eq : ∀ w ∈ frontier Ωp, P w = h w := by
    intro w hw
    have hw_cl := hcl_sub hw.1
    by_cases hw_ball : w ∈ Metric.ball (0 : ℂ) η
    · have hw_re0 : w.re = 0 := by
        have hnot_pos : ¬ 0 < w.re := fun hpos => hw.2 (by rw [hΩp_open.interior_eq]; exact ⟨hw_ball, hpos⟩)
        have hw2 : 0 ≤ w.re := hw_cl.2
        linarith
      have hw_im : w = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hw_re0]
      have hw_im_lt : |w.im| < η := by
        have := Complex.abs_im_le_norm w
        rw [Metric.mem_ball, dist_zero_right] at hw_ball; linarith
      rw [hw_im, hP_imag_zero w.im hw_im_lt, hh_zero w.im (le_of_lt hw_im_lt)]
    · dsimp [P]; rw [if_neg hw_ball]; dsimp [htilde]; rw [if_pos (show 0 ≤ w.re from hw_cl.2)]
  have hP_eq_h : ∀ u ∈ Ωp, P u = h u := by
    have h1 := harmonic_le_zero_of_boundary hΩp_open hΩp_bdd
      ((hP_harm.mono inter_subset_left).sub hh_harm)
      ((hP_cont.mono (hcl_sub.trans inter_subset_left)).sub (hh_cont.mono hcl_sub))
      (fun w hw => by simp [hfront_eq w hw])
    have h2 := harmonic_le_zero_of_boundary hΩp_open hΩp_bdd
      (hh_harm.sub (hP_harm.mono inter_subset_left))
      ((hh_cont.mono hcl_sub).sub (hP_cont.mono (hcl_sub.trans inter_subset_left)))
      (fun w hw => by simp [hfront_eq w hw])
    intro u hu
    have ha := h1 u hu
    have hb := h2 u hu
    simp only [Pi.sub_apply] at ha hb
    linarith
  -- Compute radial derivative `h t / t = P t / t` as `t ↓ 0` directly from `poissonKernel`!
  have hslope_eq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      h (t : ℂ) / t = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((2 * η * Real.cos θ - 2 * t) / (η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2)) *
          htilde (circleMap 0 η θ) := by
    filter_upwards [Ioo_mem_nhdsGT hη] with t ht
    have ht_mem : (t : ℂ) ∈ Ωp := by
      refine ⟨?_, by simp [ht.1]⟩
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht.1)]
      exact ht.2
    rw [← hP_eq_h (t : ℂ) ht_mem]
    have hP0 : P 0 = 0 := by simpa using hP_imag_zero 0 (by simpa using hη)
    have hP0_avg : Real.circleAverage htilde 0 η = 0 := by
      have h1 : P 0 = Real.circleAverage (poissonKernel 0 0 • htilde) 0 η := by
        dsimp [P]; rw [if_pos (Metric.mem_ball_self hη)]
      rw [hP0] at h1
      have hpk0 : ∀ z ∈ Metric.sphere (0 : ℂ) η, poissonKernel 0 0 z = 1 := fun z hz => by
        have hz_norm : ‖z‖ = η := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        simp [poissonKernel_def, hz_norm, ne_of_gt hη]
      have hcongr := Real.circleAverage_congr_sphere (c := 0) (R := η)
        (f₁ := poissonKernel 0 0 • htilde) (f₂ := htilde) (fun z hz => by
          rw [abs_of_pos hη] at hz; simp [hpk0 z hz])
      rw [hcongr] at h1
      exact h1.symm
    dsimp [P]; rw [if_pos ht_mem.1]
    simp only [Real.circleAverage, smul_eq_mul, Pi.mul_apply] at hP0_avg ⊢
    have hsub_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), htilde (circleMap 0 η θ) = 0 := by
      have h2pi : (2 * Real.pi : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
      exact (mul_eq_zero.mp hP0_avg).resolve_left h2pi
    have hci1 : IntervalIntegrable (fun θ : ℝ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ) * htilde (circleMap 0 η θ))
        volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ _ _
      have hc : Continuous (fun θ : ℝ => circleMap 0 η θ) := by fun_prop
      have hpk_c : Continuous (fun θ : ℝ => poissonKernel 0 (t : ℂ) (circleMap 0 η θ)) := by
        simp only [poissonKernel_def, sub_zero]
        refine ((hc.norm.pow 2).sub continuous_const).div ((hc.sub continuous_const).norm.pow 2) (fun θ => ?_)
        have hne : circleMap 0 η θ - (t : ℂ) ≠ 0 := by
          intro h0
          have h1 : ‖circleMap 0 η θ‖ = ‖(t : ℂ)‖ := congr_arg norm (sub_eq_zero.mp h0)
          simp [abs_of_pos hη, Real.norm_of_nonneg (le_of_lt ht.1)] at h1; linarith [ht.2]
        exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
      exact hpk_c.mul ((htilde_cont.mono Metric.sphere_subset_closedBall).comp_continuous hc (fun θ => by simp [abs_of_pos hη]))
    have hci2 : IntervalIntegrable (fun θ : ℝ => htilde (circleMap 0 η θ)) volume 0 (2 * Real.pi) :=
      ((htilde_cont.mono Metric.sphere_subset_closedBall).comp_continuous (by fun_prop)
        (fun θ => by simp [abs_of_pos hη])).intervalIntegrable _ _
    have hrew : ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        poissonKernel 0 (t : ℂ) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) / t =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((poissonKernel 0 (t : ℂ) (circleMap 0 η θ) - 1) / t) * htilde (circleMap 0 η θ) := by
      have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          poissonKernel 0 (t : ℂ) (circleMap 0 η θ) * htilde (circleMap 0 η θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (poissonKernel 0 (t : ℂ) (circleMap 0 η θ) - 1) * htilde (circleMap 0 η θ) := by
        have h2 := intervalIntegral.integral_sub hci1 hci2
        rw [hsub_int, sub_zero] at h2
        rw [← h2]
        refine intervalIntegral.integral_congr (fun θ _ => by ring)
      rw [h1, mul_div_assoc, ← intervalIntegral.integral_div]
      congr 1
      refine intervalIntegral.integral_congr (fun θ _ => by ring)
    rw [hrew]
    congr 1
    refine intervalIntegral.integral_congr (fun θ _ => ?_)
    congr 1
    have hnorm_cm : ‖circleMap 0 η θ‖ = η := by simp [abs_of_pos hη]
    have hnorm_t : ‖(t : ℂ)‖ = t := by simp [Real.norm_of_nonneg (le_of_lt ht.1)]
    have hden_eq : ‖circleMap 0 η θ - (t : ℂ)‖ ^ 2 = η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [circleMap, zero_add, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hden_pos : 0 < η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2 := by
      have ht1 : 0 < t := ht.1
      have h1 : 2 * t * η * Real.cos θ ≤ 2 * t * η :=
        mul_le_of_le_one_right (by positivity) (Real.cos_le_one θ)
      have hsq : 0 < (η - t) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht.2)
      linarith
    simp only [poissonKernel_def, sub_zero, hnorm_cm, hnorm_t, hden_eq]
    rw [div_sub_one (ne_of_gt hden_pos), div_div,
      div_eq_div_iff (mul_ne_zero (ne_of_gt hden_pos) (ne_of_gt ht.1)) (ne_of_gt hden_pos)]
    ring
  -- Pass `t ↓ 0` via dominated convergence on `[0, 2π]`!
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) η).image_of_continuousOn htilde_cont).isBounded.subset_closedBall (0 : ℝ)
  have hM_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) η, |htilde z| ≤ max M 1 := fun z hz =>
    le_trans (by simpa [Metric.mem_closedBall, Real.dist_eq] using hM ⟨z, hz, rfl⟩) (le_max_left _ _)
  have htend_full :
      Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((2 * η * Real.cos θ - 2 * t) / (η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2)) *
            htilde (circleMap 0 η θ))
        (𝓝[>] 0)
        (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * Real.cos θ / η) * htilde (circleMap 0 η θ))) := by
    refine tendsto_const_nhds.mul ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => (4 * η / (η / 2) ^ 2) * max M 1) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with t ht
      have hden_ne : ∀ θ : ℝ, η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2 ≠ 0 := fun θ =>
        ne_of_gt (by
          have ht1 : 0 < t := ht.1
          have h1 : 2 * t * η * Real.cos θ ≤ 2 * t * η :=
            mul_le_of_le_one_right (by positivity) (Real.cos_le_one θ)
          have hsq : 0 < (η - t) ^ 2 := sq_pos_of_pos (by linarith [ht.2, hη])
          linarith)
      have hc1 : Continuous (fun θ : ℝ => (2 * η * Real.cos θ - 2 * t) / (η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2)) :=
        ((continuous_const.mul Real.continuous_cos).sub continuous_const).div
          ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const) hden_ne
      have hc2 : Continuous (fun θ : ℝ => htilde (circleMap 0 η θ)) :=
        (htilde_cont.mono Metric.sphere_subset_closedBall).comp_continuous (by fun_prop)
          (fun θ => by simp [abs_of_pos hη])
      exact (hc1.mul hc2).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (half_pos hη)] with t ht
      refine Filter.Eventually.of_forall (fun θ _ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_div]
      have hnum : |2 * η * Real.cos θ - 2 * t| ≤ 4 * η := by
        have h1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        have h2 : |2 * η * Real.cos θ| ≤ 2 * η := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * η)]; nlinarith
        have ht1 : 0 < t := ht.1
        have h3 : |2 * t| ≤ 2 * η := by rw [abs_of_pos (by positivity : 0 < 2 * t)]; linarith [ht.2]
        linarith [abs_sub (2 * η * Real.cos θ) (2 * t)]
      have hden : (η / 2) ^ 2 ≤ η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2 := by
        have ht1 : 0 < t := ht.1
        have h1 : 2 * t * η * Real.cos θ ≤ 2 * t * η :=
          mul_le_of_le_one_right (by positivity) (Real.cos_le_one θ)
        nlinarith [ht.1, ht.2, hη]
      have hht : |htilde (circleMap 0 η θ)| ≤ max M 1 :=
        hM_bound _ (Metric.sphere_subset_closedBall (by simp [abs_of_pos hη]))
      have hdiv : |2 * η * Real.cos θ - 2 * t| / |η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2| ≤
          4 * η / (η / 2) ^ 2 := by
        rw [abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos (half_pos hη)) hden)]
        exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos (half_pos hη)) hden
      exact mul_le_mul hdiv hht (abs_nonneg _) (by positivity)
    · refine Filter.Eventually.of_forall (fun θ _ => ?_)
      have hc : ContinuousAt (fun t : ℝ =>
          ((2 * η * Real.cos θ - 2 * t) / (η ^ 2 - 2 * t * η * Real.cos θ + t ^ 2)) *
            htilde (circleMap 0 η θ)) 0 := by
        refine (ContinuousAt.div ?_ ?_ ?_).mul continuousAt_const
        · fun_prop
        · fun_prop
        · simp [ne_of_gt hη]
      have hval : ((2 * η * Real.cos θ - 2 * (0 : ℝ)) / (η ^ 2 - 2 * 0 * η * Real.cos θ + 0 ^ 2)) *
          htilde (circleMap 0 η θ) = (2 * Real.cos θ / η) * htilde (circleMap 0 η θ) := by
        field_simp [ne_of_gt hη]; ring
      have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [hval] at ht
  -- Simplify `(2π)⁻¹ ∫_0^{2π} (2 cos θ / η) htilde(η e^{iθ}) dθ = (2 / (π η)) ∫_{-π/2}^{π/2} cos θ h(η e^{iθ}) dθ`!
  have hsemi :
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (2 * Real.cos θ / η) * htilde (circleMap 0 η θ) =
      (2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hper : Function.Periodic (fun θ : ℝ => (2 * Real.cos θ / η) * htilde (circleMap 0 η θ)) (2 * Real.pi) := by
      intro θ
      have h1 : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          simp [Complex.ofReal_mul, Complex.ofReal_ofNat]
        rw [h2pi, mul_one]
      dsimp only
      rw [circleMap, circleMap, h1, Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq (-(Real.pi / 2)) 0
    have hlim1 : -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 := by ring
    have hlim2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [hlim1, hlim2] at hshift
    rw [← hshift]
    have hcont_fn : Continuous (fun θ : ℝ => (2 * Real.cos θ / η) * htilde (circleMap 0 η θ)) :=
      ((continuous_const.mul Real.continuous_cos).div_const η).mul
        ((htilde_cont.mono Metric.sphere_subset_closedBall).comp_continuous (by fun_prop)
          (fun θ => by simp [abs_of_pos hη]))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont_fn.intervalIntegrable (-(Real.pi / 2)) (Real.pi / 2))
      (hcont_fn.intervalIntegrable (Real.pi / 2) (3 * Real.pi / 2))]
    -- Second half `[π/2, 3π/2]` equals first half `[-π/2, π/2]` under `θ ↦ π - θ`!
    have hhalf2 :
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), (2 * Real.cos θ / η) * htilde (circleMap 0 η θ) =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (2 * Real.cos θ / η) * htilde (circleMap 0 η θ) := by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun φ : ℝ => (2 * Real.cos φ / η) * htilde (circleMap 0 η φ)) Real.pi
        (a := -(Real.pi / 2)) (b := Real.pi / 2)
      have ha : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      have hb : Real.pi - -(Real.pi / 2) = 3 * Real.pi / 2 := by ring
      rw [ha, hb] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr (fun θ _ => ?_)
      have hcm_ref : circleMap 0 η (Real.pi - θ) = -star (circleMap 0 η θ) := by
        simp only [circleMap, zero_add, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hexp : Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I) =
            -starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
          simp [map_mul, Complex.conj_ofReal, Complex.conj_I, div_eq_mul_inv, Complex.exp_neg]
        rw [hexp]; ring
      rw [Real.cos_pi_sub, hcm_ref, htilde_odd (circleMap 0 η θ) (by simp [abs_of_pos hη])]
      ring
    rw [hhalf2, ← two_mul]
    have hcongr_pos :
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (2 * Real.cos θ / η) * htilde (circleMap 0 η θ) =
        (2 / η) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * h ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
      have hre_nn : 0 ≤ (circleMap 0 η θ).re := by
        simp only [circleMap, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
        exact mul_nonneg (le_of_lt hη) hcos_nn
      dsimp [htilde]
      rw [if_pos hre_nn]
      simp only [circleMap, zero_add]
      ring
    rw [hcongr_pos]
    have hcoeff : (2 * Real.pi)⁻¹ * 2 * (2 / η) = 2 / (Real.pi * η) := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hη]
    rw [← mul_assoc, ← mul_assoc, hcoeff]
  rw [← hsemi]
  exact htend_full.congr' (hslope_eq.mono (fun _ h => h.symm))

/-- Exterior maximum modulus bound on `Ω* = (closure U^{(r)})ᶜ`: if `ψ(w) = z + (g w)⁻¹` maps
    `𝔻 \ {0}` bijectively onto `Ω*` with `g 0 = 0`, then `‖w‖^d * ‖P(ψ w) - s v‖ / r ≤ 1`. -/
private lemma exterior_green_radial_lower {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hdeg : P.natDegree = d)
    {w₀ z : ℂ} {r : ℝ} (hr : 0 < r)
    {Ur : Set ℂ} (hUr_sub : Ur ⊆ {u : ℂ | ‖P.eval u - w₀‖ < r})
    (hUr_front : ∀ b ∈ frontier Ur, ‖P.eval b - w₀‖ = r)
    {g : ℂ → ℂ} (hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hg_inj : InjOn g (Metric.ball 0 1)) (hg0 : g 0 = 0)
    (hψ_bij : BijOn (fun w => z + (g w)⁻¹) (Metric.ball 0 1 \ {0}) (closure Ur)ᶜ) :
    ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      ‖w‖ ^ d * (‖P.eval (z + (g w)⁻¹) - w₀‖ / r) ≤ 1 := by
  set ψ : ℂ → ℂ := fun w => z + (g w)⁻¹
  let F0 : ℂ → ℂ := fun w => w ^ d * ((P.eval (ψ w) - w₀) / (r : ℂ))
  have hg'_ne : deriv g 0 ≠ 0 :=
    deriv_ne_zero_of_injOn Metric.isOpen_ball hg_diff hg_inj 0 (Metric.mem_ball_self zero_lt_one)
  have hF0_diff : DifferentiableOn ℂ F0 (Metric.ball 0 1 \ {0}) := by
    intro w hw
    have hgw_ne : g w ≠ 0 := fun h0 => hw.2 (hg_inj hw.1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
    have hψ_d : DifferentiableAt ℂ ψ w :=
      (differentiableAt_const z).add ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1)).inv hgw_ne)
    exact ((differentiableAt_id.pow d).mul
      (((P.differentiableAt.comp w hψ_d).sub (differentiableAt_const w₀)).div_const (r : ℂ))).differentiableWithinAt
  -- `F0` is bounded near `0` because `g w ~ g'(0) w` and `deg P = d`, so `0` is a removable singularity!
  have hF0_bdd0 : ∃ δ > 0, ∃ M : ℝ, ∀ w ∈ Metric.ball (0 : ℂ) δ, w ≠ 0 → ‖F0 w‖ ≤ M := by
    have hsl : Tendsto (fun w : ℂ => g w / w) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp
        (hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
      refine h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun w hw => ?_))
      simp [hg0, div_eq_inv_mul]
    have hev_lb : ∀ᶠ w : ℂ in 𝓝[≠] 0, ‖deriv g 0‖ / 2 ≤ ‖g w / w‖ :=
      ((continuous_norm.tendsto _).comp hsl).eventually (Ici_mem_nhds (half_lt_self (norm_pos_iff.mpr hg'_ne)))
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp hev_lb)
    set δ : ℝ := min δ₁ (1 / 2)
    have hδ_pos : 0 < δ := lt_min hδ₁ (by norm_num)
    -- Bound `‖w^d * P(z + (g w)⁻¹)‖` using `‖w / g w‖ ≤ 2 / ‖g' 0‖`
    set c₀ : ℝ := 2 / ‖deriv g 0‖
    set MP : ℝ := ∑ j ∈ Finset.range (d + 1), ‖P.coeff j‖ * (‖z‖ + c₀) ^ j
    refine ⟨δ, hδ_pos, (MP + ‖w₀‖) / r, ?_⟩
    intro w hw hw_ne
    have hw_1 : ‖w‖ ≤ 1 := by
      have := Metric.ball_subset_ball (min_le_right _ _) hw
      rw [Metric.mem_ball, dist_zero_right] at this; linarith
    have hgw_lb : ‖deriv g 0‖ / 2 ≤ ‖g w / w‖ :=
      hball₁ w (Metric.ball_subset_ball (min_le_left _ _) hw) hw_ne
    have hw_g_le : ‖w * (g w)⁻¹‖ ≤ c₀ := by
      rw [norm_mul, norm_inv]
      have hgw_pos : 0 < ‖g w‖ := by
        have h1 : 0 < ‖g w / w‖ := lt_of_lt_of_le (half_pos (norm_pos_iff.mpr hg'_ne)) hgw_lb
        rw [norm_div] at h1
        exact pos_of_mul_pos_left (by rw [div_eq_mul_inv] at h1; exact h1) (inv_nonneg.mpr (norm_nonneg w))
      rw [norm_div] at hgw_lb
      have h1 := (le_div_iff₀ (norm_pos_iff.mpr hw_ne)).mp hgw_lb
      dsimp [c₀]
      rw [← div_eq_mul_inv, div_le_div_iff₀ hgw_pos (norm_pos_iff.mpr hg'_ne)]
      linarith
    have hsum : P.eval (ψ w) = ∑ j ∈ Finset.range (d + 1), P.coeff j * (ψ w) ^ j :=
      Polynomial.eval_eq_sum_range' (p := P) (by omega) (ψ w)
    have hwdP : ‖w ^ d * P.eval (ψ w)‖ ≤ MP := by
      rw [hsum, Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun j hj => ?_))
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow_split : w ^ d * (P.coeff j * (ψ w) ^ j) = P.coeff j * w ^ (d - j) * (w * ψ w) ^ j := by
        conv_lhs => rw [← Nat.sub_add_cancel hjd, pow_add]
        rw [mul_pow]; ring
      rw [hpow_split, norm_mul, norm_mul, norm_pow, norm_pow]
      have hw_dj : ‖w‖ ^ (d - j) ≤ 1 := pow_le_one₀ (norm_nonneg w) hw_1
      have hwψ : ‖w * ψ w‖ ≤ ‖z‖ + c₀ := by
        dsimp [ψ]; rw [mul_add]
        calc
          ‖w * z + w * (g w)⁻¹‖ ≤ ‖w * z‖ + ‖w * (g w)⁻¹‖ := norm_add_le _ _
          _ = ‖w‖ * ‖z‖ + ‖w * (g w)⁻¹‖ := by rw [norm_mul]
          _ ≤ 1 * ‖z‖ + c₀ := add_le_add (mul_le_mul_of_nonneg_right hw_1 (norm_nonneg z)) hw_g_le
          _ = ‖z‖ + c₀ := by ring
      calc
        ‖P.coeff j‖ * ‖w‖ ^ (d - j) * ‖w * ψ w‖ ^ j
            ≤ ‖P.coeff j‖ * 1 * (‖z‖ + c₀) ^ j :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw_dj (norm_nonneg _))
                (pow_le_pow_left₀ (norm_nonneg _) hwψ j) (pow_nonneg (norm_nonneg _) j)
                (mul_nonneg (norm_nonneg _) zero_le_one)
        _ = ‖P.coeff j‖ * (‖z‖ + c₀) ^ j := by ring
    dsimp [F0]
    rw [← mul_div_assoc, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr), mul_sub]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hr)
    calc
      ‖w ^ d * P.eval (ψ w) - w ^ d * w₀‖ ≤ ‖w ^ d * P.eval (ψ w)‖ + ‖w ^ d * w₀‖ := norm_sub_le _ _
      _ ≤ MP + ‖w₀‖ := by
            refine add_le_add hwdP ?_
            rw [norm_mul, norm_pow]
            exact mul_le_of_le_one_left (norm_nonneg w₀) (pow_le_one₀ (norm_nonneg w) hw_1)
  obtain ⟨δ, hδ_pos, M0, hM0⟩ := hF0_bdd0
  have hF0_zero : F0 0 = 0 := by dsimp [F0]; rw [zero_pow (by omega), zero_mul]
  have hF0_lo : (fun w => F0 w - F0 0) =o[𝓝[≠] (0 : ℂ)] fun w : ℂ => (w - 0)⁻¹ := by
    simp only [hF0_zero, sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hrad : 0 < min δ (c / (max M0 0 + 1)) := lt_min hδ_pos (div_pos hc (by linarith [le_max_right M0 0]))
    refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hrad)) ?_
    rintro w ⟨hw_ne, hw_ball⟩
    have hw_δ : w ∈ Metric.ball (0 : ℂ) δ := Metric.ball_subset_ball (min_le_left _ _) hw_ball
    have hw_c : ‖w‖ < c / (max M0 0 + 1) := by
      have := Metric.ball_subset_ball (min_le_right _ _) hw_ball
      simpa [Metric.mem_ball, dist_zero_right] using this
    have h1 := (lt_div_iff₀ (by linarith [le_max_right M0 0])).mp hw_c
    rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr hw_ne)]
    have hle := le_trans (hM0 w hw_δ hw_ne) (le_max_left M0 0)
    nlinarith [le_max_right M0 0, norm_nonneg w]
  let F : ℂ → ℂ := Function.update F0 0 (limUnder (𝓝[≠] (0 : ℂ)) F0)
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    have h1 := Complex.differentiableOn_update_limUnder_insert_of_isLittleO
      (s := Metric.ball (0 : ℂ) 1 \ {0}) (c := 0)
      (by
        rw [mem_nhdsWithin]
        exact ⟨Metric.ball 0 1, Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one, fun x hx => ⟨hx.1, hx.2⟩⟩)
      hF0_diff hF0_lo
    rwa [Set.insert_sdiff_self_of_mem (Metric.mem_ball_self zero_lt_one)] at h1
  -- Show `limsup_{‖w‖ → 1⁻} ‖F w‖ ≤ 1`: for every `ε > 0`, `∃ R₀ < 1`, `∀ w ∈ ball 0 1, R₀ ≤ ‖w‖ → ‖F w‖ ≤ 1 + ε`!
  have hbdry_limsup : ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ < 1 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, R₀ ≤ ‖w‖ → ‖F w‖ ≤ 1 + ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ w ∈ Metric.ball (0 : ℂ) 1, 1 - 1 / ((n : ℝ) + 2) ≤ ‖w‖ ∧ 1 + ε < ‖F w‖ := by
      intro n
      have hpos : (0 : ℝ) < 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      have hlt1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
      exact hno _ hpos hlt1
    choose w hw_ball hw_ge hw_gt using hseq
    -- `g (w n)` is bounded away from `0` (since `w n ∉ ball 0 (1/2)` and `g` is injective with `g 0 = 0`)!
    have hgw_lb : ∃ η > 0, ∀ n : ℕ, η ≤ ‖g (w n)‖ := by
      have hg_open : IsOpen (g '' Metric.ball (0 : ℂ) (1 / 2)) := by
        have hnot_c : ¬ ∃ c : ℂ, ∀ u ∈ Metric.ball (0 : ℂ) 1, g u = c := by
          rintro ⟨c, hc⟩
          have h1 := (hc 0 (Metric.mem_ball_self zero_lt_one)).trans
            (hc (1 / 2) (by rw [Metric.mem_ball, dist_zero_right]; norm_num)).symm
          have := hg_inj (Metric.mem_ball_self zero_lt_one)
            (by rw [Metric.mem_ball, dist_zero_right]; norm_num) h1
          norm_num at this
        exact ((hg_diff.analyticOnNhd Metric.isOpen_ball).is_constant_or_isOpen
          (convex_ball (0 : ℂ) 1).isPreconnected).resolve_left hnot_c
          (Metric.ball 0 (1 / 2)) (Metric.ball_subset_ball (by norm_num)) Metric.isOpen_ball
      obtain ⟨η, hη, hball_η⟩ := Metric.isOpen_iff.mp hg_open 0 ⟨0, Metric.mem_ball_self (by norm_num), hg0⟩
      refine ⟨η, hη, fun n => ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨u, hu, hgu⟩ := hball_η (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      have hu1 : u ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hu
      have heq := hg_inj hu1 (hw_ball n) hgu
      have hu_lt : ‖w n‖ < 1 / 2 := by rw [← heq]; simpa [Metric.mem_ball, dist_zero_right] using hu
      have hge_half : 1 / 2 ≤ 1 - 1 / ((n : ℝ) + 2) := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
      linarith [hw_ge n]
    obtain ⟨η, hη, hgw_η⟩ := hgw_lb
    have hψ_bdd : ∀ n : ℕ, ψ (w n) ∈ Metric.closedBall z η⁻¹ := fun n => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      dsimp [ψ]; rw [add_sub_cancel_left, norm_inv]
      exact inv_anti₀ hη (hgw_η n)
    obtain ⟨b, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_closedBall z η⁻¹).tendsto_subseq hψ_bdd
    -- `b` cannot lie in the open set `(closure Ur)ᶜ`, because `ψ⁻¹` is continuous on `(closure Ur)ᶜ`
    -- and would send `ψ (w (φ k)) → b` to `w (φ k) → ψ⁻¹ b ∈ ball 0 1`, contradicting `‖w (φ k)‖ → 1`!
    have hb_cl : b ∈ closure Ur := by
      by_contra hb_out
      have hψ_open : IsOpen (Metric.ball (0 : ℂ) 1 \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1 \ {0}) := by
        intro u hu
        have hgu : g u ≠ 0 := fun h0 => hu.2 (hg_inj hu.1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
        exact ((differentiableAt_const z).add ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hu.1)).inv hgu)).differentiableWithinAt
      have hinv := differentiableOn_invFunOn_of_bijOn hψ_open isClosed_closure.isOpen_compl hψ_diff hψ_bij
      set ψinv := Function.invFunOn ψ (Metric.ball 0 1 \ {0})
      have hlim_w : Tendsto (fun k => w (φ k)) atTop (𝓝 (ψinv b)) := by
        have h1 : Tendsto (fun k => ψinv (ψ (w (φ k)))) atTop (𝓝 (ψinv b)) :=
          ((hinv.1.differentiableAt (isClosed_closure.isOpen_compl.mem_nhds hb_out)).continuousAt.tendsto).comp hφ_lim
        refine h1.congr (fun k => ?_)
        have hne : w (φ k) ≠ 0 := by
          have hge_half : (1 / 2 : ℝ) ≤ ‖w (φ k)‖ := by
            have : 1 / ((φ k : ℝ) + 2) ≤ 1 / 2 :=
              div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)])
            linarith [hw_ge (φ k)]
          exact norm_pos_iff.mp (by linarith)
        exact hinv.2.1 (w (φ k)) ⟨hw_ball (φ k), hne⟩
      have hnorm_lim1 : Tendsto (fun k => ‖w (φ k)‖) atTop (𝓝 ‖ψinv b‖) :=
        (continuous_norm.tendsto _).comp hlim_w
      have hnorm_lim2 : Tendsto (fun k => ‖w (φ k)‖) atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun k => hw_ge (φ k)) (fun k => le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball (φ k)))
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h1.congr (fun n => by push_cast; ring_nf)
        simpa [sub_zero] using tendsto_const_nhds.sub (h0.comp hφ_mono.tendsto_atTop)
      have hnorm_eq : ‖ψinv b‖ = 1 := tendsto_nhds_unique hnorm_lim1 hnorm_lim2
      have hmem := (hinv.2.2.2 b hb_out).1
      rw [Metric.mem_ball, dist_zero_right, hnorm_eq] at hmem
      exact lt_irrefl 1 hmem
    have hb_front : b ∈ frontier Ur := by
      refine ⟨hb_cl, ?_⟩
      intro hb_int
      have hmem_compl : ∀ k : ℕ, ψ (w (φ k)) ∈ (closure Ur)ᶜ := fun k => by
        have hne : w (φ k) ≠ 0 := by
          have : 1 / ((φ k : ℝ) + 2) ≤ 1 / 2 :=
            div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)])
          exact norm_pos_iff.mp (by linarith [hw_ge (φ k)])
        exact hψ_bij.mapsTo ⟨hw_ball (φ k), hne⟩
      obtain ⟨k, hk⟩ := (hφ_lim.eventually (isOpen_interior.mem_nhds hb_int)).exists
      exact hmem_compl k (subset_closure (interior_subset hk))
    have hPb : ‖P.eval b - w₀‖ = r := hUr_front b hb_front
    have hF_lim : Tendsto (fun k => ‖F (w (φ k))‖) atTop (𝓝 1) := by
      have hnorm_w : Tendsto (fun k => ‖w (φ k)‖) atTop (𝓝 1) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun k => hw_ge (φ k)) (fun k => le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw_ball (φ k)))
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h1.congr (fun n => by push_cast; ring_nf)
        simpa [sub_zero] using tendsto_const_nhds.sub (h0.comp hφ_mono.tendsto_atTop)
      have hP_lim : Tendsto (fun k => ‖P.eval (ψ (w (φ k))) - w₀‖) atTop (𝓝 r) := by
        have h1 := ((P.continuous.sub (continuous_const (y := w₀))).norm.tendsto b).comp hφ_lim
        simpa only [Function.comp_def, Pi.sub_apply, hPb] using h1
      have hprod := (hnorm_w.pow d).mul (hP_lim.div_const r)
      have hval : (1 : ℝ) ^ d * (r / r) = 1 := by rw [one_pow, div_self (ne_of_gt hr), mul_one]
      rw [hval] at hprod
      refine hprod.congr (fun k => ?_)
      have hne : w (φ k) ≠ 0 := by
        have : 1 / ((φ k : ℝ) + 2) ≤ 1 / 2 :=
          div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) (φ k)])
        exact norm_pos_iff.mp (by linarith [hw_ge (φ k)])
      rw [show F (w (φ k)) = F0 (w (φ k)) from Function.update_of_ne hne _ _]
      dsimp [F0]
      rw [norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
    have hge_lim : 1 + ε ≤ 1 := ge_of_tendsto hF_lim (Filter.Eventually.of_forall (fun k => le_of_lt (hw_gt (φ k))))
    linarith
  -- Apply Maximum Modulus Principle on `ball 0 R` for `R ∈ (max R₀ ‖w‖, 1)` and let `ε ↓ 0`!
  intro w hw hw_ne
  have hle_eps : ∀ ε : ℝ, 0 < ε → ‖F w‖ ≤ 1 + ε := by
    intro ε hε
    obtain ⟨R₀, _, hR₀1, hR₀_le⟩ := hbdry_limsup ε hε
    set R : ℝ := (max R₀ ‖w‖ + 1) / 2
    have hw_lt1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hR_lt1 : R < 1 := by dsimp [R]; linarith [max_lt hR₀1 hw_lt1]
    have hR_gt_R₀ : R₀ < R := by dsimp [R]; linarith [le_max_left R₀ ‖w‖, max_lt hR₀1 hw_lt1]
    have hR_gt_w : ‖w‖ < R := by dsimp [R]; linarith [le_max_right R₀ ‖w‖, max_lt hR₀1 hw_lt1]
    have hdiff_R : DiffContOnCl ℂ F (Metric.ball 0 R) :=
      (hF_diff.mono (Metric.closedBall_subset_ball hR_lt1)).mono Metric.closure_ball_subset_closedBall
        |>.diffContOnCl
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff_R ?_
      (subset_closure (by simpa [Metric.mem_ball, dist_zero_right] using hR_gt_w))
    intro u hu
    have hu_sph : u ∈ Metric.sphere (0 : ℂ) R := Metric.frontier_ball_subset_sphere hu
    have hu_norm : ‖u‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
    exact hR₀_le u (by rw [Metric.mem_ball, dist_zero_right, hu_norm]; exact hR_lt1) (by linarith)
  have hFw_le : ‖F w‖ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have := hle_eps ((‖F w‖ - 1) / 2) (by linarith)
    linarith
  rw [show F w = F0 w from Function.update_of_ne hw_ne _ _] at hFw_le
  simpa [F0, norm_mul, norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)] using hFw_le

private lemma cor_2_2_gs_semicircle_identity
    {P : ℂ[X]} {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (hs_pos : 0 < s)
    {Us : Set ℂ}
    (hUs_comp : ∃ p₀ ∈ P.eval ⁻¹' tangentDisc v s, Us = connectedComponentIn (P.eval ⁻¹' tangentDisc v s) p₀)
    (hUs_open : IsOpen Us) (hUs_sub : Us ⊆ P.eval ⁻¹' tangentDisc v s)
    {ξ : ℂ → ℂ} (hξ_diff : DifferentiableOn ℂ ξ Us) (hξ_bij : BijOn ξ Us {w : ℂ | 0 < w.re})
    (hξ_asymp : Tendsto (fun w => ((s : ℂ) * v / P.eval w - (1 / 2 : ℂ)) / ξ w) (𝓝[Us] 0) (𝓝 1))
    {z : ℂ} (hz : z ∈ Us) (hz_ne0 : z ≠ 0)
    {loc : ℂ → ℂ} {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀)
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀)) (hloc0 : loc 0 = 0)
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w)
    (hloc_Us : ∀ t : ℝ, 0 < t → t * ‖v‖ < δ₀ → t < 2 * s → loc ((t : ℂ) * v) ∈ Us)
    (hloc_cont0 : ContinuousAt loc 0)
    (hloc_away_z : ∀ ⦃x : ℂ⦄, dist x 0 < δ₁ → dist (loc x) (loc 0) < ‖z‖ / 2)
    {η r₀ : ℝ} (hη_pos : 0 < η) (hη_lt : η ≤ 1 / 4) (hr₀_lt : r₀ < s * ‖v‖)
    (harg_small : ∀ (r : ℝ) (u : ℂ), r₀ ≤ r → r ≤ s * ‖v‖ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u))) ∈ Metric.ball (0 : ℂ) (min δ₀ δ₁))
    {rot : ℂ} (hrot_norm : ‖rot‖ = 1)
    (hφs_norm_lt1 : ∀ w ∈ Us, ‖rot * ((ξ w - ξ z) / (ξ w + star (ξ z)))‖ < 1)
    (hφs_diff : DifferentiableOn ℂ (fun w => rot * ((ξ w - ξ z) / (ξ w + star (ξ z)))) Us)
    (hφs_bij : BijOn (fun w => rot * ((ξ w - ξ z) / (ξ w + star (ξ z)))) Us (Metric.ball 0 1))
    (hφs_z : rot * ((ξ z - ξ z) / (ξ z + star (ξ z))) = 0) :
    4 * (ξ z).re = (2 / (Real.pi * η)) *
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Real.cos θ * (if 0 < (((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re then
          -Real.log ‖rot * ((ξ (loc ((s : ℂ) * v + ((s * ‖v‖ : ℝ) : ℂ) *
            ((-v / (‖v‖ : ℂ)) * ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
              (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))))) - ξ z) /
            (ξ (loc ((s : ℂ) * v + ((s * ‖v‖ : ℝ) : ℂ) *
            ((-v / (‖v‖ : ℂ)) * ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
              (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))))))) + star (ξ z)))‖ else 0) := by
  set ρ : ℝ := ‖v‖
  have hsρ_pos : 0 < s * ρ := mul_pos hs_pos hv
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  have hζ₀_mul_ρ : (ρ : ℂ) * ζ₀ = -v := by
    dsimp [ζ₀]; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
  have hM_norm_lt1 : ∀ u : ℂ, 0 < u.re → ‖M u‖ < 1 := by
    intro u hu; dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
    have hden_pos : 0 < ‖1 + u‖ := norm_pos_iff.mpr (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [div_lt_one hden_pos]
    have hsq : ‖1 - u‖ ^ 2 < ‖1 + u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]; nlinarith
    nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
  have hM0 : M 0 = ζ₀ := by simp [M]
  have hsv_add : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * ζ₀ = 0 := by
    push_cast; rw [mul_assoc, hζ₀_mul_ρ]; ring
  let wr : ℝ → ℂ → ℂ := fun r u => loc ((s : ℂ) * v + (r : ℂ) * M u)
  let φs : ℂ → ℂ := fun w => rot * ((ξ w - ξ z) / (ξ w + star (ξ z)))
  let gs : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖φs (wr (s * ρ) u)‖ else 0
  have hξz_re : 0 < (ξ z).re := hξ_bij.mapsTo hz
  -- Exact radial derivative of `gs` at `0⁺`: `gs t / t → 4 * (ξ z).re`!
  have hgs_deriv : Tendsto (fun t : ℝ => gs (t : ℂ) / t) (𝓝[>] 0) (𝓝 (4 * (ξ z).re)) := by
    -- Along `u = t > 0` (`t < η`): `wr (s ρ) t = loc (s v * (2 t / (1 + t))) ∈ Us`,
    -- `W(wr (s ρ) t) = (1 + t) / (2 t) - 1/2 = 1 / (2 t)`, so `t * ξ(wr (s ρ) t) → 1 / 2`!
    have hwr_Us : ∀ᶠ t : ℝ in 𝓝[>] 0, wr (s * ρ) (t : ℂ) ∈ Us ∧ P.eval (wr (s * ρ) (t : ℂ)) =
        (((2 * t / (1 + t) : ℝ) : ℂ) * ((s : ℂ) * v)) := by
      filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
      have harg : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (t : ℂ) =
          (((2 * t / (1 + t) : ℝ) : ℂ) * ((s : ℂ) * v)) := by
        dsimp [M]
        have h1t : (1 : ℂ) + (t : ℂ) ≠ 0 := by
          intro h0; have := congr_arg Complex.re h0; simp at this; linarith [ht.1]
        have h1 : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * (ζ₀ * ((1 - (t : ℂ)) / (1 + (t : ℂ)))) =
            (s : ℂ) * v * (1 - (1 - (t : ℂ)) / (1 + (t : ℂ))) := by
          have hsv' := hsv_add
          push_cast at hsv' ⊢
          linear_combination ((1 - (t : ℂ)) / (1 + (t : ℂ))) * hsv'
        rw [h1]
        push_cast; field_simp [h1t]; ring
      have hmem_ball : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (t : ℂ) ∈ Metric.ball (0 : ℂ) δ₀ :=
        Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) (t : ℂ) (le_of_lt hr₀_lt) le_rfl
            (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2))
      have hP_eq : P.eval (wr (s * ρ) (t : ℂ)) = (((2 * t / (1 + t) : ℝ) : ℂ) * ((s : ℂ) * v)) := by
        dsimp [wr]; rw [hloc_inv _ hmem_ball, harg]
      have ht1 : 0 < t := ht.1
      have hτ_pos : 0 < 2 * t * s / (1 + t) := by positivity
      have hτ_lt : (2 * t * s / (1 + t)) * ρ < δ₀ := by
        have hnorm := Metric.mem_ball.mp hmem_ball
        rw [dist_zero_right, harg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (le_of_lt hs_pos)] at hnorm
        have heq : 2 * t * s / (1 + t) * ρ = 2 * t / (1 + t) * (s * ‖v‖) := by dsimp [ρ]; ring
        linarith
      have hτ_2s : 2 * t * s / (1 + t) < 2 * s := by
        rw [div_lt_iff₀ (by linarith [ht.1])]; nlinarith [ht.1, ht.2, hη_lt, hs_pos]
      have hwr_in : wr (s * ρ) (t : ℂ) ∈ Us := by
        dsimp [wr]; rw [harg]
        have hEq : (((2 * t / (1 + t) : ℝ) : ℂ) * ((s : ℂ) * v)) = (((2 * t * s / (1 + t) : ℝ) : ℂ) * v) := by
          push_cast; ring
        rw [hEq]
        exact hloc_Us _ hτ_pos hτ_lt hτ_2s
      exact ⟨hwr_in, hP_eq⟩
    have hwr_lim0 : Tendsto (fun t : ℝ => wr (s * ρ) (t : ℂ)) (𝓝[>] 0) (𝓝[Us] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hwr_Us.mono (fun _ h => h.1)⟩
      have h1 : Tendsto (fun t : ℝ => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun t : ℝ => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (t : ℂ)) 0 := by
          dsimp [M]
          refine continuousAt_const.add (continuousAt_const.mul (continuousAt_const.mul
            ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).div
              (continuousAt_const.add Complex.continuous_ofReal.continuousAt) (by simp))))
        have hsv' : (s : ℂ) * v + (s : ℂ) * (ρ : ℂ) * ζ₀ = 0 := by
          simpa [Complex.ofReal_mul] using hsv_add
        have h2 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        simpa [hM0, hsv'] using h2
      have h3 := hloc_cont0.tendsto.comp h1
      rw [hloc0] at h3
      exact h3
    have hratio_lim : Tendsto (fun t : ℝ => (2 * (t : ℂ)) * ξ (wr (s * ρ) (t : ℂ))) (𝓝[>] 0) (𝓝 1) := by
      have h1 := hξ_asymp.comp hwr_lim0
      have hW_eq : ∀ᶠ t : ℝ in 𝓝[>] 0,
          ((s : ℂ) * v / P.eval (wr (s * ρ) (t : ℂ)) - (1 / 2 : ℂ)) = (2 * (t : ℂ))⁻¹ := by
        filter_upwards [hwr_Us, self_mem_nhdsWithin] with t ht ht0
        rw [ht.2]
        have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs_pos
        have hv_ne : v ≠ 0 := norm_pos_iff.mp hv
        have ht0' : 0 < t := ht0
        have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0'
        have h1t_ne : (1 : ℂ) + (t : ℂ) ≠ 0 := by
          intro h0; have := congr_arg Complex.re h0; simp at this; linarith
        push_cast; field_simp [hs_ne, hv_ne, ht_ne, h1t_ne]; ring
      have hinv_lim : Tendsto (fun t : ℝ => ((2 * (t : ℂ)) * ξ (wr (s * ρ) (t : ℂ)))⁻¹) (𝓝[>] 0) (𝓝 1) := by
        refine h1.congr' (hW_eq.mono (fun t ht => ?_))
        dsimp only [Function.comp_apply]
        rw [ht, div_eq_mul_inv, ← mul_inv, mul_comm]
      have h2 := (tendsto_inv₀ (one_ne_zero : (1 : ℂ) ≠ 0)).comp hinv_lim
      rw [inv_one] at h2
      exact h2.congr (fun t => by simp [Function.comp_apply])
    -- Now `gs t / t = -log ‖(ξ - ξ z)/(ξ + star(ξ z))‖ / t = log ‖1 + 2 Re(ξ z) / (ξ - ξ z)‖ / t → 4 Re(ξ z)`!
    have hlog_lim : Tendsto (fun t : ℝ =>
        Real.log ‖(1 : ℂ) + ((2 * (ξ z).re : ℝ) : ℂ) / (ξ (wr (s * ρ) (t : ℂ)) - ξ z)‖ / t)
        (𝓝[>] 0) (𝓝 (4 * (ξ z).re)) := by
      have hinvξ : Tendsto (fun t : ℝ => (ξ (wr (s * ρ) (t : ℂ)) - ξ z)⁻¹ / (t : ℂ)) (𝓝[>] 0) (𝓝 2) := by
        have h2 : Tendsto (fun t : ℝ => (2 * (t : ℂ)) * (ξ (wr (s * ρ) (t : ℂ)) - ξ z)) (𝓝[>] 0) (𝓝 1) := by
          have hsub : Tendsto (fun t : ℝ => (2 * (t : ℂ)) * ξ z) (𝓝[>] 0) (𝓝 0) := by
            have hc : Continuous (fun t : ℝ => (2 * (t : ℂ)) * ξ z) := by fun_prop
            simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
          have hd := hratio_lim.sub hsub
          simpa [mul_sub, sub_zero] using hd
        have hinv := (tendsto_inv₀ one_ne_zero).comp h2 |>.const_mul (2 : ℂ)
        simpa [inv_one, mul_one] using hinv.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
          simp only [Function.comp_apply, mul_inv]
          field_simp [ht_ne])
      set u : ℝ → ℂ := fun t => ((2 * (ξ z).re : ℝ) : ℂ) / (ξ (wr (s * ρ) (t : ℂ)) - ξ z)
      have hu_div : Tendsto (fun t : ℝ => u t / (t : ℂ)) (𝓝[>] 0) (𝓝 ((4 * (ξ z).re : ℝ) : ℂ)) := by
        have h1 := hinvξ.const_mul ((2 * (ξ z).re : ℝ) : ℂ)
        have hval : ((2 * (ξ z).re : ℝ) : ℂ) * 2 = ((4 * (ξ z).re : ℝ) : ℂ) := by push_cast; ring
        rw [hval] at h1
        refine h1.congr (fun t => by dsimp [u]; ring)
      have hu_zero : Tendsto u (𝓝[>] 0) (𝓝 0) := by
        have h1 := hu_div.mul ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
        simpa using h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => by
          rw [div_mul_cancel₀ _ (by exact_mod_cast ne_of_gt ht)]))
      have hnorm_sq : Tendsto (fun t : ℝ => (‖(1 : ℂ) + u t‖ ^ 2 - 1) / t) (𝓝[>] 0) (𝓝 (8 * (ξ z).re)) := by
        have hid_pos : ∀ᶠ t : ℝ in 𝓝[>] 0,
            (‖(1 : ℂ) + u t‖ ^ 2 - 1) / t = 2 * (u t / (t : ℂ)).re + (‖u t / (t : ℂ)‖ * ‖u t‖) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have h1 : ‖(1 : ℂ) + u t‖ ^ 2 - 1 = 2 * (u t).re + ‖u t‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
            simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
            ring
          rw [h1, add_div, Complex.div_ofReal_re, norm_div (u t), Complex.norm_real, Real.norm_of_nonneg (le_of_lt ht)]
          ring
        have hlim := ((Complex.continuous_re.tendsto _).comp hu_div |>.const_mul (2 : ℝ)).add
          (((continuous_norm.tendsto _).comp hu_div).mul ((continuous_norm.tendsto 0).comp hu_zero))
        have hval : 2 * (((4 * (ξ z).re : ℝ) : ℂ)).re + ‖((4 * (ξ z).re : ℝ) : ℂ)‖ * ‖(0 : ℂ)‖ = 8 * (ξ z).re := by
          simp; ring
        rw [hval] at hlim
        exact hlim.congr' (hid_pos.mono (fun _ h => h.symm))
      -- `log ‖1 + u t‖ / t = (1/2) * (log(‖1 + u t‖²) / (‖1 + u t‖² - 1)) * ((‖1 + u t‖² - 1) / t) → (1/2) * 1 * 8 Re(ξ z) = 4 Re(ξ z)`
      have hlog1 : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
      have hlog_slope : Tendsto (fun x : ℝ => if x = 1 then 1 else Real.log x / (x - 1)) (𝓝 1) (𝓝 1) := by
        have h1 := hasDerivAt_iff_tendsto_slope.mp hlog1
        rw [Metric.tendsto_nhds] at h1 ⊢
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp (h1 ε hε))
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 1 hδ) (fun x hx => ?_)
        split_ifs with hx1
        · simpa using hε
        · have := hball x hx hx1
          simpa [slope_def_field, Real.log_one] using this
      have hnsq_lim : Tendsto (fun t : ℝ => ‖(1 : ℂ) + u t‖ ^ 2) (𝓝[>] 0) (𝓝 1) := by
        have hsum : Tendsto (fun t : ℝ => (1 : ℂ) + u t) (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
          simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add hu_zero
        have h1 := ((continuous_norm.tendsto (1 : ℂ)).comp hsum).pow 2
        simpa using h1
      have hcomb := (hlog_slope.comp hnsq_lim).mul hnorm_sq |>.const_mul (1 / 2 : ℝ)
      have hval : (1 / 2 : ℝ) * (1 * (8 * (ξ z).re)) = 4 * (ξ z).re := by ring
      rw [hval] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hnsq_lim.eventually (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with t ht_pos ht0
      simp only [Function.comp_apply]
      split_ifs with h1
      · have hnorm1 : ‖(1 : ℂ) + u t‖ = 1 := by nlinarith [norm_nonneg ((1 : ℂ) + u t)]
        rw [h1, hnorm1, Real.log_one, zero_div, sub_self, zero_div, mul_zero, mul_zero]
      · rw [Real.log_pow]
        have hne : ‖(1 : ℂ) + u t‖ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h1
        have hcancel : (1 / 2 : ℝ) * ((2 : ℕ) * Real.log ‖(1 : ℂ) + u t‖ / (‖(1 : ℂ) + u t‖ ^ 2 - 1) *
            ((‖(1 : ℂ) + u t‖ ^ 2 - 1) / t)) = Real.log ‖(1 : ℂ) + u t‖ / t := by
          push_cast; field_simp [hne, ne_of_gt ht0]
        rw [hcancel]
    refine hlog_lim.congr' ?_
    filter_upwards [hwr_Us, Ioo_mem_nhdsGT hη_pos] with t ht ht_Ioo
    dsimp [gs]; rw [if_pos ht_Ioo.1]
    dsimp [φs]; rw [norm_mul, hrot_norm, one_mul, norm_div]
    have hξw_ne : ξ (wr (s * ρ) (t : ℂ)) ≠ ξ z := fun h0 => by
      have heq := hξ_bij.injOn ht.1 hz h0
      have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
        (harg_small (s * ρ) (t : ℂ) (le_of_lt hr₀_lt) le_rfl
          (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt ht_Ioo.1)]; exact le_of_lt ht_Ioo.2)))
      have hnear := hloc_away_z hmem
      rw [dist_eq_norm, hloc0, sub_zero] at hnear
      change ‖wr (s * ρ) (t : ℂ)‖ < ‖z‖ / 2 at hnear
      rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
    have hden_ne : ξ (wr (s * ρ) (t : ℂ)) - ξ z ≠ 0 := sub_ne_zero.mpr hξw_ne
    have hadd_ne : ξ (wr (s * ρ) (t : ℂ)) + star (ξ z) ≠ 0 := fun h0 => by
      have := congr_arg Complex.re h0; simp [Complex.star_def] at this
      linarith [show 0 < (ξ (wr (s * ρ) (t : ℂ))).re from hξ_bij.mapsTo ht.1]
    have hquot_eq : (ξ (wr (s * ρ) (t : ℂ)) + star (ξ z)) / (ξ (wr (s * ρ) (t : ℂ)) - ξ z) =
        1 + ((2 * (ξ z).re : ℝ) : ℂ) / (ξ (wr (s * ρ) (t : ℂ)) - ξ z) := by
      have h2re : ξ z + star (ξ z) = ((2 * (ξ z).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [Complex.star_def]; ring
      field_simp [hden_ne]
      linear_combination h2re
    simp only [Complex.star_def] at hadd_ne hquot_eq ⊢
    rw [Real.log_div (norm_ne_zero_iff.mpr hden_ne) (norm_ne_zero_iff.mpr hadd_ne), neg_sub,
      ← Real.log_div (norm_ne_zero_iff.mpr hadd_ne) (norm_ne_zero_iff.mpr hden_ne), ← norm_div, hquot_eq]
  -- Also apply `odd_reflection_radial_deriv_eq_semicircle_integral` to `gs` to express `4 Re(ξ z)` as the semicircle integral!
  have hgs_semi :
      4 * (ξ z).re = (2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * gs ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    have hwr_Us_cl : ∀ u ∈ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}, wr (s * ρ) u ∈ Us := by
      intro u hu
      have hu_in : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M u ∈ tangentDisc v s := by
        change ‖(s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M u - (s : ℂ) * v‖ < s * ρ
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hsρ_pos)]
        have hlt := hM_norm_lt1 u hu.2
        nlinarith
      have hseg_in : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          wr (s * ρ) (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u) ∈ P.eval ⁻¹' tangentDisc v s := by
        intro τ hτ
        set uτ := ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u
        have huτ_cb : uτ ∈ Metric.closedBall (0 : ℂ) η := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
          calc
            ‖uτ‖ ≤ ‖((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ)‖ + ‖(τ : ℂ) * u‖ := norm_add_le _ _
            _ = (1 - τ) * (η / 2) + τ * ‖u‖ := by
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
                    show ‖(η / 2 : ℂ)‖ = η / 2 by
                      have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
                      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
            _ ≤ (1 - τ) * η + τ * η := by nlinarith [hτ.1, hτ.2, hη_pos]
            _ = η := by ring
        have huτ_re : 0 < uτ.re := by
          dsimp [uτ]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, Complex.div_ofReal_re, Complex.ofReal_ofNat]
          have : (0 : ℝ) < (1 - τ) * (η / 2) + τ * u.re := by
            have hu2 : 0 < u.re := hu.2
            rcases eq_or_lt_of_le hτ.1 with rfl | hpos
            · simp; linarith
            · nlinarith [hτ.2, hη_pos, hu2]
          simpa using this
        have harg_b := Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) uτ (le_of_lt hr₀_lt) le_rfl huτ_cb)
        change ‖P.eval (wr (s * ρ) uτ) - (s : ℂ) * v‖ < s * ρ
        dsimp [wr]; rw [hloc_inv _ harg_b, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hsρ_pos)]
        nlinarith [hM_norm_lt1 uτ huτ_re]
      -- Connect `wr (s ρ) (η/2) ∈ Us` to `wr (s ρ) u` along the segment in `P⁻¹(Δ_s)`!
      have hbase_in : wr (s * ρ) (η / 2 : ℂ) ∈ Us := by
        have harg : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (η / 2 : ℂ) =
            (((2 * (η / 2) * s / (1 + η / 2) : ℝ) : ℂ) * v) := by
          dsimp [M]
          have h1 : (1 : ℂ) + (η / 2 : ℂ) ≠ 0 := by
            intro h0; have := congr_arg Complex.re h0; simp at this; linarith
          have h2η : (2 : ℂ) + (η : ℂ) ≠ 0 := by
            intro h0; have := congr_arg Complex.re h0; simp at this; linarith
          have h2 : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * (ζ₀ * ((1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ)))) =
              (s : ℂ) * v * (1 - (1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ))) := by
            have hsv' := hsv_add
            push_cast at hsv' ⊢
            linear_combination ((1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ))) * hsv'
          rw [h2]; push_cast; field_simp [h1, h2η]; ring
        have hmem_b := Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) (η / 2 : ℂ) (le_of_lt hr₀_lt) le_rfl
            (by rw [Metric.mem_closedBall, dist_zero_right, show (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith))
        dsimp [wr]; rw [harg]
        refine hloc_Us _ (by positivity) ?_ ?_
        · have hnorm := Metric.mem_ball.mp hmem_b
          rw [dist_zero_right, harg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
          exact hnorm
        · rw [div_lt_iff₀ (by linarith)]; nlinarith [hη_pos, hη_lt, hs_pos]
      have hseg_conn : IsPreconnected
          ((fun τ : ℝ => wr (s * ρ) (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) '' Set.Icc 0 1) := by
        refine isPreconnected_Icc.image _ ?_
        have hlin : Continuous (fun τ : ℝ => ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u) := by fun_prop
        have hM_c : ContinuousOn M (Metric.closedBall 0 η) := by
          dsimp [M]
          refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
            (continuousOn_const.add continuousOn_id) (fun w hw h0 => ?_))
          have h1 : w = -1 := eq_neg_of_add_eq_zero_right h0
          rw [Metric.mem_closedBall, dist_zero_right, h1, norm_neg, norm_one] at hw; linarith
        have hseg_cb : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
            ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u ∈ Metric.closedBall (0 : ℂ) η := by
          intro τ hτ
          rw [Metric.mem_closedBall, dist_zero_right]
          have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
          calc
            ‖((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u‖
                ≤ (1 - τ) * (η / 2) + τ * ‖u‖ := by
                  refine le_trans (norm_add_le _ _) ?_
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
                    show ‖(η / 2 : ℂ)‖ = η / 2 by
                      have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
                      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
            _ ≤ η := by nlinarith [hτ.1, hτ.2, hη_pos]
        have hM_comp : ContinuousOn (fun τ : ℝ => M (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) (Set.Icc 0 1) :=
          hM_c.comp hlin.continuousOn hseg_cb
        have harg_c : ContinuousOn (fun τ : ℝ => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) (Set.Icc 0 1) :=
          continuousOn_const.add (continuousOn_const.mul hM_comp)
        exact hloc_diff.continuousOn.comp harg_c (fun τ hτ =>
          Metric.ball_subset_ball (min_le_left _ _) (harg_small (s * ρ) _ (le_of_lt hr₀_lt) le_rfl (hseg_cb τ hτ)))
      rcases hUs_comp with ⟨p₀, hp₀, hUs_eq⟩
      rw [hUs_eq] at hbase_in ⊢
      have heq_comp : connectedComponentIn (P.eval ⁻¹' tangentDisc v s) p₀ =
          connectedComponentIn (P.eval ⁻¹' tangentDisc v s) (wr (s * ρ) (η / 2 : ℂ)) :=
        connectedComponentIn_eq hbase_in
      rw [heq_comp]
      exact hseg_conn.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
        (by rintro _ ⟨τ, hτ, rfl⟩; exact hseg_in τ hτ) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have hgs_harm : InnerProductSpace.HarmonicOnNhd gs (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) := by
      intro u hu
      have hopen_h : IsOpen (Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}) :=
        Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
      have hφs_wr_an : AnalyticAt ℂ (fun w => φs (wr (s * ρ) w)) u := by
        have hwr_in : wr (s * ρ) u ∈ Us := hwr_Us_cl u ⟨Metric.ball_subset_closedBall hu.1, hu.2⟩
        have hM_an : AnalyticAt ℂ M u := by
          dsimp [M]
          refine analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).div
            (analyticAt_const.add analyticAt_id) (by
              intro h0; have := congr_arg Complex.re h0; simp at this; linarith [show 0 < u.re from hu.2]))
        have harg_b := Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl (Metric.ball_subset_closedBall hu.1))
        have harg_an : AnalyticAt ℂ (fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w) u :=
          analyticAt_const.add (analyticAt_const.mul hM_an)
        have hwr_an : AnalyticAt ℂ (wr (s * ρ)) u :=
          AnalyticAt.comp (g := loc) (f := fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w)
            ((hloc_diff.analyticOnNhd Metric.isOpen_ball) _ harg_b) harg_an
        exact ((hφs_diff.analyticOnNhd hUs_open) _ hwr_in).comp hwr_an
      have hφs_ne0 : φs (wr (s * ρ) u) ≠ 0 := by
        intro h0
        have heq := hφs_bij.injOn (hwr_Us_cl u ⟨Metric.ball_subset_closedBall hu.1, hu.2⟩) hz (h0.trans hφs_z.symm)
        have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
          (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl (Metric.ball_subset_closedBall hu.1)))
        have hnear := hloc_away_z hmem
        rw [dist_eq_norm, hloc0, sub_zero] at hnear
        change ‖wr (s * ρ) u‖ < ‖z‖ / 2 at hnear
        rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
      have hev : gs =ᶠ[𝓝 u] fun w => -Real.log ‖φs (wr (s * ρ) w)‖ :=
        Filter.eventually_of_mem (hopen_h.mem_nhds hu) (fun w hw => by dsimp [gs]; rw [if_pos (show 0 < w.re from hw.2)])
      exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hφs_wr_an.harmonicAt_log_norm hφs_ne0).neg
    have hgs_cont : ContinuousOn gs (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) := by
      intro u hu
      by_cases hre : 0 < u.re
      · have hwr_in : wr (s * ρ) u ∈ Us := hwr_Us_cl u ⟨hu.1, hre⟩
        have harg_b := Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl hu.1)
        have hM_c : ContinuousAt M u := by
          dsimp [M]; refine continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.add continuousAt_id) (by intro h0; have := congr_arg Complex.re h0; simp at this; linarith))
        have harg_c : ContinuousAt (fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w) u :=
          continuousAt_const.add (continuousAt_const.mul hM_c)
        have hwr_c : ContinuousAt (wr (s * ρ)) u :=
          ContinuousAt.comp (g := loc) (f := fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w)
            (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt harg_c
        have hφs_c : ContinuousAt (fun w => φs (wr (s * ρ) w)) u :=
          (hφs_diff.differentiableAt (hUs_open.mem_nhds hwr_in)).continuousAt.comp hwr_c
        have hφs_ne0 : φs (wr (s * ρ) u) ≠ 0 := by
          intro h0
          have heq := hφs_bij.injOn hwr_in hz (h0.trans hφs_z.symm)
          have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
            (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl hu.1))
          have hnear := hloc_away_z hmem
          rw [dist_eq_norm, hloc0, sub_zero] at hnear
          change ‖wr (s * ρ) u‖ < ‖z‖ / 2 at hnear
          rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
        have hev : gs =ᶠ[𝓝 u] fun w => -Real.log ‖φs (wr (s * ρ) w)‖ :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
            (fun w hw => by dsimp [gs]; rw [if_pos (show 0 < w.re from hw)])
        exact ((hφs_c.norm.log (norm_ne_zero_iff.mpr hφs_ne0)).neg.congr hev.symm).continuousWithinAt
      · -- At `u.re = 0`: `wr (s ρ) w → wr (s ρ) u ∈ frontier Us`, so `‖φs (wr (s ρ) w)‖ → 1` and `gs w → 0`!
        have hgu0 : gs u = 0 := by dsimp [gs]; rw [if_neg hre]
        rw [ContinuousWithinAt, hgu0, Metric.tendsto_nhds]
        intro ε hε
        -- Since `φs : Us ≃ 𝔻` is a homeomorphism and `wr (s ρ) u ∉ Us` (because `‖P(wr (s ρ) u) - s v‖ = s ρ`),
        -- for any `R₁ < 1`, `φs⁻¹(closedBall 0 R₁)` is compact in `Us`, hence bounded away from `wr (s ρ) u`!
        set R₁ : ℝ := Real.exp (-ε / 2)
        have hR₁_lt1 : R₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        have hR₁_pos : 0 < R₁ := Real.exp_pos _
        have hinv_s := differentiableOn_invFunOn_of_bijOn hUs_open Metric.isOpen_ball hφs_diff hφs_bij
        set φsinv := Function.invFunOn φs Us
        have hK_comp : IsCompact (φsinv '' Metric.closedBall 0 R₁) :=
          (isCompact_closedBall (0 : ℂ) R₁).image_of_continuousOn
            (hinv_s.1.continuousOn.mono (Metric.closedBall_subset_ball hR₁_lt1))
        have hK_sub_Us : φsinv '' Metric.closedBall 0 R₁ ⊆ Us := by
          rintro _ ⟨w, hw, rfl⟩
          exact hinv_s.2.2.2 w (Metric.closedBall_subset_ball hR₁_lt1 hw)
        have harg_b := Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl hu.1)
        have hwr_u_notin : wr (s * ρ) u ∉ Us := by
          intro hmem
          have hlt : ‖P.eval (wr (s * ρ) u) - (s : ℂ) * v‖ < s * ρ := hUs_sub hmem
          dsimp [wr] at hlt; rw [hloc_inv _ harg_b, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hsρ_pos)] at hlt
          have hu_re0 : u.re = 0 := le_antisymm (not_lt.mp hre) hu.2
          have hMu1 : ‖M u‖ = 1 := by
            dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
            have hsq : ‖1 - u‖ ^ 2 = ‖1 + u‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
              simp [Complex.normSq_apply, hu_re0]
            have hne : ‖1 + u‖ ≠ 0 := norm_ne_zero_iff.mpr (by
              intro h0; have := congr_arg Complex.re h0; simp [hu_re0] at this)
            have heq : ‖1 - u‖ = ‖1 + u‖ := by nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
            rw [heq, div_self hne]
          rw [hMu1, mul_one] at hlt
          exact lt_irrefl _ hlt
        have hwr_u_notK : wr (s * ρ) u ∉ φsinv '' Metric.closedBall 0 R₁ := fun h => hwr_u_notin (hK_sub_Us h)
        have hM_c : ContinuousAt M u := by
          dsimp [M]; refine continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.add continuousAt_id) (by
              intro h0; have := congr_arg Complex.re h0; simp [le_antisymm (not_lt.mp hre) hu.2] at this))
        have harg_c : ContinuousAt (fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w) u :=
          continuousAt_const.add (continuousAt_const.mul hM_c)
        have hwr_c : ContinuousAt (wr (s * ρ)) u :=
          ContinuousAt.comp (g := loc) (f := fun w => (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M w)
            (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt harg_c
        have hev_out : ∀ᶠ w in 𝓝 u, wr (s * ρ) w ∉ φsinv '' Metric.closedBall 0 R₁ :=
          hwr_c.eventually (hK_comp.isClosed.isOpen_compl.mem_nhds hwr_u_notK)
        filter_upwards [nhdsWithin_le_nhds hev_out, self_mem_nhdsWithin] with w hw_out hw_set
        rw [Real.dist_eq, sub_zero]
        by_cases hw_re : 0 < w.re
        · dsimp [gs]; rw [if_pos hw_re]
          have hwr_in : wr (s * ρ) w ∈ Us := hwr_Us_cl w ⟨hw_set.1, hw_re⟩
          have hnorm_lt1 : ‖φs (wr (s * ρ) w)‖ < 1 := hφs_norm_lt1 _ hwr_in
          have hnorm_gt : R₁ < ‖φs (wr (s * ρ) w)‖ := by
            by_contra hle; push Not at hle
            exact hw_out ⟨φs (wr (s * ρ) w), by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
              hinv_s.2.1 _ hwr_in⟩
          have hlog_neg : Real.log ‖φs (wr (s * ρ) w)‖ < 0 :=
            Real.log_neg (lt_trans hR₁_pos hnorm_gt) hnorm_lt1
          have hlog_gt : -ε / 2 < Real.log ‖φs (wr (s * ρ) w)‖ := by
            rw [← Real.log_exp (-ε / 2)]
            exact Real.log_lt_log hR₁_pos hnorm_gt
          rw [abs_of_pos (by linarith)]
          linarith
        · dsimp [gs]; rw [if_neg hw_re, abs_zero]; exact hε
    have hgs_zero : ∀ y : ℝ, |y| ≤ η → gs ((y : ℂ) * Complex.I) = 0 := fun y _ => by
      dsimp [gs]; rw [if_neg (by simp)]
    have hsemi_lim := odd_reflection_radial_deriv_eq_semicircle_integral hη_pos hgs_harm hgs_cont hgs_zero
    exact tendsto_nhds_unique hgs_deriv hsemi_lim
  exact hgs_semi

private lemma cor_2_2_exterior_riemann_map
    {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (hs_pos : 0 < s)
    {z : ℂ} {r_reg r : ℝ} (hr1 : r_reg < r) (hr2 : r < s * ‖v‖)
    (hreg_all : ∀ r : ℝ, r_reg < r → r < s * ‖v‖ → ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c - (s : ℂ) * v‖ ≠ r)
    (hUr_open : IsOpen (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hz_Ur : z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z)
    (hUr_front : ∀ b ∈ frontier (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z), ‖P.eval b - (s : ℂ) * v‖ = r)
    {φr ψr_in : ℂ → ℂ}
    (hψr_diff : DifferentiableOn ℂ ψr_in (Metric.ball 0 1))
    (hφr_bij : BijOn φr (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) (Metric.ball 0 1))
    (hψr_bij : BijOn ψr_in (Metric.ball 0 1) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hleft_in : ∀ w ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z, ψr_in (φr w) = w)
    (hright_in : ∀ w ∈ Metric.ball (0 : ℂ) 1, φr (ψr_in w) = w)
    (hφrz : φr z = 0) :
    ∃ g_ext : ℂ → ℂ,
      DifferentiableOn ℂ g_ext (Metric.ball 0 1) ∧ InjOn g_ext (Metric.ball 0 1) ∧ g_ext 0 = 0 ∧
      BijOn (fun w => z + (g_ext w)⁻¹) (Metric.ball 0 1 \ {0})
        (closure (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))ᶜ := by
  set ρ : ℝ := ‖v‖
  let Ur : ℝ → Set ℂ := fun r' => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'} z
  -- Construct exterior Riemann map `g_ext : 𝔻 ≃ E_r = {0} ∪ {(w - z)⁻¹ | w ∈ (closure (Ur r))ᶜ}`!
  set Ωstar : Set ℂ := (closure (Ur r))ᶜ
  set Er : Set ℂ := {0} ∪ (fun w : ℂ => (w - z)⁻¹) '' Ωstar
  -- `Ur r` is bounded (since `‖P w - s v‖ < r` is bounded for `deg P ≥ 2`), so `0 ∈ interior Er` and `Er` is open!
  have hUr_bdd : Bornology.IsBounded (Ur r) := by
    have hlead_ne : P.leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (by intro h0; have := hP.1; rw [h0, Polynomial.natDegree_zero] at this; omega)
    set B : ℝ := ∑ j ∈ Finset.range d, ‖P.coeff j‖
    set M : ℝ := max 1 (max (2 * B / ‖P.leadingCoeff‖) (2 * (r + s * ρ) / ‖P.leadingCoeff‖ + 1))
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, fun w hw => ?_⟩
    have hPw : ‖P.eval w‖ ≤ r + s * ρ := by
      have h1 : ‖P.eval w - (s : ℂ) * v‖ < r := connectedComponentIn_subset _ z hw
      have h2 := norm_sub_norm_le (P.eval w) ((s : ℂ) * v)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h2
      linarith
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have hw1 : 1 ≤ ‖w‖ := le_trans (le_max_left _ _) (le_of_lt hgt)
    have hsum : P.eval w = ∑ j ∈ Finset.range (d + 1), P.coeff j * w ^ j :=
      Polynomial.eval_eq_sum_range' (p := P) (by rw [hP.1]; omega) w
    have htail : ‖P.eval w - P.leadingCoeff * w ^ d‖ ≤ B * ‖w‖ ^ (d - 1) := by
      rw [hsum, Finset.sum_range_succ, ← hP.1, ← Polynomial.leadingCoeff, hP.1, add_sub_cancel_right]
      calc
        ‖∑ j ∈ Finset.range d, P.coeff j * w ^ j‖ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j * w ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range d, ‖P.coeff j‖ * ‖w‖ ^ (d - 1) :=
              Finset.sum_le_sum (fun j hj => by
                rw [norm_mul, norm_pow]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (by have := Finset.mem_range.mp hj; omega)) (norm_nonneg _))
        _ = B * ‖w‖ ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have htri : ‖P.leadingCoeff‖ * ‖w‖ ^ d - B * ‖w‖ ^ (d - 1) ≤ ‖P.eval w‖ := by
      have h1 := norm_sub_norm_le (P.leadingCoeff * w ^ d) (P.leadingCoeff * w ^ d - P.eval w)
      rw [sub_sub_cancel, norm_mul, norm_pow, norm_sub_rev] at h1; linarith
    have hlead_pos : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr hlead_ne
    have h1 : 2 * B ≤ ‖P.leadingCoeff‖ * ‖w‖ := by
      have := (div_lt_iff₀ hlead_pos).mp (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt)
      linarith
    have h2 : 2 * (r + s * ρ) < ‖P.leadingCoeff‖ * ‖w‖ := by
      have hgt2 : 2 * (r + s * ρ) / ‖P.leadingCoeff‖ < ‖w‖ := by
        linarith [lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt]
      have hmul := (div_lt_iff₀ hlead_pos).mp hgt2; linarith
    have hpow : ‖w‖ ^ d = ‖w‖ ^ (d - 1) * ‖w‖ := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    have hpow_ge1 : 1 ≤ ‖w‖ ^ (d - 1) := one_le_pow₀ hw1
    have h3 : (‖P.leadingCoeff‖ / 2) * ‖w‖ ≤ ‖P.eval w‖ := by
      have ha : (‖P.leadingCoeff‖ / 2) * ‖w‖ * ‖w‖ ^ (d - 1) ≤ ‖P.leadingCoeff‖ * ‖w‖ ^ d - B * ‖w‖ ^ (d - 1) := by
        rw [hpow]; nlinarith [pow_nonneg (norm_nonneg w) (d - 1)]
      have hb : (‖P.leadingCoeff‖ / 2) * ‖w‖ ≤ (‖P.leadingCoeff‖ / 2) * ‖w‖ * ‖w‖ ^ (d - 1) := by
        nlinarith [mul_pos (half_pos hlead_pos) (lt_of_lt_of_le zero_lt_one hw1)]
      linarith
    linarith
  have hEr_open : IsOpen Er := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    rcases hu with rfl | ⟨w, hw, rfl⟩
    · obtain ⟨MR, hMR⟩ := hUr_bdd.closure.subset_closedBall z
      set δe : ℝ := (max MR 1 + 1)⁻¹
      refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by positivity : 0 < δe)) (fun x hx => ?_)
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · right
        refine ⟨z + x⁻¹, ?_, by simp⟩
        intro hcl
        have hle : ‖z + x⁻¹ - z‖ ≤ MR := by simpa [Metric.mem_closedBall, dist_eq_norm] using hMR hcl
        rw [add_sub_cancel_left, norm_inv] at hle
        have hx_lt : ‖x‖ < δe := by simpa [Metric.mem_ball, dist_zero_right] using hx
        have hinv_gt : max MR 1 + 1 < ‖x‖⁻¹ := by
          have hm : ‖x‖ * (max MR 1 + 1) < 1 := by
            have hpos : 0 < max MR 1 + 1 := by positivity
            have h1 : ‖x‖ < 1 / (max MR 1 + 1) := by dsimp [δe] at hx_lt; rwa [inv_eq_one_div] at hx_lt
            exact (lt_div_iff₀ hpos).mp h1
          rw [inv_eq_one_div]
          exact (lt_div_iff₀ (norm_pos_iff.mpr hx0)).mpr (by linarith)
        linarith [le_max_left MR 1]
    · have hw_ne : w - z ≠ 0 := sub_ne_zero.mpr (fun h0 => hw (subset_closure (h0 ▸ hz_Ur)))
      have hc : ContinuousAt (fun y : ℂ => z + y⁻¹) (w - z)⁻¹ :=
        continuousAt_const.add (continuousAt_inv₀ (inv_ne_zero hw_ne))
      have hval : z + ((w - z)⁻¹)⁻¹ = w := by simp
      have hmem := hc.eventually ((isClosed_closure (s := Ur r)).isOpen_compl.mem_nhds
        (by change z + ((w - z)⁻¹)⁻¹ ∈ Ωstar; rwa [hval]))
      filter_upwards [hmem, isClosed_singleton.isOpen_compl.mem_nhds (inv_ne_zero hw_ne)] with y hy hy0
      exact Or.inr ⟨z + y⁻¹, hy, by simp⟩
  -- Take the connected component `Er0` of `0` in `Er`!
  -- Since `Er` is bounded (`z ∈ interior (Ur r)`), `Er0` is open, connected, bounded, and has `HasNoHoles`!
  set Er0 : Set ℂ := connectedComponentIn Er 0
  have hEr0_open : IsOpen Er0 := hEr_open.connectedComponentIn
  have hEr0_conn : IsConnected Er0 := ⟨⟨0, mem_connectedComponentIn (Or.inl rfl)⟩, isPreconnected_connectedComponentIn⟩
  have hEr0_sub : Er0 ⊆ Er := connectedComponentIn_subset Er 0
  have hEr0_bdd : Bornology.IsBounded Er0 := by
    obtain ⟨δz, hδz, hball_z⟩ := Metric.isOpen_iff.mp hUr_open z hz_Ur
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨δz⁻¹, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hEr0_sub hu with rfl | ⟨w, hw, rfl⟩
    · simp; positivity
    · have hge : δz ≤ ‖w - z‖ := by
        by_contra hlt; push Not at hlt
        exact hw (subset_closure (hball_z (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)))
      rw [norm_inv]
      exact inv_anti₀ hδz hge
  have hEr0_proper : Er0 ≠ Set.univ := by
    intro huniv
    obtain ⟨M, hM⟩ := hEr0_bdd.subset_closedBall (0 : ℂ)
    have hbig : ((max M 0 + 1 : ℝ) : ℂ) ∈ Er0 := by rw [huniv]; trivial
    have hle : ‖((max M 0 + 1 : ℝ) : ℂ)‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hbig
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle; linarith [le_max_left M 0]
  -- `HasNoHoles Er0`: if `W` is bounded connected open with `frontier W ⊆ Er0`, then `W ⊆ Er0`!
  -- Why? Because `Erᶜ = (fun w => (w - z)⁻¹) '' (closure (Ur r) \ {z})` is CONNECTED (closure of connected `Ur r`, punctured at `z` — wait, `Ur r \ {z}` is connected because `φr : Ur r ≃ 𝔻` maps `Ur r \ {z}` onto `𝔻 \ {0}`, which IS connected!!), and `Er0ᶜ` has NO bounded component separated from `∞`!
  have hEr0_nh : HasNoHoles Er0 := by
    refine ⟨hEr0_open, hEr0_conn, fun W hW_open hW_conn hW_bdd hW_front => ?_⟩
    -- Show `W ⊆ Er`: otherwise `∃ u ∈ W \ Er`, so `u ∈ Erᶜ = ι '' (closure (Ur r) \ {z})`.
    -- Since `Erᶜ` is connected and unbounded (contains points of norm `→ ∞` as `w → z`!), `Erᶜ` meets `W` and `Wᶜ`,
    -- so `Erᶜ` MUST meet `frontier W ⊆ Er0 ⊆ Er`, contradiction!
    have hUr_punc_conn : IsConnected (Ur r \ {z}) := by
      have hD_punc : IsConnected (Metric.ball (0 : ℂ) 1 \ {0}) := by
        refine ⟨⟨1 / 2, by rw [Metric.mem_ball, dist_zero_right]; norm_num, by norm_num⟩, ?_⟩
        -- `ball 0 1 \ {0}` is the continuous image of `Ioo 0 1 × ℝ` under `(ρ, θ) ↦ ρ e^{i θ}`!
        have himg : (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
            (Set.Ioo 0 1 ×ˢ Set.univ) = Metric.ball (0 : ℂ) 1 \ {0} := by
          ext w; constructor
          · rintro ⟨⟨ρ, θ⟩, ⟨⟨h1, h2⟩, _⟩, rfl⟩
            refine ⟨by rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt h1), Complex.norm_exp_ofReal_mul_I, mul_one]; exact h2,
              mul_ne_zero (by exact_mod_cast ne_of_gt h1) (Complex.exp_ne_zero _)⟩
          · rintro ⟨hw1, hw0⟩
            have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
            have hlt1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw1
            exact ⟨(‖w‖, w.arg), ⟨⟨hpos, hlt1⟩, Set.mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
        rw [← himg]
        exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop : Continuous _).continuousOn
      have himg_ψ : ψr_in '' (Metric.ball 0 1 \ {0}) = Ur r \ {z} := by
        ext w; constructor
        · rintro ⟨u, ⟨hu1, hu0⟩, rfl⟩
          refine ⟨hψr_bij.mapsTo hu1, fun heq => hu0 ?_⟩
          have heq' : ψr_in u = z := heq
          rw [← hright_in u hu1, heq', hφrz]; rfl
        · rintro ⟨hwU, hwz⟩
          exact ⟨φr w, ⟨hφr_bij.mapsTo hwU, fun h0 => hwz (hφr_bij.injOn hwU hz_Ur (h0.trans hφrz.symm))⟩,
            hleft_in w hwU⟩
      rw [← himg_ψ]
      exact hD_punc.image ψr_in (hψr_diff.continuousOn.mono Set.diff_subset)
    have hcl_punc_conn : IsConnected (closure (Ur r) \ {z}) := by
      refine ⟨hUr_punc_conn.nonempty.mono (fun w hw => ⟨subset_closure hw.1, hw.2⟩), ?_⟩
      -- `Ur r \ {z} ⊆ closure (Ur r) \ {z} ⊆ closure (Ur r \ {z})`!
      refine hUr_punc_conn.isPreconnected.subset_closure (fun w hw => ⟨subset_closure hw.1, hw.2⟩) ?_
      rintro w ⟨hw_cl, hwz⟩
      rw [Metric.mem_closure_iff] at hw_cl ⊢
      intro ε hε
      obtain ⟨y, hyU, hyd⟩ := hw_cl (min ε (‖w - z‖ / 2)) (lt_min hε (half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hwz))))
      refine ⟨y, ⟨hyU, ?_⟩, lt_of_lt_of_le hyd (min_le_left _ _)⟩
      intro hyz; subst hyz
      have hlt := lt_of_lt_of_le hyd (min_le_right _ _)
      rw [dist_eq_norm] at hlt; linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hwz)]
    have hEr_compl_eq : Erᶜ = (fun w : ℂ => (w - z)⁻¹) '' (closure (Ur r) \ {z}) := by
      ext u; constructor
      · intro hu
        have hu0 : u ≠ 0 := fun h0 => hu (Or.inl h0)
        refine ⟨z + u⁻¹, ⟨?_, by simp [hu0]⟩, by simp⟩
        by_contra hnot
        exact hu (Or.inr ⟨z + u⁻¹, hnot, by simp⟩)
      · rintro ⟨w, ⟨hw_cl, hwz⟩, rfl⟩
        rintro (h0 | ⟨w', hw', heq⟩)
        · exact inv_ne_zero (sub_ne_zero.mpr hwz) h0
        · have hww' : w = w' := by
            have h1 := inv_injective heq
            linear_combination -h1
          exact hw' (hww' ▸ hw_cl)
    have hEr_compl_conn : IsConnected Erᶜ := by
      rw [hEr_compl_eq]
      exact hcl_punc_conn.image (fun w => (w - z)⁻¹)
        ((continuousOn_id.sub continuousOn_const).inv₀ (fun w hw => sub_ne_zero.mpr hw.2))
    have hW_sub_Er : W ⊆ Er := by
      intro u hu
      by_contra hu_out
      obtain ⟨MR, hMR⟩ := hW_bdd.subset_closedBall (0 : ℂ)
      -- Pick `y ∈ Erᶜ \ W` by taking `w ∈ Ur r` very close to `z` so `‖(w - z)⁻¹‖ > max MR 0 + 1`!
      obtain ⟨δz, hδz, hball_z⟩ := Metric.isOpen_iff.mp hUr_open z hz_Ur
      set step : ℝ := min (δz / 2) ((max MR 0 + 2)⁻¹)
      have hstep_pos : 0 < step := lt_min (half_pos hδz) (by positivity)
      set w_far : ℂ := z + (step : ℂ)
      have hw_far_mem : w_far ∈ closure (Ur r) \ {z} :=
        ⟨subset_closure (hball_z (by
          rw [Metric.mem_ball, dist_eq_norm]; dsimp [w_far]
          rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hstep_pos)]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδz))),
          by
            dsimp [w_far]; intro h0
            have h0' : z + (step : ℂ) = z := h0
            have h1 : (step : ℂ) = 0 := by linear_combination h0'
            exact (by exact_mod_cast ne_of_gt hstep_pos : (step : ℂ) ≠ 0) h1⟩
      have hy_out_Er : (w_far - z)⁻¹ ∈ Erᶜ := by rw [hEr_compl_eq]; exact ⟨w_far, hw_far_mem, rfl⟩
      have hy_out_W : (w_far - z)⁻¹ ∉ W := by
        intro hmem
        have hle : ‖(w_far - z)⁻¹‖ ≤ MR := by simpa [Metric.mem_closedBall, dist_zero_right] using hMR hmem
        dsimp [w_far] at hle; rw [add_sub_cancel_left, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hstep_pos)] at hle
        have hstep_le : step ≤ (max MR 0 + 2)⁻¹ := min_le_right _ _
        have hinv_ge : max MR 0 + 2 ≤ step⁻¹ := by
          have hm : step * (max MR 0 + 2) ≤ 1 := by
            rw [inv_eq_one_div] at hstep_le
            exact (le_div_iff₀ (by positivity : 0 < max MR 0 + 2)).mp hstep_le
          rw [inv_eq_one_div]
          exact (le_div_iff₀ hstep_pos).mpr (by linarith)
        linarith [le_max_left MR 0]
      -- Since `Erᶜ` is connected and meets both `W` (`u`) and `Wᶜ` (`(w_far - z)⁻¹`), it meets `frontier W ⊆ Er0 ⊆ Er`!
      have hmeet : (Erᶜ ∩ frontier W).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hcov : Erᶜ ⊆ W ∪ (closure W)ᶜ := fun x hx => by
          by_cases h1 : x ∈ W
          · exact Or.inl h1
          · right; intro hcl
            have hf : x ∈ frontier W := ⟨hcl, by rwa [hW_open.interior_eq]⟩
            have : x ∈ (∅ : Set ℂ) := hempty ▸ ⟨hx, hf⟩
            exact this
        rcases hEr_compl_conn.isPreconnected W (closure W)ᶜ hW_open isClosed_closure.isOpen_compl hcov
            ⟨u, hu_out, hu⟩ ⟨(w_far - z)⁻¹, hy_out_Er, by
              intro hcl
              have hf : (w_far - z)⁻¹ ∈ frontier W := ⟨hcl, by rwa [hW_open.interior_eq]⟩
              have : (w_far - z)⁻¹ ∈ (∅ : Set ℂ) := hempty ▸ ⟨hy_out_Er, hf⟩
              exact this⟩ with ⟨x, _, hxW, hxnc⟩
        exact hxnc (subset_closure hxW)
      rcases hmeet with ⟨x, hx_out, hx_front⟩
      exact hx_out (hEr0_sub (hW_front hx_front))
    -- Since `W` is connected, `W ⊆ Er`, and `frontier W` is nonempty and meets `Er0`, `W ⊆ Er0`!
    have hfront_ne : (frontier W).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcl_W : IsClosed W := isClosed_of_closure_subset (fun x hx => by
        by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hx, by rwa [hW_open.interior_eq]⟩)
      have hclopen : IsClopen W := ⟨hcl_W, hW_open⟩
      have hW_univ : W = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hW_conn.nonempty.ne_empty
      obtain ⟨M, hM⟩ := hW_bdd.subset_closedBall (0 : ℂ)
      have hbig : ((max M 0 + 1 : ℝ) : ℂ) ∈ W := by rw [hW_univ]; trivial
      have hle : ‖((max M 0 + 1 : ℝ) : ℂ)‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hbig
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle; linarith [le_max_left M 0]
    obtain ⟨b, hb_front⟩ := hfront_ne
    have hW_cl_conn : IsPreconnected (W ∪ {b}) :=
      hW_conn.isPreconnected.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.mpr hb_front.1))
    have hunion := hW_cl_conn.union b (Or.inr rfl) (hW_front hb_front) hEr0_conn.isPreconnected
    intro w hw
    exact hunion.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn (Or.inl rfl)))
      (union_subset (union_subset hW_sub_Er (singleton_subset_iff.mpr (hEr0_sub (hW_front hb_front)))) hEr0_sub)
      (Or.inl (Or.inl hw))
  -- Apply Riemann Mapping Theorem to `Er0` at `0`!
  obtain ⟨φ_ext, g_ext, _, hg_diff, hφe_bij, hg_bij, hleft_e, hright_e, hφe0, _, _⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hEr0_nh) hEr0_proper
      (mem_connectedComponentIn (Or.inl rfl))
  have hg0 : g_ext 0 = 0 := by
    calc g_ext 0 = g_ext (φ_ext 0) := by rw [hφe0]
      _ = 0 := hleft_e 0 (mem_connectedComponentIn (Or.inl rfl))
  -- Notice `Ωstar_0 := (fun u => z + u⁻¹) '' (Er0 \ {0})` is the unbounded component of `(closure (Ur r))ᶜ`,
  -- and every `wr r (-t)` for small `t > 0` lies in `Ωstar_0`!
  -- Wait: let's check `wr r (-t) ∈ Ωstar_0` for small `t > 0`!
  -- Because `b_r = wr r 0 ∈ frontier (Ur r)` is accessible from `∞`? Wait: `b_r` is near `0`!
  -- Is `0 ∈ (closure (Ur r))ᶜ` in the SAME component as `∞`?
  -- YES! Look at `0`: `0 ∉ closure (Ur r)` (since `‖P 0 - s v‖ = s ρ > r`), and along the ray `t ↦ wr r (-t)` (`t ≥ 0`),
  -- `‖P(wr r (-t)) - s v‖ = r * (1 + t)/(1 - t) > r`!
  -- Wait: could `(closure (Ur r))ᶜ` even have ANY bounded component?
  -- NO!! Because `Ur r` has `HasNoHoles`, so `(closure (Ur r))ᶜ` IS CONNECTED (if `Ω_b` were a bounded component of `(closure (Ur r))ᶜ`,
  -- then `frontier Ω_b ⊆ closure (Ur r)` — wait, `Ur r` is a component of `{‖P - s v‖ < r}`, and on `Ω_b`, `‖P - s v‖ ≤ r` on `frontier Ω_b`
  -- forces `‖P - s v‖ < r` on `Ω_b` by Maximum Modulus Principle (`P` is nonconstant!), so `Ω_b ⊆ {‖P - s v‖ < r}` is disjoint from `Ur r`,
  -- wait: if `‖P - s v‖ = r` on `frontier Ω_b` and `‖P - s v‖ < r` on `Ω_b`, then `Ω_b` would be another component of `{‖P - s v‖ < r}` whose frontier meets `frontier (Ur r)` at a point where `P' = 0` — IMPOSSIBLE because `r` is a REGULAR level `∀ c, P' c = 0 → ‖P c - s v‖ ≠ r`!!)
  have hΩstar_eq : Er0 = Er := by
    -- Prove `Ωstar = (closure (Ur r))ᶜ` is connected, hence `Er` is connected, so `Er0 = Er`!
    have hEr_conn : IsConnected Er := by
      refine ⟨⟨0, Or.inl rfl⟩, ?_⟩
      -- Every component of `Er` not containing `0` corresponds to a bounded component `Ω_b` of `(closure (Ur r))ᶜ`!
      -- By MMP on `P - s v`, `Ω_b ⊆ {‖P - s v‖ < r}` has `frontier Ω_b ⊆ frontier (Ur r)` where `‖P - s v‖ = r`.
      -- At any `b ∈ frontier Ω_b ⊆ frontier (Ur r)`, since `r` is regular (`P' b ≠ 0`), `P` is a local diffeomorphism at `b`,
      -- so `P⁻¹({‖w - s v‖ < r})` near `b` is a CONNECTED half-disc, forcing `Ω_b` and `Ur r` to meet — contradiction!
      by_contra hnot
      have hEr0_sub' : Er0 ⊆ Er := hEr0_sub
      have hEr_diff_open : IsOpen (Er \ Er0) := by
        -- Every component of open `Er` is open, so `Er \ Er0` is a union of open components!
        rw [isOpen_iff_mem_nhds]
        rintro u ⟨huE, hu0⟩
        have hcomp_open : IsOpen (connectedComponentIn Er u) := hEr_open.connectedComponentIn
        refine Filter.mem_of_superset (hcomp_open.mem_nhds (mem_connectedComponentIn huE)) (fun x hx => ?_)
        refine ⟨connectedComponentIn_subset Er u hx, fun hx0 => hu0 ?_⟩
        have hx0' : x ∈ connectedComponentIn Er 0 := hx0
        have heq : connectedComponentIn Er 0 = connectedComponentIn Er u :=
          (connectedComponentIn_eq hx0').trans (connectedComponentIn_eq hx).symm
        change u ∈ connectedComponentIn Er 0
        rw [heq]; exact mem_connectedComponentIn huE
      have hdiff_ne : (Er \ Er0).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have heq : Er = Er0 := subset_antisymm (fun x hx => by
          by_contra hx0; exact (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hx, hx0⟩) hEr0_sub
        exact hnot (heq ▸ hEr0_conn.isPreconnected)
      obtain ⟨u₁, hu₁E, hu₁0⟩ := hdiff_ne
      have hu₁_ne0 : u₁ ≠ 0 := fun h0 => hu₁0 (h0 ▸ mem_connectedComponentIn (Or.inl rfl))
      rcases hu₁E with rfl | ⟨w₁, hw₁, rfl⟩
      · exact hu₁_ne0 rfl
      -- `Ω_b := connectedComponentIn Ωstar w₁` is bounded (otherwise `ι '' Ω_b` contains points near `0`, meeting `Er0`!)
      set Ωb : Set ℂ := connectedComponentIn Ωstar w₁
      have hΩb_open : IsOpen Ωb := isClosed_closure.isOpen_compl.connectedComponentIn
      have hΩb_conn : IsConnected Ωb := ⟨⟨w₁, mem_connectedComponentIn hw₁⟩, isPreconnected_connectedComponentIn⟩
      have hΩb_sub : Ωb ⊆ Ωstar := connectedComponentIn_subset Ωstar w₁
      have hΩb_bdd : Bornology.IsBounded Ωb := by
        obtain ⟨δe, hδe, hball_e⟩ := Metric.isOpen_iff.mp hEr0_open 0 (mem_connectedComponentIn (Or.inl rfl))
        rw [Metric.isBounded_iff_subset_closedBall z]
        refine ⟨δe⁻¹, fun w hw => ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hgt; push Not at hgt
        have hinv_mem : (w - z)⁻¹ ∈ Metric.ball (0 : ℂ) δe := by
          rw [Metric.mem_ball, dist_zero_right, norm_inv]
          exact (inv_lt_iff_one_lt_mul₀ (lt_trans (by positivity) hgt)).mpr
            (by have := (inv_lt_iff_one_lt_mul₀ hδe).mp hgt; linarith)
        have hinv_Er0 : (w - z)⁻¹ ∈ Er0 := hball_e hinv_mem
        have hι_conn : IsPreconnected ((fun y : ℂ => (y - z)⁻¹) '' Ωb) :=
          hΩb_conn.isPreconnected.image _ ((continuousOn_id.sub continuousOn_const).inv₀
            (fun y hy => sub_ne_zero.mpr (fun h0 => hΩb_sub hy (subset_closure (by have h0' : y = z := h0; rwa [h0'])))))
        have hι_sub : (fun y : ℂ => (y - z)⁻¹) '' Ωb ⊆ Er := by
          rintro _ ⟨y, hy, rfl⟩; exact Or.inr ⟨y, hΩb_sub hy, rfl⟩
        have hmem_Er0 : (w₁ - z)⁻¹ ∈ Er0 := by
          have heq := connectedComponentIn_eq hinv_Er0
          change (w₁ - z)⁻¹ ∈ connectedComponentIn Er 0
          rw [heq]
          exact hι_conn.subset_connectedComponentIn ⟨w, hw, rfl⟩ hι_sub ⟨w₁, mem_connectedComponentIn hw₁, rfl⟩
        exact hu₁0 hmem_Er0
      -- `frontier Ωb ⊆ frontier (Ur r)` (so `‖P - s v‖ = r` on `frontier Ωb`!)
      have hΩb_front : ∀ b ∈ frontier Ωb, b ∈ frontier (Ur r) := by
        intro b hb
        have hb_cl : b ∈ closure (Ur r) := by
          by_contra hb_out
          obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl b hb_out
          obtain ⟨y, hyΩ, hy_dist⟩ := Metric.mem_closure_iff.mp hb.1 ε hε
          have hy_b : y ∈ Metric.ball b ε := Metric.mem_ball.mpr (by rwa [dist_comm])
          have hb_in : b ∈ Ωb :=
            (hΩb_conn.isPreconnected.union y hyΩ hy_b (convex_ball b ε).isPreconnected).subset_connectedComponentIn
              (Or.inl (mem_connectedComponentIn hw₁)) (union_subset hΩb_sub hball) (Or.inr (Metric.mem_ball_self hε))
          exact hb.2 (by rwa [hΩb_open.interior_eq])
        refine ⟨hb_cl, ?_⟩
        intro hb_int
        obtain ⟨y, hy_in, hyΩ⟩ := mem_closure_iff_nhds.mp hb.1 (interior (Ur r)) (isOpen_interior.mem_nhds hb_int)
        exact hΩb_sub hyΩ (subset_closure (interior_subset hy_in))
      -- By MMP on `Ωb`, `‖P w - s v‖ ≤ r` on `Ωb`, and since `P` is nonconstant, `‖P w - s v‖ < r` on `Ωb`!
      have hΩb_lt : ∀ w ∈ Ωb, ‖P.eval w - (s : ℂ) * v‖ < r := by
        intro w hw
        have hdiff : DiffContOnCl ℂ (fun y => P.eval y - (s : ℂ) * v) Ωb :=
          (P.differentiable.sub (differentiable_const _)).diffContOnCl
        have hle : ∀ y ∈ Ωb, ‖P.eval y - (s : ℂ) * v‖ ≤ r := fun y hy =>
          Complex.norm_le_of_forall_mem_frontier_norm_le hΩb_bdd hdiff
            (fun b hb => le_of_eq (hUr_front b (hΩb_front b hb))) (subset_closure hy)
        rcases lt_or_eq_of_le (hle w hw) with hlt | heq
        · exact hlt
        · exfalso
          have hmax : IsMaxOn (norm ∘ fun y => P.eval y - (s : ℂ) * v) Ωb w :=
            fun y hy => by simp only [Function.comp_apply, heq]; exact hle y hy
          have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
            hΩb_conn.isPreconnected hΩb_open (P.differentiable.sub (differentiable_const _)).differentiableOn hw hmax
          have hP_const : ∀ y ∈ Ωb, P.eval y = P.eval w := fun y hy => by
            have h1 := hconst hy
            simp only [Pi.sub_apply, Function.const_apply] at h1
            linear_combination h1
          have hd0 : P.derivative.eval w = 0 := by
            have hev : (fun y => P.eval y) =ᶠ[𝓝 w] fun _ => P.eval w :=
              Filter.eventually_of_mem (hΩb_open.mem_nhds hw) hP_const
            rw [← (P.hasDerivAt w).deriv, hev.deriv_eq, deriv_const]
          exact hreg_all r hr1 hr2 w hd0 heq
      -- Pick ANY `b ∈ frontier Ωb ⊆ frontier (Ur r)`. Since `r` is regular, `P'(b) ≠ 0`, so `P` is a local diffeomorphism at `b`,
      -- which forces `Ωb` and `Ur r` to meet near `b` — contradiction!
      have hfront_ne : (frontier Ωb).Nonempty := by
        by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hcl_Ωb : IsClosed Ωb := isClosed_of_closure_subset (fun x hx => by
          by_contra hnot; exact (Set.eq_empty_iff_forall_notMem.mp hempty x) ⟨hx, by rwa [hΩb_open.interior_eq]⟩)
        have hclopen : IsClopen Ωb := ⟨hcl_Ωb, hΩb_open⟩
        have hΩb_univ : Ωb = Set.univ := isClopen_iff.mp hclopen |>.resolve_left hΩb_conn.nonempty.ne_empty
        obtain ⟨M, hM⟩ := hΩb_bdd.subset_closedBall (0 : ℂ)
        have hbig : ((max M 0 + 1 : ℝ) : ℂ) ∈ Ωb := by rw [hΩb_univ]; trivial
        have hle : ‖((max M 0 + 1 : ℝ) : ℂ)‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hbig
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle; linarith [le_max_left M 0]
      obtain ⟨b, hb_front⟩ := hfront_ne
      have hb_front_Ur : b ∈ frontier (Ur r) := hΩb_front b hb_front
      have hPb_eq : ‖P.eval b - (s : ℂ) * v‖ = r := hUr_front b hb_front_Ur
      have hP'b_ne : P.derivative.eval b ≠ 0 := fun h0 => hreg_all r hr1 hr2 b h0 hPb_eq
      have hP_an : AnalyticAt ℂ (fun y => P.eval y) b :=
        (P.differentiable.differentiableOn.analyticOnNhd isOpen_univ) b (Set.mem_univ b)
      have hderiv_ne : deriv (fun y => P.eval y) b ≠ 0 := by rwa [(P.hasDerivAt b).deriv]
      set loc_b := hP_an.hasStrictDerivAt.localInverse _ _ _ hderiv_ne
      have hloc_b_an := hP_an.analyticAt_localInverse hderiv_ne
      have hright_b : ∀ᶠ y in 𝓝 (P.eval b), P.eval (loc_b y) = y :=
        hP_an.hasStrictDerivAt.eventually_right_inverse hderiv_ne
      have hleft_b : ∀ᶠ x in 𝓝 b, loc_b (P.eval x) = x :=
        hP_an.hasStrictDerivAt.eventually_left_inverse hderiv_ne
      obtain ⟨εw, hεw, hball_w⟩ := Metric.eventually_nhds_iff_ball.mp
        ((hloc_b_an.eventually_analyticAt.mono (fun y hy => hy.continuousAt)).and hright_b)
      have hev_in_w : ∀ᶠ x in 𝓝 b, P.eval x ∈ Metric.ball (P.eval b) εw :=
        (P.continuous.tendsto b).eventually (Metric.ball_mem_nhds _ hεw)
      obtain ⟨εx, hεx, hball_x⟩ := Metric.eventually_nhds_iff_ball.mp (hev_in_w.and hleft_b)
      -- Pick `x₁ ∈ Ur r ∩ ball b εx` and `x₂ ∈ Ωb ∩ ball b εx`!
      obtain ⟨x₁, hx₁_Ur, hx₁_dist⟩ := Metric.mem_closure_iff.mp hb_front_Ur.1 εx hεx
      have hx₁_ball : x₁ ∈ Metric.ball b εx := Metric.mem_ball.mpr (by rwa [dist_comm])
      obtain ⟨x₂, hx₂_Ωb, hx₂_dist⟩ := Metric.mem_closure_iff.mp hb_front.1 εx hεx
      have hx₂_ball : x₂ ∈ Metric.ball b εx := Metric.mem_ball.mpr (by rwa [dist_comm])
      have hconv_w : IsPreconnected (Metric.ball (P.eval b) εw ∩ Metric.ball ((s : ℂ) * v) r) :=
        ((convex_ball (P.eval b) εw).inter (convex_ball ((s : ℂ) * v) r)).isPreconnected
      have himg_conn : IsPreconnected (loc_b '' (Metric.ball (P.eval b) εw ∩ Metric.ball ((s : ℂ) * v) r)) :=
        hconv_w.image loc_b (fun y hy => (hball_w y hy.1).1.continuousWithinAt)
      have himg_sub : loc_b '' (Metric.ball (P.eval b) εw ∩ Metric.ball ((s : ℂ) * v) r) ⊆
          {y : ℂ | ‖P.eval y - (s : ℂ) * v‖ < r} := by
        rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
        change ‖P.eval (loc_b y) - (s : ℂ) * v‖ < r
        rw [(hball_w y hy1).2]
        simpa [Metric.mem_ball, dist_eq_norm] using hy2
      have hx₁_in : x₁ ∈ loc_b '' (Metric.ball (P.eval b) εw ∩ Metric.ball ((s : ℂ) * v) r) :=
        ⟨P.eval x₁, ⟨(hball_x x₁ hx₁_ball).1, by
          rw [Metric.mem_ball, dist_eq_norm]; exact connectedComponentIn_subset _ z hx₁_Ur⟩,
          (hball_x x₁ hx₁_ball).2⟩
      have hx₂_in : x₂ ∈ loc_b '' (Metric.ball (P.eval b) εw ∩ Metric.ball ((s : ℂ) * v) r) :=
        ⟨P.eval x₂, ⟨(hball_x x₂ hx₂_ball).1, by
          rw [Metric.mem_ball, dist_eq_norm]; exact hΩb_lt x₂ hx₂_Ωb⟩,
          (hball_x x₂ hx₂_ball).2⟩
      have hx₂_Ur : x₂ ∈ Ur r := by
        have heq := connectedComponentIn_eq hx₁_Ur
        change x₂ ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z
        rw [heq]
        exact himg_conn.subset_connectedComponentIn hx₁_in himg_sub hx₂_in
      exact hΩb_sub hx₂_Ωb (subset_closure hx₂_Ur)
    exact subset_antisymm hEr0_sub (hEr_conn.isPreconnected.subset_connectedComponentIn (Or.inl rfl) subset_rfl)
  -- Therefore `ψ_ext(w) := z + (g_ext w)⁻¹` is a bijection `𝔻 \ {0} → Ωstar = (closure (Ur r))ᶜ`!
  have hψ_ext_bij : BijOn (fun w => z + (g_ext w)⁻¹) (Metric.ball 0 1 \ {0}) (closure (Ur r))ᶜ := by
    have hg_bij_Er : BijOn g_ext (Metric.ball 0 1) Er := hΩstar_eq ▸ hg_bij
    refine ⟨?_, ?_, ?_⟩
    · rintro w ⟨hw1, hw0⟩
      have hgw_ne : g_ext w ≠ 0 := fun h0 => hw0 (hg_bij_Er.injOn hw1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
      rcases hg_bij_Er.mapsTo hw1 with h0 | ⟨y, hy, heq⟩
      · exact absurd h0 hgw_ne
      · have hy_eq : z + (g_ext w)⁻¹ = y := by rw [← heq]; simp
        dsimp only; rwa [hy_eq]
    · rintro w₁ ⟨h1, _⟩ w₂ ⟨h2, _⟩ heq
      have hinv_eq : (g_ext w₁)⁻¹ = (g_ext w₂)⁻¹ := by linear_combination heq
      exact hg_bij_Er.injOn h1 h2 (inv_injective hinv_eq)
    · intro y hy
      obtain ⟨w, hw1, hgw⟩ := hg_bij_Er.surjOn (Or.inr ⟨y, hy, rfl⟩)
      have hw0 : w ≠ 0 := fun h0 => by
        rw [h0, hg0] at hgw
        exact inv_ne_zero (sub_ne_zero.mpr (fun h => hy (subset_closure (by rw [h]; exact hz_Ur)))) hgw.symm
      exact ⟨w, ⟨hw1, hw0⟩, by dsimp only; rw [hgw]; simp⟩
  exact ⟨g_ext, hg_diff, hg_bij.injOn, hg0, hψ_ext_bij⟩

private lemma cor_2_2_wr_r_in_Ur
    {P : ℂ[X]} {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (hs_pos : 0 < s) {z : ℂ}
    {loc : ℂ → ℂ} {δ₀ δ₁ : ℝ}
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀))
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w)
    {r_z η r₀ r_reg r : ℝ}
    (hr_z_pos : 0 < r_z) (hr_z_gap : s * ‖v‖ - r_z < min δ₀ δ₁)
    (hz_in_Ur : ∀ r' : ℝ, r_z < r' → r' < s * ‖v‖ →
      z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'}
        (loc (((s * ‖v‖ - r' + (r' - r_z) / 2 : ℝ) / ‖v‖ : ℂ) * v)))
    (hη_pos : 0 < η) (hη_lt : η ≤ 1 / 4)
    (hr₀_pos : 0 < r₀) (hr_z_le_r₀ : r_z ≤ r₀)
    (hr_reg_ge : r₀ ≤ r_reg) (hr1 : r_reg < r) (hr2 : r < s * ‖v‖)
    (harg_small : ∀ (r' : ℝ) (u : ℂ), r₀ ≤ r' → r' ≤ s * ‖v‖ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r' : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u))) ∈ Metric.ball (0 : ℂ) (min δ₀ δ₁)) :
    ∀ u ∈ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 < u.re},
      loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u)))) ∈
        connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z := by
  set ρ : ℝ := ‖v‖
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
  have hM_norm_lt1 : ∀ u : ℂ, 0 < u.re → ‖M u‖ < 1 := by
    intro u hu; dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
    have hden_pos : 0 < ‖1 + u‖ := norm_pos_iff.mpr (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [div_lt_one hden_pos]
    have hsq : ‖1 - u‖ ^ 2 < ‖1 + u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]; nlinarith
    nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
  let wr : ℝ → ℂ → ℂ := fun r' u => loc ((s : ℂ) * v + (r' : ℂ) * M u)
  let Ur : ℝ → Set ℂ := fun r' => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'} z
  intro u hu
  have harg_b := Metric.ball_subset_ball (min_le_left _ _)
    (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) hu.1)
  -- Connect `wr r (η/2)` (which is `loc (t_mid * v)`) to `wr r u` inside `{‖P - s v‖ < r}`!
  have hbase_mem : wr r (η / 2 : ℂ) ∈ Ur r := by
    -- `wr r (η/2)` lies on the ray `τ ↦ loc (τ * v)` at `τ = (s ρ - r + r * (2*(η/2)/(1+η/2))) / ρ`,
    -- connected inside `{‖P - s v‖ < r}` to `loc (((s ρ - r + (r - r_z)/2)/ρ) * v)` which is in `Ur r` by `hz_in_Ur`!
    have harg_base : (s : ℂ) * v + (r : ℂ) * M (η / 2 : ℂ) =
        ((((s * ρ - r * ((1 - η / 2) / (1 + η / 2))) / ρ : ℝ) : ℂ) * v) := by
      dsimp [M]
      have h1 : (1 : ℂ) + (η / 2 : ℂ) ≠ 0 := by
        intro h0; have := congr_arg Complex.re h0; simp at this; linarith
      have h2 : (r : ℂ) * (ζ₀ * ((1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ)))) =
          -(((r * ((1 - η / 2) / (1 + η / 2)) / ρ : ℝ) : ℂ) * v) := by
        have hζ : ζ₀ = -v / (ρ : ℂ) := rfl
        rw [hζ]; push_cast; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv, h1]
      rw [h2]; push_cast; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv]; ring
    set τ₁ : ℝ := (s * ρ - r * ((1 - η / 2) / (1 + η / 2))) / ρ
    set τ₂ : ℝ := (s * ρ - r + (r - r_z) / 2) / ρ
    have hτ₁_pos : 0 < τ₁ := by
      dsimp [τ₁]; refine div_pos ?_ hv
      have hlt1 : (1 - η / 2) / (1 + η / 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith [hr1, hr2, hr_reg_ge, hr₀_pos]
    have hτ₂_pos : 0 < τ₂ := div_pos (by linarith [le_trans hr_z_le_r₀ hr_reg_ge]) hv
    have hseg_in : ∀ τ ∈ Set.uIcc τ₁ τ₂,
        loc ((τ : ℂ) * v) ∈ {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} := by
      intro τ hτ
      have hτ_pos : 0 < τ := lt_of_lt_of_le (lt_min hτ₁_pos hτ₂_pos) (Set.mem_uIcc.mp hτ |>.elim
        (fun h => le_trans (min_le_left _ _) h.1) (fun h => le_trans (min_le_right _ _) h.1))
      have hτ₁_ball : τ₁ * ρ < δ₀ := by
        have hnorm := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _)
          (harg_small r (η / 2 : ℂ) (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2)
            (by rw [Metric.mem_closedBall, dist_zero_right, show (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)))
        rw [dist_zero_right, harg_base, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ₁_pos)] at hnorm
        exact hnorm
      have hτ₂_ball : τ₂ * ρ < δ₀ := by
        dsimp [τ₂]
        have h1 : (s * ρ - r + (r - r_z) / 2) / ρ * ρ = s * ρ - r + (r - r_z) / 2 := by field_simp [ne_of_gt hv]
        rw [h1]
        linarith [hr_z_gap, min_le_left δ₀ δ₁, lt_of_le_of_lt hr_z_le_r₀ (lt_of_le_of_lt hr_reg_ge hr1)]
      have hτ_ball : (τ : ℂ) * v ∈ Metric.ball (0 : ℂ) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ_pos)]
        rcases Set.mem_uIcc.mp hτ with ⟨_, h2⟩ | ⟨_, h2⟩
        · linarith [mul_le_mul_of_nonneg_right h2 (le_of_lt hv)]
        · linarith [mul_le_mul_of_nonneg_right h2 (le_of_lt hv)]
      change ‖P.eval (loc ((τ : ℂ) * v)) - (s : ℂ) * v‖ < r
      rw [hloc_inv _ hτ_ball]
      have hfac : (τ : ℂ) * v - (s : ℂ) * v = ((τ - s : ℝ) : ℂ) * v := by push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hτ₁_lt : s * ρ - τ₁ * ρ < r := by
        dsimp [τ₁]; have : (s * ρ - r * ((1 - η / 2) / (1 + η / 2))) / ρ * ρ = s * ρ - r * ((1 - η / 2) / (1 + η / 2)) := by field_simp [ne_of_gt hv]
        rw [this]
        have hlt1 : (1 - η / 2) / (1 + η / 2) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        nlinarith [hr1, hr_reg_ge, hr₀_pos]
      have hτ₂_lt : s * ρ - τ₂ * ρ < r := by
        dsimp [τ₂]; have : (s * ρ - r + (r - r_z) / 2) / ρ * ρ = s * ρ - r + (r - r_z) / 2 := by field_simp [ne_of_gt hv]
        rw [this]; linarith [le_trans hr_z_le_r₀ hr_reg_ge]
      have hτ_lt_s : τ * ρ < s * ρ := by
        have h1 : τ₁ * ρ < s * ρ := by
          dsimp [τ₁]; have : (s * ρ - r * ((1 - η / 2) / (1 + η / 2))) / ρ * ρ = s * ρ - r * ((1 - η / 2) / (1 + η / 2)) := by field_simp [ne_of_gt hv]
          rw [this]; have hpos : 0 < (1 - η / 2) / (1 + η / 2) := div_pos (by linarith) (by linarith)
          nlinarith [hr1, hr_reg_ge, hr₀_pos]
        have h2 : τ₂ * ρ < s * ρ := by
          dsimp [τ₂]; have : (s * ρ - r + (r - r_z) / 2) / ρ * ρ = s * ρ - r + (r - r_z) / 2 := by field_simp [ne_of_gt hv]
          rw [this]; linarith [hr_z_pos, hr₀_pos, hr_reg_ge, hr1]
        rcases Set.mem_uIcc.mp hτ with ⟨_, hb⟩ | ⟨_, hb⟩
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (le_of_lt hv)) h2
        · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (le_of_lt hv)) h1
      have hτ_s : τ < s := lt_of_mul_lt_mul_right hτ_lt_s (le_of_lt hv)
      rw [abs_of_neg (by linarith)]
      rcases Set.mem_uIcc.mp hτ with ⟨ha, _⟩ | ⟨ha, _⟩
      · nlinarith [mul_le_mul_of_nonneg_right ha (le_of_lt hv)]
      · nlinarith [mul_le_mul_of_nonneg_right ha (le_of_lt hv)]
    have hseg_conn : IsPreconnected ((fun τ : ℝ => loc ((τ : ℂ) * v)) '' Set.uIcc τ₁ τ₂) := by
      refine isPreconnected_uIcc.image _ ?_
      refine hloc_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_
      intro τ hτ
      have h := hseg_in τ hτ
      -- Same ball membership
      have hτ_pos : 0 < τ := lt_of_lt_of_le (lt_min hτ₁_pos hτ₂_pos) (Set.mem_uIcc.mp hτ |>.elim
        (fun h => le_trans (min_le_left _ _) h.1) (fun h => le_trans (min_le_right _ _) h.1))
      have hτ₁_ball : τ₁ * ρ < δ₀ := by
        have hnorm := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_left _ _)
          (harg_small r (η / 2 : ℂ) (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2)
            (by rw [Metric.mem_closedBall, dist_zero_right, show (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith)))
        rw [dist_zero_right, harg_base, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ₁_pos)] at hnorm
        exact hnorm
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hτ_pos)]
      rcases Set.mem_uIcc.mp hτ with ⟨_, h2⟩ | ⟨_, h2⟩
      · have hτ₂_lt : τ₂ * ρ < δ₀ := by
          dsimp [τ₂]; have : (s * ρ - r + (r - r_z) / 2) / ρ * ρ = s * ρ - r + (r - r_z) / 2 := by field_simp [ne_of_gt hv]
          rw [this]; linarith [hr_z_gap, min_le_left δ₀ δ₁]
        linarith [mul_le_mul_of_nonneg_right h2 (le_of_lt hv)]
      · linarith [mul_le_mul_of_nonneg_right h2 (le_of_lt hv)]
    have hz_in' := hz_in_Ur r (lt_of_le_of_lt hr_z_le_r₀ (lt_of_le_of_lt hr_reg_ge hr1)) hr2
    have hτ₂_eq : loc (((s * ρ - r + (r - r_z) / 2 : ℝ) / ρ : ℂ) * v) = loc ((τ₂ : ℂ) * v) := by
      dsimp [τ₂]; push_cast; rfl
    rw [hτ₂_eq] at hz_in'
    have heq_comp : Ur r = connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} (loc ((τ₂ : ℂ) * v)) :=
      (connectedComponentIn_eq hz_in').symm
    rw [heq_comp]
    dsimp [wr]; rw [harg_base]
    exact hseg_conn.subset_connectedComponentIn ⟨τ₂, Set.right_mem_uIcc, rfl⟩
      (by rintro _ ⟨τ, hτ, rfl⟩; exact hseg_in τ hτ) ⟨τ₁, Set.left_mem_uIcc, rfl⟩
  -- Connect `wr r (η / 2)` to `wr r u` inside `{‖P - s v‖ < r}`!
  have hseg_u : IsPreconnected
      ((fun τ : ℝ => wr r (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) '' Set.Icc 0 1) := by
    refine isPreconnected_Icc.image _ ?_
    have hlin : Continuous (fun τ : ℝ => ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u) := by fun_prop
    have hM_c : ContinuousOn M (Metric.closedBall 0 η) := by
      dsimp [M]; refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.add continuousOn_id) (fun w hw h0 => by
          have h1 : w = -1 := eq_neg_of_add_eq_zero_right h0
          rw [Metric.mem_closedBall, dist_zero_right, h1, norm_neg, norm_one] at hw; linarith))
    refine hloc_diff.continuousOn.comp
      (continuousOn_const.add (continuousOn_const.mul (hM_c.comp hlin.continuousOn (fun τ hτ => by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
        calc
          ‖((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u‖ ≤ (1 - τ) * (η / 2) + τ * ‖u‖ := by
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
              show ‖(η / 2 : ℂ)‖ = η / 2 by
                have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
                rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
          _ ≤ η := by nlinarith [hτ.1, hτ.2, hη_pos]))))
      (fun τ hτ => Metric.ball_subset_ball (min_le_left _ _)
        (harg_small r _ (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) (by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
          calc
            ‖((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u‖ ≤ (1 - τ) * (η / 2) + τ * ‖u‖ := by
              refine le_trans (norm_add_le _ _) ?_
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
                show ‖(η / 2 : ℂ)‖ = η / 2 by
                  have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
                  rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
            _ ≤ η := by nlinarith [hτ.1, hτ.2, hη_pos])))
  have heq_c : Ur r = connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} (wr r (η / 2 : ℂ)) :=
    connectedComponentIn_eq hbase_mem
  change wr r u ∈ Ur r
  rw [heq_c]
  refine hseg_u.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ ?_ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  rintro _ ⟨τ, hτ, rfl⟩
  set uτ := ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u
  have huτ_cb : uτ ∈ Metric.closedBall (0 : ℂ) η := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu.1
    calc
      ‖uτ‖ ≤ (1 - τ) * (η / 2) + τ * ‖u‖ := by
        refine le_trans (norm_add_le _ _) ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
          show ‖(η / 2 : ℂ)‖ = η / 2 by
            have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
      _ ≤ η := by nlinarith [hτ.1, hτ.2, hη_pos]
  have huτ_re : 0 < uτ.re := by
    dsimp [uτ]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    have hη2 : ((η : ℂ) / 2).re = η / 2 := by simp
    have hu2 : 0 < u.re := hu.2
    rw [hη2]
    rcases eq_or_lt_of_le hτ.1 with rfl | hpos
    · simp; linarith
    · nlinarith [hτ.2, hη_pos, hu2]
  have harg_b' := Metric.ball_subset_ball (min_le_left _ _)
    (harg_small r uτ (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) huτ_cb)
  change ‖P.eval (wr r uτ) - (s : ℂ) * v‖ < r
  dsimp [wr]; rw [hloc_inv _ harg_b', add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)))]
  nlinarith [hM_norm_lt1 uτ huτ_re, lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)]

private lemma cor_2_2_gr_semicircle_limit
    {P : ℂ[X]} {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} {z : ℂ} (hz_ne0 : z ≠ 0)
    {loc : ℂ → ℂ} {δ₀ δ₁ : ℝ}
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀)) (hloc0 : loc 0 = 0)
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w)
    (hloc_away_z : ∀ ⦃x : ℂ⦄, dist x 0 < δ₁ → dist (loc x) (loc 0) < ‖z‖ / 2)
    {η r₀ r_reg r : ℝ} (hη_pos : 0 < η) (hr₀_pos : 0 < r₀)
    (hr_reg_ge : r₀ ≤ r_reg) (hr1 : r_reg < r) (hr2 : r < s * ‖v‖)
    (harg_small : ∀ (r' : ℝ) (u : ℂ), r₀ ≤ r' → r' ≤ s * ‖v‖ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r' : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u))) ∈ Metric.ball (0 : ℂ) (min δ₀ δ₁))
    (hUr_open : IsOpen (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hz_Ur : z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z)
    {φr ψr_in : ℂ → ℂ}
    (hφr_diff : DifferentiableOn ℂ φr (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hψr_diff : DifferentiableOn ℂ ψr_in (Metric.ball 0 1))
    (hφr_bij : BijOn φr (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) (Metric.ball 0 1))
    (hψr_bij : BijOn ψr_in (Metric.ball 0 1) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hleft_in : ∀ w ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z, ψr_in (φr w) = w)
    (hφrz : φr z = 0)
    (hwr_r_Ur : ∀ u ∈ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 < u.re},
      loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u)))) ∈
        connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) :
    Tendsto (fun t : ℝ => (if 0 < ((t : ℂ)).re then
      -Real.log ‖φr (loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - (t : ℂ)) / (1 + (t : ℂ))))))‖ else 0) / t)
      (𝓝[>] 0)
      (𝓝 ((2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * (if 0 < (((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re then
            -Real.log ‖φr (loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) *
              ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
                (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))))))‖ else 0))) := by
  set ρ : ℝ := ‖v‖
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
  let wr : ℝ → ℂ → ℂ := fun r' u => loc ((s : ℂ) * v + (r' : ℂ) * M u)
  let Ur : ℝ → Set ℂ := fun r' => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'} z
  -- Define `gr_fn u := if 0 < u.re then -Real.log ‖φr (wr r u)‖ else 0` and apply `odd_reflection_radial_deriv_eq_semicircle_integral`!
  let gr_fn : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖φr (wr r u)‖ else 0
  have hgr_harm : InnerProductSpace.HarmonicOnNhd gr_fn (Metric.ball 0 η ∩ {u : ℂ | 0 < u.re}) := by
    intro u hu
    have hopen_h : IsOpen (Metric.ball (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    have hwr_in : wr r u ∈ Ur r := hwr_r_Ur u ⟨Metric.ball_subset_closedBall hu.1, hu.2⟩
    have hM_an : AnalyticAt ℂ M u := by
      dsimp [M]; refine analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).div
        (analyticAt_const.add analyticAt_id) (by intro h0; have := congr_arg Complex.re h0; simp at this; linarith [show 0 < u.re from hu.2]))
    have harg_b := Metric.ball_subset_ball (min_le_left _ _)
      (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) (Metric.ball_subset_closedBall hu.1))
    have harg_an : AnalyticAt ℂ (fun w => (s : ℂ) * v + (r : ℂ) * M w) u :=
      analyticAt_const.add (analyticAt_const.mul hM_an)
    have hwr_an : AnalyticAt ℂ (wr r) u :=
      AnalyticAt.comp (g := loc) (f := fun w => (s : ℂ) * v + (r : ℂ) * M w)
        ((hloc_diff.analyticOnNhd Metric.isOpen_ball) _ harg_b) harg_an
    have hφr_wr_an : AnalyticAt ℂ (fun w => φr (wr r w)) u :=
      ((hφr_diff.analyticOnNhd hUr_open) _ hwr_in).comp hwr_an
    have hφr_ne0 : φr (wr r u) ≠ 0 := by
      intro h0
      have heq := hφr_bij.injOn hwr_in hz_Ur (h0.trans hφrz.symm)
      have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
        (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) (Metric.ball_subset_closedBall hu.1)))
      have hnear := hloc_away_z hmem
      rw [dist_eq_norm, hloc0, sub_zero] at hnear
      change ‖wr r u‖ < ‖z‖ / 2 at hnear; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
    have hev : gr_fn =ᶠ[𝓝 u] fun w => -Real.log ‖φr (wr r w)‖ :=
      Filter.eventually_of_mem (hopen_h.mem_nhds hu) (fun w hw => by dsimp [gr_fn]; rw [if_pos (show 0 < w.re from hw.2)])
    exact (InnerProductSpace.harmonicAt_congr_nhds hev).mpr (hφr_wr_an.harmonicAt_log_norm hφr_ne0).neg
  have hgr_cont : ContinuousOn gr_fn (Metric.closedBall 0 η ∩ {u : ℂ | 0 ≤ u.re}) := by
    intro u hu
    by_cases hre : 0 < u.re
    · have hwr_in : wr r u ∈ Ur r := hwr_r_Ur u ⟨hu.1, hre⟩
      have harg_b := Metric.ball_subset_ball (min_le_left _ _)
        (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) hu.1)
      have hM_c : ContinuousAt M u := by
        dsimp [M]; refine continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.add continuousAt_id) (by intro h0; have := congr_arg Complex.re h0; simp at this; linarith))
      have harg_c : ContinuousAt (fun w => (s : ℂ) * v + (r : ℂ) * M w) u :=
        continuousAt_const.add (continuousAt_const.mul hM_c)
      have hwr_c : ContinuousAt (wr r) u :=
        ContinuousAt.comp (g := loc) (f := fun w => (s : ℂ) * v + (r : ℂ) * M w)
          (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt harg_c
      have hφr_c : ContinuousAt (fun w => φr (wr r w)) u :=
        (hφr_diff.differentiableAt (hUr_open.mem_nhds hwr_in)).continuousAt.comp hwr_c
      have hφr_ne0 : φr (wr r u) ≠ 0 := by
        intro h0
        have heq := hφr_bij.injOn hwr_in hz_Ur (h0.trans hφrz.symm)
        have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
          (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) hu.1))
        have hnear := hloc_away_z hmem
        rw [dist_eq_norm, hloc0, sub_zero] at hnear
        change ‖wr r u‖ < ‖z‖ / 2 at hnear; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
      have hev : gr_fn =ᶠ[𝓝 u] fun w => -Real.log ‖φr (wr r w)‖ :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
          (fun w hw => by dsimp [gr_fn]; rw [if_pos (show 0 < w.re from hw)])
      exact ((hφr_c.norm.log (norm_ne_zero_iff.mpr hφr_ne0)).neg.congr hev.symm).continuousWithinAt
    · have hgu0 : gr_fn u = 0 := by dsimp [gr_fn]; rw [if_neg hre]
      rw [ContinuousWithinAt, hgu0, Metric.tendsto_nhds]
      intro ε hε
      set R₁ : ℝ := Real.exp (-ε / 2)
      have hR₁_lt1 : R₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hR₁_pos : 0 < R₁ := Real.exp_pos _
      have hK_comp : IsCompact (ψr_in '' Metric.closedBall 0 R₁) :=
        (isCompact_closedBall (0 : ℂ) R₁).image_of_continuousOn
          (hψr_diff.continuousOn.mono (Metric.closedBall_subset_ball hR₁_lt1))
      have hK_sub : ψr_in '' Metric.closedBall 0 R₁ ⊆ Ur r := by
        rintro _ ⟨w, hw, rfl⟩; exact hψr_bij.mapsTo (Metric.closedBall_subset_ball hR₁_lt1 hw)
      have harg_b := Metric.ball_subset_ball (min_le_left _ _)
        (harg_small r u (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) hu.1)
      have hwr_u_notin : wr r u ∉ Ur r := by
        intro hmem
        have hlt : ‖P.eval (wr r u) - (s : ℂ) * v‖ < r := connectedComponentIn_subset _ z hmem
        dsimp [wr] at hlt; rw [hloc_inv _ harg_b, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)))] at hlt
        have hu_re0 : u.re = 0 := le_antisymm (not_lt.mp hre) hu.2
        have hMu1 : ‖M u‖ = 1 := by
          dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
          have hsq : ‖1 - u‖ ^ 2 = ‖1 + u‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, hu_re0]
          have hne : ‖1 + u‖ ≠ 0 := norm_ne_zero_iff.mpr (by intro h0; have := congr_arg Complex.re h0; simp [hu_re0] at this)
          have heq : ‖1 - u‖ = ‖1 + u‖ := by nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
          rw [heq, div_self hne]
        rw [hMu1, mul_one] at hlt; exact lt_irrefl _ hlt
      have hM_c : ContinuousAt M u := by
        dsimp [M]; refine continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
          (continuousAt_const.add continuousAt_id) (by
            intro h0; have := congr_arg Complex.re h0; simp [le_antisymm (not_lt.mp hre) hu.2] at this))
      have harg_c : ContinuousAt (fun w => (s : ℂ) * v + (r : ℂ) * M w) u :=
        continuousAt_const.add (continuousAt_const.mul hM_c)
      have hwr_c : ContinuousAt (wr r) u :=
        ContinuousAt.comp (g := loc) (f := fun w => (s : ℂ) * v + (r : ℂ) * M w)
          (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt harg_c
      have hev_out : ∀ᶠ w in 𝓝 u, wr r w ∉ ψr_in '' Metric.closedBall 0 R₁ :=
        hwr_c.eventually (hK_comp.isClosed.isOpen_compl.mem_nhds (fun h => hwr_u_notin (hK_sub h)))
      filter_upwards [nhdsWithin_le_nhds hev_out, self_mem_nhdsWithin] with w hw_out hw_set
      rw [Real.dist_eq, sub_zero]
      by_cases hw_re : 0 < w.re
      · dsimp [gr_fn]; rw [if_pos hw_re]
        have hwr_in : wr r w ∈ Ur r := hwr_r_Ur w ⟨hw_set.1, hw_re⟩
        have hnorm_lt1 : ‖φr (wr r w)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hφr_bij.mapsTo hwr_in
        have hnorm_gt : R₁ < ‖φr (wr r w)‖ := by
          by_contra hle; push Not at hle
          exact hw_out ⟨φr (wr r w), by simpa [Metric.mem_closedBall, dist_zero_right] using hle, hleft_in _ hwr_in⟩
        have hlog_neg : Real.log ‖φr (wr r w)‖ < 0 := Real.log_neg (lt_trans hR₁_pos hnorm_gt) hnorm_lt1
        have hlog_gt : -ε / 2 < Real.log ‖φr (wr r w)‖ := by
          rw [← Real.log_exp (-ε / 2)]; exact Real.log_lt_log hR₁_pos hnorm_gt
        rw [abs_of_pos (by linarith)]; linarith
      · dsimp [gr_fn]; rw [if_neg hw_re, abs_zero]; exact hε
  have hgr_zero : ∀ y : ℝ, |y| ≤ η → gr_fn ((y : ℂ) * Complex.I) = 0 := fun y _ => by
    dsimp [gr_fn]; rw [if_neg (by simp)]
  have hgr_slope := odd_reflection_radial_deriv_eq_semicircle_integral hη_pos hgr_harm hgr_cont hgr_zero
  exact hgr_slope

private lemma cor_2_2_regular_level_bound
    {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (hs_pos : 0 < s)
    {Us : Set ℂ} {z : ℂ} (hz_ne0 : z ≠ 0)
    {loc : ℂ → ℂ} {δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀)
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀)) (hloc0 : loc 0 = 0)
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w)
    (hloc_away_z : ∀ ⦃x : ℂ⦄, dist x 0 < δ₁ → dist (loc x) (loc 0) < ‖z‖ / 2)
    {r_z η r₀ r_reg r : ℝ}
    (hr_z_pos : 0 < r_z)
    (hr_z_gap : s * ‖v‖ - r_z < min δ₀ δ₁)
    (hz_in_Ur : ∀ r' : ℝ, r_z < r' → r' < s * ‖v‖ →
      z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'}
        (loc (((s * ‖v‖ - r' + (r' - r_z) / 2 : ℝ) / ‖v‖ : ℂ) * v)))
    (hη_pos : 0 < η) (hη_lt : η ≤ 1 / 4)
    (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < s * ‖v‖)
    (harg_small : ∀ (r' : ℝ) (u : ℂ), r₀ ≤ r' → r' ≤ s * ‖v‖ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r' : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u))) ∈ Metric.ball (0 : ℂ) (min δ₀ δ₁))
    (hr_z_le_r₀ : r_z ≤ r₀)
    {φs : ℂ → ℂ} (hφs_norm_lt1 : ∀ w ∈ Us, ‖φs w‖ < 1)
    (hφs_diff : DifferentiableOn ℂ φs Us) (hφs_z : φs z = 0)
    (hr_reg_ge : r₀ ≤ r_reg) (hr1 : r_reg < r) (hr2 : r < s * ‖v‖)
    (hreg_all : ∀ r' : ℝ, r_reg < r' → r' < s * ‖v‖ → ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c - (s : ℂ) * v‖ ≠ r')
    (hUr_open : IsOpen (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hUr_conn : IsConnected (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    (hUr_sub_Us : connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z ⊆ Us)
    (hz_Ur : z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z)
    (hUr_front : ∀ b ∈ frontier (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z), ‖P.eval b - (s : ℂ) * v‖ = r)
    (hUr_nh : HasNoHoles (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z)) :
    ∃ (φr ψr_in : ℂ → ℂ),
      DifferentiableOn ℂ φr (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) ∧
      DifferentiableOn ℂ ψr_in (Metric.ball 0 1) ∧
      BijOn φr (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) (Metric.ball 0 1) ∧
      BijOn ψr_in (Metric.ball 0 1) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) ∧
      (∀ w ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z, ψr_in (φr w) = w) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) 1, φr (ψr_in w) = w) ∧
      φr z = 0 ∧ 0 < (deriv φr z).re ∧ (deriv φr z).im = 0 ∧
      (∀ w ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z, ‖φs w‖ ≤ ‖φr w‖) ∧
      (2 / (Real.pi * η) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * (-Real.log ‖φr (loc ((s : ℂ) * v + (r : ℂ) *
            ((-v / (‖v‖ : ℂ)) * ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
              (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))))))‖)) / (2 * (d : ℝ)) ≤
        (r / (‖P.derivative.eval (loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - 0) / (1 + 0)))))‖ *
          ‖loc ((s : ℂ) * v + (r : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - 0) / (1 + 0)))) - z‖)) ^ 2 := by
  set ρ : ℝ := ‖v‖
  have hsρ_pos : 0 < s * ρ := mul_pos hs_pos hv
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  have hζ₀_mul_ρ : (ρ : ℂ) * ζ₀ = -v := by
    dsimp [ζ₀]; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
  have hM_norm_lt1 : ∀ u : ℂ, 0 < u.re → ‖M u‖ < 1 := by
    intro u hu; dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
    have hden_pos : 0 < ‖1 + u‖ := norm_pos_iff.mpr (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [div_lt_one hden_pos]
    have hsq : ‖1 - u‖ ^ 2 < ‖1 + u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]; nlinarith
    nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
  have hM0 : M 0 = ζ₀ := by simp [M]
  have hsv_add : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * ζ₀ = 0 := by
    push_cast; rw [mul_assoc, hζ₀_mul_ρ]; ring
  let wr : ℝ → ℂ → ℂ := fun r' u => loc ((s : ℂ) * v + (r' : ℂ) * M u)
  let Ur : ℝ → Set ℂ := fun r' => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'} z
  have hUr_proper : Ur r ≠ Set.univ := by
    intro huniv
    have h0_mem : (0 : ℂ) ∈ Ur r := by rw [huniv]; trivial
    have h0_lt : ‖P.eval 0 - (s : ℂ) * v‖ < r := connectedComponentIn_subset _ z h0_mem
    rw [hP.2.1, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h0_lt
    linarith
  obtain ⟨φr, ψr_in, hφr_diff, hψr_diff, hφr_bij, hψr_bij, hleft_in, hright_in, hφrz, hφr're, hφr'im⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hUr_nh) hUr_proper hz_Ur
  -- Domain monotonicity `‖φs w‖ ≤ ‖φr w‖` on `Ur r` by Schwarz lemma on `φs ∘ ψr_in : 𝔻 → 𝔻`!
  have hdom_mono : ∀ w ∈ Ur r, ‖φs w‖ ≤ ‖φr w‖ := by
    intro w hw
    have hcomp_diff : DifferentiableOn ℂ (fun u => φs (ψr_in u)) (Metric.ball 0 1) :=
      hφs_diff.comp hψr_diff (fun u hu => hUr_sub_Us (hψr_bij.mapsTo hu))
    have hcomp_maps : MapsTo (fun u => φs (ψr_in u)) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
      fun u hu => Metric.ball_subset_closedBall (by
        rw [Metric.mem_ball, dist_zero_right]; exact hφs_norm_lt1 _ (hUr_sub_Us (hψr_bij.mapsTo hu)))
    have hcomp0 : φs (ψr_in 0) = 0 := by
      calc φs (ψr_in 0) = φs (ψr_in (φr z)) := by rw [hφrz]
        _ = φs z := by rw [hleft_in z hz_Ur]
        _ = 0 := hφs_z
    have hsch := Complex.norm_le_norm_of_mapsTo_ball hcomp_diff hcomp_maps hcomp0
      (by simpa [Metric.mem_ball, dist_zero_right] using hφr_bij.mapsTo hw)
    simpa [hleft_in w hw] using hsch
  set Ωstar : Set ℂ := (closure (Ur r))ᶜ
  obtain ⟨g_ext, hg_diff, hg_inj, hg0, hψ_ext_bij⟩ :=
    cor_2_2_exterior_riemann_map hd hP hv hs_pos hr1 hr2 hreg_all hUr_open hz_Ur hUr_front
      hψr_diff hφr_bij hψr_bij hleft_in hright_in hφrz
  -- Now apply `mixed_grunsky_inequality` to `φ = ψr_in : 𝔻 → Ur r` (`φ 0 = z`) and `g = g_ext : 𝔻 → Er`!
  -- Evaluate at `a_t = wr r t ∈ Ur r` and `a'_t = wr r (-t) ∈ Ωstar` as `t ↓ 0`!
  have hwr_r_Ur : ∀ u ∈ Metric.closedBall (0 : ℂ) η ∩ {u : ℂ | 0 < u.re}, wr r u ∈ Ur r :=
    cor_2_2_wr_r_in_Ur hv hs_pos hloc_diff hloc_inv hr_z_pos hr_z_gap hz_in_Ur hη_pos hη_lt hr₀_pos
      hr_z_le_r₀ hr_reg_ge hr1 hr2 harg_small
  let gr_fn : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖φr (wr r u)‖ else 0
  have hgr_slope : Tendsto (fun t : ℝ => gr_fn (t : ℂ) / t) (𝓝[>] 0)
      (𝓝 ((2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * gr_fn ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
    cor_2_2_gr_semicircle_limit hv hz_ne0 hloc_diff hloc0 hloc_inv hloc_away_z hη_pos hr₀_pos
      hr_reg_ge hr1 hr2 harg_small hUr_open hz_Ur hφr_diff hψr_diff hφr_bij hψr_bij hleft_in hφrz hwr_r_Ur
  -- Now plug `z_t = φr (wr r t)` and `v_t = ψ_ext⁻¹ (wr r (-t))` into `mixed_grunsky_inequality` and take `t ↓ 0`!
  have hmg := mixed_grunsky_inequality (Ω := Ur r) (Ωstar := Ωstar)
    (Set.disjoint_left.mpr (fun w hw1 hw2 => hw2 (subset_closure hw1)))
    hψr_diff hψr_bij.injOn hψr_bij.mapsTo (by calc ψr_in 0 = ψr_in (φr z) := by rw [hφrz]
                                                _ = z := hleft_in z hz_Ur)
    hg_diff hg_inj hg0
    (fun w hw hw0 => hψ_ext_bij.mapsTo ⟨hw, hw0⟩)
  have hpsi_ext_inv := differentiableOn_invFunOn_of_bijOn (Metric.isOpen_ball.sdiff isClosed_singleton)
    isClosed_closure.isOpen_compl (by
      intro w hw
      have hgw_ne : g_ext w ≠ 0 := fun h0 => hw.2 (hg_inj hw.1 (Metric.mem_ball_self zero_lt_one) (h0.trans hg0.symm))
      exact ((differentiableAt_const z).add ((hg_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw.1)).inv hgw_ne)).differentiableWithinAt)
    hψ_ext_bij
  set ψe_inv := Function.invFunOn (fun w => z + (g_ext w)⁻¹) (Metric.ball 0 1 \ {0})
  have h_ineq_t : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Real.sqrt (((1 - Real.exp (-2 * gr_fn (t : ℂ))) / (2 * t)) *
        ((1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) / (2 * t))) / 2 ≤
      (‖wr r (-(t : ℂ)) - wr r (t : ℂ)‖ / (4 * t)) / ‖wr r (-(t : ℂ)) - z‖ := by
    filter_upwards [Ioo_mem_nhdsGT hη_pos] with t ht
    have ht_in : wr r (t : ℂ) ∈ Ur r :=
      hwr_r_Ur (t : ℂ) ⟨by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2, by simpa using ht.1⟩
    have harg_neg := Metric.ball_subset_ball (min_le_left _ _)
      (harg_small r (-(t : ℂ)) (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2)
        (by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2))
    have hP_neg : ‖P.eval (wr r (-(t : ℂ))) - (s : ℂ) * v‖ = r * ((1 + t) / (1 - t)) := by
      dsimp [wr]; rw [hloc_inv _ harg_neg, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)))]
      congr 1
      rw [norm_mul, hζ₀_norm, one_mul, norm_div]
      have h1 : 1 - -(t : ℂ) = (((1 + t : ℝ)) : ℂ) := by push_cast; ring
      have h2 : 1 + -(t : ℂ) = (((1 - t : ℝ)) : ℂ) := by push_cast; ring
      rw [h1, h2, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [ht.1]), Real.norm_of_nonneg (by linarith [ht.2, hη_lt])]
    have ht_out : wr r (-(t : ℂ)) ∈ Ωstar := by
      intro hcl
      have hle : ‖P.eval (wr r (-(t : ℂ))) - (s : ℂ) * v‖ ≤ r :=
        closure_minimal (fun w hw => le_of_lt (show ‖P.eval w - (s : ℂ) * v‖ < r from connectedComponentIn_subset _ z hw))
          (isClosed_le (continuous_norm.comp (P.continuous.sub continuous_const)) continuous_const) hcl
      rw [hP_neg] at hle
      have hgt1 : 1 < (1 + t) / (1 - t) := (one_lt_div (by linarith [ht.2, hη_lt])).mpr (by linarith [ht.1])
      nlinarith [lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)]
    set zt := φr (wr r (t : ℂ))
    set vt := ψe_inv (wr r (-(t : ℂ)))
    have hzt_mem : zt ∈ Metric.ball (0 : ℂ) 1 := hφr_bij.mapsTo ht_in
    have hvt_mem : vt ∈ Metric.ball (0 : ℂ) 1 \ {0} := hpsi_ext_inv.2.2.2 _ ht_out
    have hmg_t := hmg zt hzt_mem vt hvt_mem.1 hvt_mem.2
    dsimp only [zt, vt] at hmg_t
    rw [hleft_in _ ht_in, hpsi_ext_inv.2.2.1 _ ht_out] at hmg_t
    have hzt_sq : 1 - ‖zt‖ ^ 2 = 1 - Real.exp (-2 * gr_fn (t : ℂ)) := by
      have hzt_ne : zt ≠ 0 := by
        intro h0
        have heq := hφr_bij.injOn ht_in hz_Ur (h0.trans hφrz.symm)
        have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
          (harg_small r (t : ℂ) (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2)
            (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
              Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2)))
        have hnear := hloc_away_z hmem
        rw [dist_eq_norm, hloc0, sub_zero] at hnear
        change ‖wr r (t : ℂ)‖ < ‖z‖ / 2 at hnear; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
      dsimp [gr_fn]; rw [if_pos (by simpa using ht.1)]
      have h1 : -2 * -Real.log ‖zt‖ = Real.log (‖zt‖ ^ 2) := by rw [Real.log_pow]; push_cast; ring
      rw [h1, Real.exp_log (sq_pos_of_pos (norm_pos_iff.mpr hzt_ne))]
    have hvt_bound : 1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))) ≤ 1 - ‖vt‖ ^ 2 := by
      have hext := exterior_green_radial_lower hd hP.1 (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1))
        (connectedComponentIn_subset _ z) hUr_front hg_diff hg_inj hg0 hψ_ext_bij
        vt hvt_mem.1 hvt_mem.2
      rw [hpsi_ext_inv.2.2.1 _ ht_out, hP_neg,
        mul_div_cancel_left₀ _ (ne_of_gt (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1)))] at hext
      have hpos_q : 0 < (1 + t) / (1 - t) := div_pos (by linarith [ht.1]) (by linarith [ht.2, hη_lt])
      have hvt_le : ‖vt‖ ^ 2 ≤ ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hpow : ‖vt‖ ^ d ≤ ((1 + t) / (1 - t))⁻¹ := by
          rw [inv_eq_one_div]; exact (le_div_iff₀ hpos_q).mpr hext
        have h1 := Real.rpow_le_rpow (pow_nonneg (norm_nonneg vt) d) hpow (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hd_pos))
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg vt),
          show ((d : ℝ) * (2 / (d : ℝ))) = 2 by field_simp [ne_of_gt hd_pos], Real.rpow_two,
          Real.inv_rpow (le_of_lt hpos_q), ← Real.rpow_neg (le_of_lt hpos_q)] at h1
        exact h1
      linarith
    have hprod_lb : Real.sqrt ((1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))))) ≤
        Real.sqrt ((1 - ‖zt‖ ^ 2) * (1 - ‖vt‖ ^ 2)) := by
      rw [hzt_sq]
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvt_bound ?_)
      have h1 : ‖zt‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hzt_mem
      rw [← hzt_sq]; nlinarith [norm_nonneg zt]
    have hle := le_trans hprod_lb hmg_t
    have ht1 : 0 < t := ht.1
    have hdiv := div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ 4 * t)
    have hlhs_eq :
        Real.sqrt ((1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))))) / (4 * t) =
        Real.sqrt (((1 - Real.exp (-2 * gr_fn (t : ℂ))) / (2 * t)) *
          ((1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) / (2 * t))) / 2 := by
      have hpos_2t : 0 < 2 * t := by positivity
      have hprod_nn : 0 ≤ (1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) := by
        have h1 : ‖zt‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hzt_mem
        have ha : 0 ≤ 1 - Real.exp (-2 * gr_fn (t : ℂ)) := by rw [← hzt_sq]; nlinarith [norm_nonneg zt]
        have hb : 0 ≤ 1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))) := by
          have hq : 1 ≤ (1 + t) / (1 - t) := (one_le_div (by linarith [ht.2, hη_lt])).mpr (by linarith [ht.1])
          have := Real.rpow_le_one_of_one_le_of_nonpos hq (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ)))
          linarith
        exact mul_nonneg ha hb
      rw [show 4 * t = (2 * t) * 2 by ring, ← div_div]
      congr 1
      calc
        Real.sqrt ((1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))))) / (2 * t)
            = Real.sqrt ((1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))))) / Real.sqrt ((2 * t) ^ 2) := by
              rw [Real.sqrt_sq (le_of_lt hpos_2t)]
        _ = Real.sqrt (((1 - Real.exp (-2 * gr_fn (t : ℂ))) * (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ))))) / (2 * t) ^ 2) :=
              (Real.sqrt_div hprod_nn ((2 * t) ^ 2)).symm
        _ = Real.sqrt (((1 - Real.exp (-2 * gr_fn (t : ℂ))) / (2 * t)) *
              ((1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) / (2 * t))) := by congr 1; ring
    rw [hlhs_eq] at hdiv
    refine le_trans hdiv (le_of_eq ?_); ring
  -- Evaluate both sides of `h_ineq_t` as `t ↓ 0`!
  set L_semi : ℝ := (2 / (Real.pi * η)) *
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      Real.cos θ * gr_fn ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hlim_int_fac : Tendsto (fun t : ℝ => (1 - Real.exp (-2 * gr_fn (t : ℂ))) / (2 * t)) (𝓝[>] 0) (𝓝 L_semi) := by
    have hgr0_lim : Tendsto (fun t : ℝ => gr_fn (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := hgr_slope.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa using h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin (fun t ht => by
        dsimp only [id]; rw [div_mul_cancel₀ _ (ne_of_gt ht)]))
    have hexp_slope : Tendsto (fun y : ℝ => if y = 0 then 1 else (1 - Real.exp (-2 * y)) / (2 * y)) (𝓝 0) (𝓝 1) := by
      have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (-2 * y)) 2 0 := by
        have h1 : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y) (-2) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
        have h2 := h1.exp.const_sub 1
        simpa using h2
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd |>.div_const 2
      rw [Metric.tendsto_nhds] at h1 ⊢
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_nhdsWithin_iff.mp (h1 ε hε))
      refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) (fun y hy => ?_)
      split_ifs with hy0
      · simpa using hε
      · have := hball y hy hy0
        simp only [slope_def_field, smul_eq_mul, zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero] at this
        have h22 : (2 : ℝ) / 2 = 1 := by norm_num
        rw [h22] at this
        convert this using 2; field_simp [hy0]
    have hcomb := (hexp_slope.comp hgr0_lim).mul hgr_slope
    simpa [one_mul] using hcomb.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp_apply]
      split_ifs with h0
      · rw [h0]; simp
      · field_simp [ne_of_gt ht, h0])
  have hlim_ext_fac : Tendsto (fun t : ℝ => (1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) / (2 * t))
      (𝓝[>] 0) (𝓝 (2 / (d : ℝ))) := by
    have hd : HasDerivAt (fun t : ℝ => 1 - ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) (4 / (d : ℝ)) 0 := by
      have hq : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t)) 2 0 := by
        have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
        have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
        have h3 := h1.div h2 (by norm_num)
        convert h3 using 1; norm_num
      have hev_rp : (fun t : ℝ => ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) =ᶠ[𝓝 (0 : ℝ)]
          fun t => Real.exp (Real.log ((1 + t) / (1 - t)) * (-(2 / (d : ℝ)))) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
        exact Real.rpow_def_of_pos (div_pos (by linarith [ht.1]) (by linarith [ht.2])) _
      have hlog_d : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)) * (-(2 / (d : ℝ)))) (2 * (-(2 / (d : ℝ)))) 0 := by
        have hlog1 : HasDerivAt Real.log (1 : ℝ)⁻¹ ((1 + (0 : ℝ)) / (1 - 0)) := by
          simpa using Real.hasDerivAt_log (by norm_num : (1 : ℝ) ≠ 0)
        have h1 := (hlog1.comp (0 : ℝ) hq).mul_const (-(2 / (d : ℝ)))
        simpa using h1
      have hrp : HasDerivAt (fun t : ℝ => ((1 + t) / (1 - t)) ^ (-(2 / (d : ℝ)))) (-(4 / (d : ℝ))) 0 := by
        have h2 := hlog_d.exp.congr_of_eventuallyEq hev_rp
        convert h2 using 1; simp; ring
      have hsub := hrp.const_sub 1
      convert hsub using 1; ring
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hd |>.div_const 2
    have hval : 4 / (d : ℝ) / 2 = 2 / (d : ℝ) := by ring
    rw [hval] at h1
    refine (h1.mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [smul_eq_mul, add_zero, zero_add, sub_zero, div_one, Real.one_rpow, sub_self]
    field_simp [ne_of_gt ht]
  have hlhs_lim := (((Real.continuous_sqrt.tendsto _).comp (hlim_int_fac.mul hlim_ext_fac)).div_const 2)
  have harg0_ball : (s : ℂ) * v + (r : ℂ) * M 0 ∈ Metric.ball (0 : ℂ) δ₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
      (harg_small r 0 (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) (Metric.mem_closedBall_self (le_of_lt hη_pos)))
  have hwr_deriv0 : HasDerivAt (fun t : ℝ => wr r (t : ℂ)) (deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀)) 0 := by
    have hM_d : HasDerivAt (fun t : ℝ => M (t : ℂ)) (-2 * ζ₀) 0 := by
      dsimp [M]
      have h1 : HasDerivAt (fun t : ℝ => (1 : ℂ) - (t : ℂ)) (-1) 0 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_sub 1
      have h2 : HasDerivAt (fun t : ℝ => (1 : ℂ) + (t : ℂ)) 1 0 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_add 1
      have hq := (h1.div h2 (by simp)).const_mul ζ₀
      convert hq using 1; simp; ring
    have harg_d : HasDerivAt (fun t : ℝ => (s : ℂ) * v + (r : ℂ) * M (t : ℂ)) (-(2 * (r : ℂ)) * ζ₀) (0 : ℝ) := by
      have h1 := (hM_d.const_mul (r : ℂ)).const_add ((s : ℂ) * v)
      convert h1 using 1; ring
    have hloc_fd : HasFDerivAt loc (deriv loc ((s : ℂ) * v + (r : ℂ) * M 0) • (1 : ℂ →L[ℝ] ℂ))
        ((s : ℂ) * v + (r : ℂ) * M ((0 : ℝ) : ℂ)) := by
      simpa using (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg0_ball)).hasDerivAt.complexToReal_fderiv
    have hc := hloc_fd.comp_hasDerivAt (0 : ℝ) harg_d
    simpa [Function.comp_def, wr, hM0, smul_apply, one_apply_eq_self, smul_eq_mul] using hc
  have harg0_ball' : (s : ℂ) * v + (r : ℂ) * ζ₀ ∈ Metric.ball (0 : ℂ) δ₀ := by rwa [hM0] at harg0_ball
  have hwr0_eq : wr r 0 = loc ((s : ℂ) * v + (r : ℂ) * ζ₀) := by dsimp [wr]; rw [hM0]
  have hP'_wr0_mul : P.derivative.eval (wr r 0) * deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) = 1 := by
    have h1 : HasDerivAt (fun w => P.eval (loc w))
        (P.derivative.eval (wr r 0) * deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀)) ((s : ℂ) * v + (r : ℂ) * ζ₀) := by
      have hP_at : HasDerivAt (fun y => P.eval y) (P.derivative.eval (wr r 0)) (loc ((s : ℂ) * v + (r : ℂ) * ζ₀)) := by
        rw [← hwr0_eq]; exact P.hasDerivAt (wr r 0)
      exact hP_at.comp ((s : ℂ) * v + (r : ℂ) * ζ₀)
        (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg0_ball')).hasDerivAt
    have h2 : HasDerivAt (fun w => P.eval (loc w)) 1 ((s : ℂ) * v + (r : ℂ) * ζ₀) :=
      (hasDerivAt_id _).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds harg0_ball') hloc_inv)
    exact h1.unique h2
  have hP'_wr0_ne : P.derivative.eval (wr r 0) ≠ 0 := left_ne_zero_of_mul_eq_one hP'_wr0_mul
  have hderiv_loc_norm : ‖deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀)‖ = ‖P.derivative.eval (wr r 0)‖⁻¹ := by
    have h := congr_arg norm hP'_wr0_mul
    rw [norm_mul, norm_one] at h
    exact eq_inv_of_mul_eq_one_right h
  have hneg_d : HasDerivAt (fun t : ℝ => wr r (-(t : ℂ)))
      (-(deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀))) (0 : ℝ) := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).neg
    have hwr0' : HasDerivAt (fun t : ℝ => wr r (t : ℂ))
        (deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀)) (-(0 : ℝ)) := by
      simpa using hwr_deriv0
    have h2 := HasDerivAt.scomp (0 : ℝ) hwr0' h1
    simp only [Function.comp_def, Complex.ofReal_neg] at h2
    convert h2 using 1; simp
  have hwr_diff_slope : Tendsto (fun t : ℝ => ‖wr r (-(t : ℂ)) - wr r (t : ℂ)‖ / (4 * t))
      (𝓝[>] 0) (𝓝 (r / ‖P.derivative.eval (wr r 0)‖)) := by
    have hsub_d := hneg_d.sub hwr_deriv0
    have hsl := (hasDerivAt_iff_tendsto_slope_zero.mp hsub_d).mono_left (nhdsWithin_mono 0 (fun t ht => ne_of_gt ht))
    have hnorm := ((continuous_norm.tendsto _).comp hsl).div_const 4
    have hval : ‖-(deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀)) -
        deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀)‖ / 4 =
        r / ‖P.derivative.eval (wr r 0)‖ := by
      have h1 : -(deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀)) -
          deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) * (-(2 * (r : ℂ)) * ζ₀) =
          4 * (r : ℂ) * ζ₀ * deriv loc ((s : ℂ) * v + (r : ℂ) * ζ₀) := by ring
      rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (lt_trans hr₀_pos (lt_of_le_of_lt hr_reg_ge hr1))),
        hζ₀_norm, mul_one, hderiv_loc_norm]
      ring
    rw [hval] at hnorm
    refine hnorm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, slope_def_module, Pi.sub_apply, sub_zero, zero_add, Complex.ofReal_zero, neg_zero,
      sub_self, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, inv_mul_eq_div, div_div, mul_comm t 4]
  have hwr0_ne_z : wr r 0 ≠ z := by
    have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
      (harg_small r 0 (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2) (Metric.mem_closedBall_self (le_of_lt hη_pos))))
    have hnear := hloc_away_z hmem
    rw [dist_eq_norm, hloc0, sub_zero] at hnear
    change ‖wr r 0‖ < ‖z‖ / 2 at hnear
    intro heq; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
  have hden_lim : Tendsto (fun t : ℝ => ‖wr r (-(t : ℂ)) - z‖) (𝓝[>] 0) (𝓝 ‖wr r 0 - z‖) := by
    have hc : ContinuousAt (fun t : ℝ => wr r (-(t : ℂ))) 0 := hneg_d.continuousAt
    simpa using ((hc.sub continuousAt_const).norm.tendsto).mono_left nhdsWithin_le_nhds
  have hrhs_lim := hwr_diff_slope.div hden_lim (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwr0_ne_z))
  have hle_sqrt := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim h_ineq_t
  have hL_nn : 0 ≤ L_semi := by
    refine ge_of_tendsto hgr_slope (Filter.eventually_of_mem (Ioo_mem_nhdsGT hη_pos) (fun t ht => ?_))
    dsimp [gr_fn]; rw [if_pos (by simpa using ht.1)]
    have ht_in : wr r (t : ℂ) ∈ Ur r := hwr_r_Ur (t : ℂ)
      ⟨by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2, by simpa using ht.1⟩
    have hlt1 : ‖φr (wr r (t : ℂ))‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hφr_bij.mapsTo ht_in
    have hpos : 0 < ‖φr (wr r (t : ℂ))‖ := norm_pos_iff.mpr (by
      intro h0
      have heq := hφr_bij.injOn ht_in hz_Ur (h0.trans hφrz.symm)
      have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
        (harg_small r (t : ℂ) (le_trans hr_reg_ge (le_of_lt hr1)) (le_of_lt hr2)
          (by rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt ht.1)]; exact le_of_lt ht.2)))
      have hnear := hloc_away_z hmem
      rw [dist_eq_norm, hloc0, sub_zero] at hnear
      change ‖wr r (t : ℂ)‖ < ‖z‖ / 2 at hnear; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0])
    exact div_nonneg (by linarith [Real.log_neg hpos hlt1]) (le_of_lt ht.1)
  have hsq := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) zero_le_two) hle_sqrt 2
  rw [div_pow, Real.sq_sqrt (mul_nonneg hL_nn (by positivity))] at hsq
  have hsimp_lhs : L_semi * (2 / (d : ℝ)) / 2 ^ 2 = L_semi / (2 * (d : ℝ)) := by ring
  have hsimp_rhs : (r / ‖P.derivative.eval (wr r 0)‖ / ‖wr r 0 - z‖) ^ 2 =
      (r / (‖P.derivative.eval (wr r 0)‖ * ‖wr r 0 - z‖)) ^ 2 := by rw [div_div]
  rw [hsimp_lhs, hsimp_rhs] at hsq
  -- Rewrite `gr_fn` inside `L_semi` on `(-π/2, π/2)` (agrees a.e. with `-log ‖φr (wr r (η e^{iθ}))‖`)!
  have hL_congr : L_semi = (2 / (Real.pi * η)) *
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        Real.cos θ * (-Real.log ‖φr (wr r ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖) := by
    dsimp [L_semi]; congr 1
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun θ hθ => ?_))
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    by_cases hθ_end : θ = Real.pi / 2
    · subst hθ_end; simp [Real.cos_pi_div_two]
    · have hθ_Ioo : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hθ_end⟩
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_Ioo
      have hre_pos : 0 < ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          zero_mul, sub_zero]
        exact mul_pos hη_pos hcos_pos
      dsimp [gr_fn]; rw [if_pos hre_pos]
  rw [hL_congr] at hsq
  exact ⟨φr, ψr_in, hφr_diff, hψr_diff, hφr_bij, hψr_bij, hleft_in, hright_in, hφrz, hφr're, hφr'im, hdom_mono, hsq⟩

private lemma cor_2_2_harnack_schwarz_quant
    {f : ℂ → ℂ} (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf_maps : MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1)) (hf0 : f 0 = 0)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖f w - w‖ ^ 2 ≤ 2 * ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv f 0).re) := by
  have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  set q : ℂ → ℂ := dslope (f) 0
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).mpr (hf_diff)
  have hq_le1 : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖q u‖ ≤ 1 := fun u hu => by
    simpa [q] using Complex.norm_dslope_le_div_of_mapsTo_ball (hf_diff) (by simpa [hf0] using hf_maps) hu
  have hq0 : q 0 = deriv (f) 0 := dslope_same (f) 0
  -- Apply Poisson formula on `ball 0 R` (`‖w‖ < R < 1`) to nonnegative harmonic function `u ↦ 1 - (q u).re`!
  have hre_bound : ∀ R : ℝ, ‖w‖ < R → R < 1 →
      1 - (q w).re ≤ ((R + ‖w‖) / (R - ‖w‖)) * (1 - (deriv (f) 0).re) := by
    intro R hwR hR1
    have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg w) hwR
    set hharm : ℂ → ℝ := fun u => 1 - (q u).re
    have hh_harm : InnerProductSpace.HarmonicOnNhd hharm (Metric.closedBall 0 R) := by
      intro u hu
      have hu1 : u ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hR1 hu
      exact (InnerProductSpace.harmonicAt_const (1 : ℝ)).sub ((hq_diff.analyticOnNhd Metric.isOpen_ball) u hu1).harmonicAt_re
    have hpois := hh_harm.circleAverage_re_herglotzRieszKernel_smul (by simpa [Metric.mem_ball, dist_zero_right] using hwR)
    have hmean : Real.circleAverage hharm 0 R = 1 - (deriv (f) 0).re := by
      have h0 := hh_harm.circleAverage_re_herglotzRieszKernel_smul (Metric.mem_ball_self hR0)
      have hker0 : ∀ z ∈ Metric.sphere (0 : ℂ) R, (Complex.re ∘ herglotzRieszKernel 0 0) z = 1 := fun z hz => by
        have hz_ne : z ≠ 0 := norm_pos_iff.mp (by rw [show ‖z‖ = R by simpa [Metric.mem_sphere, dist_zero_right] using hz]; exact hR0)
        simp [herglotzRieszKernel_def, div_self hz_ne]
      rw [Real.circleAverage_congr_sphere (f₂ := hharm) (fun z hz => by
        rw [abs_of_pos hR0] at hz
        have hk := hker0 z hz
        change (Complex.re ∘ herglotzRieszKernel 0 0) z * hharm z = hharm z
        rw [hk, one_mul])] at h0
      simpa [hharm, hq0] using h0
    change hharm w ≤ ((R + ‖w‖) / (R - ‖w‖)) * (1 - (deriv f 0).re)
    rw [← hpois, ← hmean]
    have hptwise : ∀ z ∈ Metric.sphere (0 : ℂ) R,
        ((Complex.re ∘ herglotzRieszKernel 0 w) • hharm) z ≤ ((R + ‖w‖) / (R - ‖w‖)) * hharm z := by
      intro z hz
      have hhh_nn : 0 ≤ hharm z := by
        dsimp [hharm]
        have h1 := le_trans (Complex.re_le_norm (q z)) (hq_le1 z (Metric.closedBall_subset_ball hR1 (Metric.sphere_subset_closedBall hz)))
        linarith
      have hker_le := re_herglotzRieszKernel_le hz (by simpa [Metric.mem_ball, dist_zero_right] using hwR)
      simp only [sub_zero] at hker_le
      change (herglotzRieszKernel 0 w z).re * hharm z ≤ ((R + ‖w‖) / (R - ‖w‖)) * hharm z
      rw [herglotzRieszKernel_def, sub_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right hker_le hhh_nn
    simp only [Real.circleAverage, smul_eq_mul]
    have h2pi_nn : 0 ≤ (2 * Real.pi)⁻¹ := inv_nonneg.mpr (by positivity)
    conv_rhs => rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ h2pi_nn
    refine intervalIntegral.integral_mono_on (by positivity) ?_ ?_ (fun θ _ => hptwise _ (by simp [abs_of_pos hR0]))
    · refine Continuous.intervalIntegrable ?_ _ _
      have hc : Continuous (fun θ : ℝ => circleMap 0 R θ) := by fun_prop
      have hcm_sph : ∀ θ : ℝ, circleMap 0 R θ ∈ Metric.sphere (0 : ℂ) R := fun θ => by simp [abs_of_pos hR0]
      have hker_c : Continuous (fun θ : ℝ => (herglotzRieszKernel 0 w (circleMap 0 R θ)).re) := by
        simp only [herglotzRieszKernel_def, sub_zero]
        refine Complex.continuous_re.comp ((hc.add continuous_const).div (hc.sub continuous_const) (fun θ h0 => ?_))
        have h1 : circleMap 0 R θ = w := sub_eq_zero.mp h0
        have h2 := hcm_sph θ; rw [Metric.mem_sphere, dist_zero_right, h1] at h2; linarith
      have hh_c : Continuous (fun θ : ℝ => hharm (circleMap 0 R θ)) :=
        (hh_harm.continuousOn.mono Metric.sphere_subset_closedBall).comp_continuous hc hcm_sph
      exact hker_c.mul hh_c
    · refine Continuous.intervalIntegrable ?_ _ _
      have hc : Continuous (fun θ : ℝ => circleMap 0 R θ) := by fun_prop
      exact continuous_const.mul ((hh_harm.continuousOn.mono Metric.sphere_subset_closedBall).comp_continuous hc
        (fun θ => by simp [abs_of_pos hR0]))
  have hre_1 : 1 - (q w).re ≤ ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (f) 0).re) := by
    have htend : Tendsto (fun R : ℝ => ((R + ‖w‖) / (R - ‖w‖)) * (1 - (deriv (f) 0).re))
        (𝓝[<] 1) (𝓝 (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (f) 0).re))) := by
      have hc : ContinuousAt (fun R : ℝ => ((R + ‖w‖) / (R - ‖w‖)) * (1 - (deriv (f) 0).re)) 1 :=
        ((continuousAt_id.add continuousAt_const).div (continuousAt_id.sub continuousAt_const) (by dsimp; linarith)).mul continuousAt_const
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT hw1) (fun R hR => hre_bound R hR.1 hR.2))
  have hfn_sub : f w - w = w * (q w - 1) := by
    by_cases hw0 : w = 0
    · simp [hw0, hf0]
    · simp [q, dslope_of_ne _ hw0, slope_def_field, hf0, mul_sub, mul_div_cancel₀ _ hw0]
  have hq_sq : ‖q w - 1‖ ^ 2 ≤ 2 * (1 - (q w).re) := by
    have h1 : ‖q w - 1‖ ^ 2 = ‖q w‖ ^ 2 - 2 * (q w).re + 1 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]; ring
    have h2 := hq_le1 w hw
    nlinarith [norm_nonneg (q w)]
  rw [hfn_sub, norm_mul, mul_pow]
  have hw_sq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  calc
    ‖w‖ ^ 2 * ‖q w - 1‖ ^ 2 ≤ 1 * (2 * (1 - (q w).re)) :=
      mul_le_mul hw_sq hq_sq (sq_nonneg _) zero_le_one
    _ = 2 * (1 - (q w).re) := one_mul _
    _ ≤ 2 * (((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (f) 0).re)) := by linarith
    _ = 2 * ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (f) 0).re) := by ring

private lemma cor_2_2_fn_deriv_tendsto_one
    {Us : Set ℂ} {z : ℂ} (hz : z ∈ Us) (hUs_open : IsOpen Us)
    {φs : ℂ → ℂ} (hφs_diff : DifferentiableOn ℂ φs Us)
    (hφs_bij : BijOn φs Us (Metric.ball 0 1)) (hφs_z : φs z = 0)
    {Ur : ℝ → Set ℂ} {rn : ℕ → ℝ} {φn ψn : ℕ → ℂ → ℂ}
    (hφn_diff : ∀ n, DifferentiableOn ℂ (φn n) (Ur (rn n)))
    (hφn_bij : ∀ n, BijOn (φn n) (Ur (rn n)) (Metric.ball 0 1))
    (hleft_n : ∀ n, ∀ w ∈ Ur (rn n), ψn n (φn n w) = w)
    (hφn_z : ∀ n, φn n z = 0)
    (hexhaust : ∀ K : Set ℂ, IsCompact K → K ⊆ Us → ∃ N : ℕ, ∀ n ≥ N, K ⊆ Ur (rn n))
    (hfn_diff : ∀ n, DifferentiableOn ℂ (fun w => φs (ψn n w)) (Metric.ball 0 1))
    (hfn'_real : ∀ n, (deriv (fun w => φs (ψn n w)) 0).im = 0 ∧
      0 < (deriv (fun w => φs (ψn n w)) 0).re ∧ (deriv (fun w => φs (ψn n w)) 0).re ≤ 1) :
    Tendsto (fun n => (deriv (fun w => φs (ψn n w)) 0).re) atTop (𝓝 1) := by
  let fn : ℕ → ℂ → ℂ := fun n w => φs (ψn n w)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := max (1 / 2) (1 - ε / 2)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1 : R < 1 := max_lt (by norm_num) (by linarith)
  have hinv_s := differentiableOn_invFunOn_of_bijOn hUs_open Metric.isOpen_ball hφs_diff hφs_bij
  set φsinv := Function.invFunOn φs Us
  have hK_comp : IsCompact (φsinv '' Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : ℂ) R).image_of_continuousOn
      (hinv_s.1.continuousOn.mono (Metric.closedBall_subset_ball hR1))
  have hK_sub : φsinv '' Metric.closedBall 0 R ⊆ Us := by
    rintro _ ⟨w, hw, rfl⟩; exact hinv_s.2.2.2 w (Metric.closedBall_subset_ball hR1 hw)
  obtain ⟨N, hN⟩ := hexhaust _ hK_comp hK_sub
  refine ⟨N, fun n hn => ?_⟩
  -- On `ball 0 1`, `u ↦ φn n (φsinv (R * u))` maps `𝔻 → 𝔻` fixing `0` with derivative `R / (deriv (fn n) 0)`!
  let gn : ℂ → ℂ := fun u => φn n (φsinv ((R : ℂ) * u))
  have hgn_diff : DifferentiableOn ℂ gn (Metric.ball 0 1) := by
    have hmaps1 : MapsTo (fun u : ℂ => (R : ℂ) * u) (Metric.ball 0 1) (Metric.ball 0 R) := fun u hu => by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0)]
      rw [Metric.mem_ball, dist_zero_right] at hu; nlinarith
    have hmaps2 : MapsTo (fun u : ℂ => φsinv ((R : ℂ) * u)) (Metric.ball 0 1) (Ur (rn n)) := fun u hu =>
      hN n hn ⟨(R : ℂ) * u, Metric.ball_subset_closedBall (hmaps1 hu), rfl⟩
    exact (hφn_diff n).comp ((hinv_s.1.mono (Metric.ball_subset_ball (le_of_lt hR1))).comp
      ((differentiableOn_const (R : ℂ)).mul differentiableOn_id) hmaps1) hmaps2
  have hgn_maps : MapsTo gn (Metric.ball 0 1) (Metric.closedBall 0 1) := fun u hu => by
    have hmem : φsinv ((R : ℂ) * u) ∈ Ur (rn n) :=
      hN n hn ⟨(R : ℂ) * u, Metric.ball_subset_closedBall (by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0)]
        rw [Metric.mem_ball, dist_zero_right] at hu; nlinarith), rfl⟩
    exact Metric.ball_subset_closedBall ((hφn_bij n).mapsTo hmem)
  have hgn0 : gn 0 = 0 := by
    calc gn 0 = φn n (φsinv (φs z)) := by dsimp [gn]; rw [mul_zero, hφs_z]
      _ = φn n z := by rw [hinv_s.2.1 z hz]
      _ = 0 := hφn_z n
  have hgn'_le1 : ‖deriv gn 0‖ ≤ 1 :=
    Complex.norm_deriv_le_one_of_mapsTo_ball hgn_diff (by simpa [hgn0] using hgn_maps) zero_lt_one
  -- Show `deriv gn 0 * deriv (fn n) 0 = R` by differentiating `fn n (gn u) = R * u` at `0`!
  have hfn_gn : ∀ u ∈ Metric.ball (0 : ℂ) 1, fn n (gn u) = (R : ℂ) * u := by
    intro u hu
    have hmem : φsinv ((R : ℂ) * u) ∈ Ur (rn n) :=
      hN n hn ⟨(R : ℂ) * u, Metric.ball_subset_closedBall (by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0)]
        rw [Metric.mem_ball, dist_zero_right] at hu; nlinarith), rfl⟩
    dsimp [fn, gn]
    rw [hleft_n n _ hmem, hinv_s.2.2.1 _ (by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0)]
      rw [Metric.mem_ball, dist_zero_right] at hu; nlinarith)]
  have hprod_R : deriv (fn n) 0 * deriv gn 0 = (R : ℂ) := by
    have h1 : HasDerivAt (fun u => fn n (gn u)) (deriv (fn n) 0 * deriv gn 0) 0 := by
      have hf : HasDerivAt (fn n) (deriv (fn n) 0) (gn 0) := by
        rw [hgn0]; exact ((hfn_diff n).differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
      have hg : HasDerivAt gn (deriv gn 0) 0 :=
        (hgn_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
      exact hf.comp 0 hg
    have h2 : HasDerivAt (fun u => fn n (gn u)) (R : ℂ) 0 := by
      have hlin : HasDerivAt (fun u : ℂ => (R : ℂ) * u) (R : ℂ) 0 := by simpa [mul_one] using (hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)
      exact hlin.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) hfn_gn)
    exact h1.unique h2
  have hR_le : R ≤ (deriv (fn n) 0).re := by
    have hnorm := congr_arg norm hprod_R
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hR0)] at hnorm
    have hfn_norm : ‖deriv (fn n) 0‖ = (deriv (fn n) 0).re := by
      have h1 : deriv (fn n) 0 = (((deriv (fn n) 0).re : ℝ) : ℂ) := by
        apply Complex.ext
        · simp
        · simpa [fn] using (hfn'_real n).1
      have hre_pos : 0 < (deriv (fn n) 0).re := hfn'_real n |>.2.1
      conv_lhs => rw [h1]
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hre_pos)]
    rw [hfn_norm] at hnorm
    nlinarith [(hfn'_real n).2.1, norm_nonneg (deriv gn 0)]
  rw [Real.dist_eq, abs_of_nonpos (by linarith [(hfn'_real n).2.2])]
  linarith [le_max_right (1 / 2 : ℝ) (1 - ε / 2)]

private lemma cor_2_2_ptwise_lim
    {P : ℂ[X]} {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (hs_pos : 0 < s)
    {Us : Set ℂ}
    (hUs_comp : ∃ p₀ ∈ P.eval ⁻¹' tangentDisc v s, Us = connectedComponentIn (P.eval ⁻¹' tangentDisc v s) p₀)
    (hUs_open : IsOpen Us) {z : ℂ} (hz : z ∈ Us) (hz_ne0 : z ≠ 0)
    {loc : ℂ → ℂ} {δ₀ δ₁ : ℝ}
    (hloc_diff : DifferentiableOn ℂ loc (Metric.ball 0 δ₀)) (hloc0 : loc 0 = 0)
    (hloc_inv : ∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w)
    (hloc_Us : ∀ t : ℝ, 0 < t → t * ‖v‖ < δ₀ → t < 2 * s → loc ((t : ℂ) * v) ∈ Us)
    (hloc_away_z : ∀ ⦃x : ℂ⦄, dist x 0 < δ₁ → dist (loc x) (loc 0) < ‖z‖ / 2)
    {η r₀ r_reg : ℝ} (hη_pos : 0 < η) (hη_lt : η ≤ 1 / 4) (hr₀_lt : r₀ < s * ‖v‖)
    (harg_small : ∀ (r' : ℝ) (u : ℂ), r₀ ≤ r' → r' ≤ s * ‖v‖ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r' : ℂ) * ((-v / (‖v‖ : ℂ)) * ((1 - u) / (1 + u))) ∈ Metric.ball (0 : ℂ) (min δ₀ δ₁))
    {φs : ℂ → ℂ} (hφs_diff : DifferentiableOn ℂ φs Us)
    (hφs_bij : BijOn φs Us (Metric.ball 0 1)) (hφs_z : φs z = 0)
    {rn : ℕ → ℝ} (hrn_in : ∀ n, r_reg < rn n ∧ rn n < s * ‖v‖)
    (hrn_mono : Monotone rn) (hrn_lim : Tendsto rn atTop (𝓝 (s * ‖v‖)))
    (hUr_props : ∀ r : ℝ, r_reg < r → r < s * ‖v‖ →
      IsOpen (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) ∧
      IsConnected (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z) ∧
      connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z ⊆ Us ∧
      z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z ∧
      (∀ b ∈ frontier (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z), ‖P.eval b - (s : ℂ) * v‖ = r) ∧
      HasNoHoles (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z))
    {φn ψn : ℕ → ℂ → ℂ}
    (hφn_diff : ∀ n, DifferentiableOn ℂ (φn n) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < rn n} z))
    (hψn_diff : ∀ n, DifferentiableOn ℂ (ψn n) (Metric.ball 0 1))
    (hφn_bij : ∀ n, BijOn (φn n) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < rn n} z) (Metric.ball 0 1))
    (hψn_bij : ∀ n, BijOn (ψn n) (Metric.ball 0 1) (connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < rn n} z))
    (hleft_n : ∀ n, ∀ w ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < rn n} z, ψn n (φn n w) = w)
    (hφn_z : ∀ n, φn n z = 0)
    (hexhaust : ∀ K : Set ℂ, IsCompact K → K ⊆ Us → ∃ N : ℕ, ∀ n ≥ N, K ⊆ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < rn n} z)
    (hfn'_real : ∀ n, (deriv (fun w => φs (ψn n w)) 0).im = 0 ∧
      0 < (deriv (fun w => φs (ψn n w)) 0).re ∧ (deriv (fun w => φs (ψn n w)) 0).re ≤ 1)
    (hfn'_lim : Tendsto (fun n => (deriv (fun w => φs (ψn n w)) 0).re) atTop (𝓝 1))
    (hfn_quant : ∀ (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1),
      ‖φs (ψn n w) - w‖ ^ 2 ≤ 2 * ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (fun u => φs (ψn n u)) 0).re))
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Tendsto (fun n => Real.cos θ * (-Real.log ‖φn n (loc ((s : ℂ) * v + (rn n : ℂ) *
        ((-v / (‖v‖ : ℂ)) * ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
          (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))))))‖))
      atTop (𝓝 (Real.cos θ * (if 0 < (((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re then
        -Real.log ‖φs (loc ((s : ℂ) * v + ((s * ‖v‖ : ℝ) : ℂ) *
          ((-v / (‖v‖ : ℂ)) * ((1 - ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
            (1 + ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))))))‖ else 0))) := by
  set ρ : ℝ := ‖v‖
  have hsρ_pos : 0 < s * ρ := mul_pos hs_pos hv
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]; rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  have hζ₀_mul_ρ : (ρ : ℂ) * ζ₀ = -v := by
    dsimp [ζ₀]; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
  have hM_norm_lt1 : ∀ u : ℂ, 0 < u.re → ‖M u‖ < 1 := by
    intro u hu; dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
    have hden_pos : 0 < ‖1 + u‖ := norm_pos_iff.mpr (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [div_lt_one hden_pos]
    have hsq : ‖1 - u‖ ^ 2 < ‖1 + u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]; nlinarith
    nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
  have hsv_add : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * ζ₀ = 0 := by
    push_cast; rw [mul_assoc, hζ₀_mul_ρ]; ring
  let wr : ℝ → ℂ → ℂ := fun r' u => loc ((s : ℂ) * v + (r' : ℂ) * M u)
  let Ur : ℝ → Set ℂ := fun r' => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r'} z
  let fn : ℕ → ℂ → ℂ := fun n w => φs (ψn n w)
  let gs : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖φs (wr (s * ρ) u)‖ else 0
  set u : ℂ := (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hu_cb : u ∈ Metric.closedBall (0 : ℂ) η := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hη_pos),
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hu_re : 0 < u.re := by
    dsimp [u]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero]
    exact mul_pos hη_pos (Real.cos_pos_of_mem_Ioo hθ)
  have hwr_lim : Tendsto (fun n => wr (rn n) u) atTop (𝓝 (wr (s * ρ) u)) := by
    have harg_b := Metric.ball_subset_ball (min_le_left _ _)
      (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl hu_cb)
    have hc_loc := (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt
    have harg_lim : Tendsto (fun n => (s : ℂ) * v + (rn n : ℂ) * M u) atTop (𝓝 ((s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M u)) :=
      tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto _).comp hrn_lim).mul tendsto_const_nhds)
    exact hc_loc.tendsto.comp harg_lim
  -- `wr (s ρ) u ∈ Us`, so a closed ball `closedBall (wr (s ρ) u) δu ⊂ Us` lies in `Ur (rn N₀)` for some `N₀`!
  -- Therefore for all `n ≥ N₀`, `wr (rn n) u ∈ closedBall (wr (s ρ) u) δu ⊆ Ur (rn N₀) ⊆ Ur (rn n)`,
  -- so by Schwarz lemma on `φn n ∘ ψn N₀ : 𝔻 → 𝔻`, `‖φn n (wr (rn n) u)‖ ≤ R_u < 1` uniformly!
  have hwr_s_Us : wr (s * ρ) u ∈ Us := by
    -- Same check as `hwr_Us_cl`: `wr (s ρ) u ∈ Us` because `u.re > 0`
    have hbase_in : wr (s * ρ) (η / 2 : ℂ) ∈ Us := by
      have harg : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M (η / 2 : ℂ) =
          (((2 * (η / 2) * s / (1 + η / 2) : ℝ) : ℂ) * v) := by
        dsimp [M]
        have h1 : (1 : ℂ) + (η / 2 : ℂ) ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this; linarith
        have h2η : (2 : ℂ) + (η : ℂ) ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this; linarith
        have h2 : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * (ζ₀ * ((1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ)))) =
            (s : ℂ) * v * (1 - (1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ))) := by
          have hsv' := hsv_add; push_cast at hsv' ⊢
          linear_combination ((1 - (η / 2 : ℂ)) / (1 + (η / 2 : ℂ))) * hsv'
        rw [h2]; push_cast; field_simp [h1, h2η]; ring
      have hmem_b := Metric.ball_subset_ball (min_le_left _ _)
        (harg_small (s * ρ) (η / 2 : ℂ) (le_of_lt hr₀_lt) le_rfl
          (by rw [Metric.mem_closedBall, dist_zero_right, show (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith))
      dsimp [wr]; rw [harg]
      refine hloc_Us _ (by positivity) ?_ (by rw [div_lt_iff₀ (by linarith)]; nlinarith [hη_pos, hη_lt, hs_pos])
      have hnorm := Metric.mem_ball.mp hmem_b
      rw [dist_zero_right, harg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm; exact hnorm
    have hseg_conn : IsPreconnected
        ((fun τ : ℝ => wr (s * ρ) (((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u)) '' Set.Icc 0 1) := by
      refine isPreconnected_Icc.image _ ?_
      have hlin : Continuous (fun τ : ℝ => ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u) := by fun_prop
      have hM_c : ContinuousOn M (Metric.closedBall 0 η) := by
        dsimp [M]; refine continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
          (continuousOn_const.add continuousOn_id) (fun w hw h0 => by
            have h1 : w = -1 := eq_neg_of_add_eq_zero_right h0
            rw [Metric.mem_closedBall, dist_zero_right, h1, norm_neg, norm_one] at hw; linarith))
      refine hloc_diff.continuousOn.comp
        (continuousOn_const.add (continuousOn_const.mul (hM_c.comp hlin.continuousOn (fun τ hτ => by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb
          calc ‖((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u‖ ≤ (1 - τ) * (η / 2) + τ * ‖u‖ := by
                refine le_trans (norm_add_le _ _) ?_
                rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                  Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
                  show ‖(η / 2 : ℂ)‖ = η / 2 by
                    have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
                    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
            _ ≤ η := by nlinarith [hτ.1, hτ.2, hη_pos]))))
        (fun τ hτ => Metric.ball_subset_ball (min_le_left _ _)
          (harg_small (s * ρ) _ (le_of_lt hr₀_lt) le_rfl (by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb
            calc ‖((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u‖ ≤ (1 - τ) * (η / 2) + τ * ‖u‖ := by
                  refine le_trans (norm_add_le _ _) ?_
                  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
                    show ‖(η / 2 : ℂ)‖ = η / 2 by
                      have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
                      rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
              _ ≤ η := by nlinarith [hτ.1, hτ.2, hη_pos])))
    rcases hUs_comp with ⟨p₀, _, hUs_eq⟩
    rw [hUs_eq] at hbase_in ⊢
    rw [connectedComponentIn_eq hbase_in]
    refine hseg_conn.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ ?_ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    rintro _ ⟨τ, hτ, rfl⟩
    set uτ := ((1 - τ : ℝ) : ℂ) * (η / 2 : ℂ) + (τ : ℂ) * u
    have huτ_cb : uτ ∈ Metric.closedBall (0 : ℂ) η := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu_cb
      calc ‖uτ‖ ≤ (1 - τ) * (η / 2) + τ * ‖u‖ := by
            refine le_trans (norm_add_le _ _) ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [hτ.2]), Real.norm_of_nonneg hτ.1,
              show ‖(η / 2 : ℂ)‖ = η / 2 by
                have : (η / 2 : ℂ) = (((η / 2 : ℝ)) : ℂ) := by push_cast; rfl
                rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
        _ ≤ η := by nlinarith [hτ.1, hτ.2, hη_pos]
    have huτ_re : 0 < uτ.re := by
      dsimp [uτ]; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hη2 : ((η : ℂ) / 2).re = η / 2 := by simp
      rw [hη2]
      rcases eq_or_lt_of_le hτ.1 with rfl | hpos
      · simp; linarith
      · nlinarith [hτ.2, hη_pos, hu_re]
    have harg_b' := Metric.ball_subset_ball (min_le_left _ _)
      (harg_small (s * ρ) uτ (le_of_lt hr₀_lt) le_rfl huτ_cb)
    change ‖P.eval (wr (s * ρ) uτ) - (s : ℂ) * v‖ < s * ρ
    dsimp [wr]; rw [hloc_inv _ harg_b', add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hsρ_pos)]
    nlinarith [hM_norm_lt1 uτ huτ_re]
  obtain ⟨δu, hδu, hball_u⟩ := Metric.isOpen_iff.mp hUs_open (wr (s * ρ) u) hwr_s_Us
  have hcb_u_sub : Metric.closedBall (wr (s * ρ) u) (δu / 2) ⊆ Us :=
    (Metric.closedBall_subset_ball (half_lt_self hδu)).trans hball_u
  obtain ⟨N₀, hN₀⟩ := hexhaust _ (isCompact_closedBall _ _) hcb_u_sub
  have hUr_mono : ∀ m n : ℕ, m ≤ n → Ur (rn m) ⊆ Ur (rn n) := fun m n hmn =>
    (hUr_props (rn m) (hrn_in m).1 (hrn_in m).2).2.1.isPreconnected.subset_connectedComponentIn
      (hUr_props (rn m) (hrn_in m).1 (hrn_in m).2).2.2.2.1
      (fun w hw => lt_of_lt_of_le (show ‖P.eval w - (s : ℂ) * v‖ < rn m from connectedComponentIn_subset _ z hw) (hrn_mono hmn))
  -- Max of `‖φn N₀‖` on compact `closedBall (wr (s ρ) u) (δu / 2) ⊆ Ur (rn N₀)` is some `Ru < 1`!
  have hcont_N₀ : ContinuousOn (fun w => ‖φn N₀ w‖) (Metric.closedBall (wr (s * ρ) u) (δu / 2)) :=
    ((hφn_diff N₀).continuousOn.mono (hN₀ N₀ le_rfl)).norm
  obtain ⟨wmax, hwmax_cb, hwmax_max⟩ :=
    (isCompact_closedBall (wr (s * ρ) u) (δu / 2)).exists_isMaxOn
      ⟨wr (s * ρ) u, Metric.mem_closedBall_self (le_of_lt (half_pos hδu))⟩ hcont_N₀
  set Ru : ℝ := ‖φn N₀ wmax‖
  have hRu_lt1 : Ru < 1 := by
    simpa [Ru, Metric.mem_ball, dist_zero_right] using (hφn_bij N₀).mapsTo (hN₀ N₀ le_rfl hwmax_cb)
  -- For all `n ≥ N₀` with `wr (rn n) u ∈ closedBall (wr (s ρ) u) (δu / 2)`, `‖φn n (wr (rn n) u)‖ ≤ Ru`!
  have hwn_le_Ru : ∀ᶠ n : ℕ in atTop, wr (rn n) u ∈ Ur (rn n) ∧ ‖φn n (wr (rn n) u)‖ ≤ Ru := by
    filter_upwards [Filter.eventually_ge_atTop N₀,
      hwr_lim.eventually (Metric.ball_mem_nhds _ (half_pos hδu))] with n hn hnear
    have hcb_mem : wr (rn n) u ∈ Metric.closedBall (wr (s * ρ) u) (δu / 2) := Metric.ball_subset_closedBall hnear
    have hin_N₀ : wr (rn n) u ∈ Ur (rn N₀) := hN₀ N₀ le_rfl hcb_mem
    have hin_n : wr (rn n) u ∈ Ur (rn n) := hUr_mono N₀ n hn hin_N₀
    refine ⟨hin_n, ?_⟩
    -- Schwarz lemma on `φn n ∘ ψn N₀ : 𝔻 → 𝔻` fixing `0`!
    have hcomp_diff : DifferentiableOn ℂ (fun w => φn n (ψn N₀ w)) (Metric.ball 0 1) :=
      (hφn_diff n).comp (hψn_diff N₀) (fun w hw => hUr_mono N₀ n hn ((hψn_bij N₀).mapsTo hw))
    have hcomp_maps : MapsTo (fun w => φn n (ψn N₀ w)) (Metric.ball 0 1) (Metric.closedBall 0 1) :=
      fun w hw => Metric.ball_subset_closedBall ((hφn_bij n).mapsTo (hUr_mono N₀ n hn ((hψn_bij N₀).mapsTo hw)))
    have hcomp0 : φn n (ψn N₀ 0) = 0 := by
      calc φn n (ψn N₀ 0) = φn n (ψn N₀ (φn N₀ z)) := by rw [hφn_z N₀]
        _ = φn n z := by rw [hleft_n N₀ z (hUr_props (rn N₀) (hrn_in N₀).1 (hrn_in N₀).2).2.2.2.1]
        _ = 0 := hφn_z n
    have hsch := Complex.norm_le_norm_of_mapsTo_ball hcomp_diff hcomp_maps hcomp0
      (by simpa [Metric.mem_ball, dist_zero_right] using (hφn_bij N₀).mapsTo hin_N₀)
    rw [hleft_n N₀ _ hin_N₀] at hsch
    exact le_trans hsch (hwmax_max hcb_mem)
  -- Hence `‖φs (wr (rn n) u) - φn n (wr (rn n) u)‖ → 0` by `hfn_quant`!
  have hdiff_zero : Tendsto (fun n => ‖φs (wr (rn n) u) - φn n (wr (rn n) u)‖) atTop (𝓝 0) := by
    have hbound_lim : Tendsto (fun n => Real.sqrt (2 * ((1 + Ru) / (1 - Ru)) * (1 - (deriv (fn n) 0).re)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 2 * ((1 + Ru) / (1 - Ru)) * (1 - (deriv (fn n) 0).re)) atTop (𝓝 0) := by
        simpa [fn, sub_self, mul_zero] using (tendsto_const_nhds (x := 2 * ((1 + Ru) / (1 - Ru)))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hfn'_lim)
      simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h1
    refine squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hbound_lim
    filter_upwards [hwn_le_Ru] with n ⟨hin_n, hle_Ru⟩
    have hq := hfn_quant n (φn n (wr (rn n) u)) ((hφn_bij n).mapsTo hin_n)
    rw [hleft_n n _ hin_n] at hq
    have hmono_frac : (1 + ‖φn n (wr (rn n) u)‖) / (1 - ‖φn n (wr (rn n) u)‖) ≤ (1 + Ru) / (1 - Ru) := by
      rw [div_le_div_iff₀ (by linarith [norm_nonneg (φn n (wr (rn n) u))]) (by linarith)]
      nlinarith [hle_Ru]
    have h1m_nn : 0 ≤ 1 - (deriv (fn n) 0).re := by linarith [(hfn'_real n).2.2]
    have hsq_le : ‖φs (wr (rn n) u) - φn n (wr (rn n) u)‖ ^ 2 ≤
        2 * ((1 + Ru) / (1 - Ru)) * (1 - (deriv (fn n) 0).re) :=
      le_trans hq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono_frac (by norm_num)) h1m_nn)
    exact Real.le_sqrt_of_sq_le hsq_le
  have hφs_lim : Tendsto (fun n => ‖φs (wr (rn n) u)‖) atTop (𝓝 ‖φs (wr (s * ρ) u)‖) :=
    (((hφs_diff.differentiableAt (hUs_open.mem_nhds hwr_s_Us)).continuousAt.norm).tendsto).comp hwr_lim
  have hφn_norm_lim : Tendsto (fun n => ‖φn n (wr (rn n) u)‖) atTop (𝓝 ‖φs (wr (s * ρ) u)‖) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hφs_lim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdiff_zero (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq] at h1 h2 ⊢
    rw [sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
    have htri : |‖φn n (wr (rn n) u)‖ - ‖φs (wr (rn n) u)‖| ≤ ‖φs (wr (rn n) u) - φn n (wr (rn n) u)‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le _ _
    have htri2 := abs_sub_le ‖φn n (wr (rn n) u)‖ ‖φs (wr (rn n) u)‖ ‖φs (wr (s * ρ) u)‖
    linarith
  have hφs_u_ne0 : ‖φs (wr (s * ρ) u)‖ ≠ 0 := by
    refine norm_ne_zero_iff.mpr (fun h0 => ?_)
    have heq := hφs_bij.injOn hwr_s_Us hz (h0.trans hφs_z.symm)
    have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
      (harg_small (s * ρ) u (le_of_lt hr₀_lt) le_rfl hu_cb))
    have hnear := hloc_away_z hmem
    rw [dist_eq_norm, hloc0, sub_zero] at hnear
    change ‖wr (s * ρ) u‖ < ‖z‖ / 2 at hnear; rw [heq] at hnear; linarith [norm_pos_iff.mpr hz_ne0]
  have hlog_lim := ((Real.continuousAt_log hφs_u_ne0).tendsto.comp hφn_norm_lim).neg.const_mul (Real.cos θ)
  change Tendsto (fun n => Real.cos θ * (-Real.log ‖φn n (wr (rn n) u)‖)) atTop (𝓝 (Real.cos θ * gs u))
  have hgs_u : gs u = -Real.log ‖φs (wr (s * ρ) u)‖ := by dsimp [gs]; rw [if_pos hu_re]
  rw [hgs_u]
  exact hlog_lim

/-- **Corollary 2.2 (`cor:kernel`, Kernel-to-secant bound):**
    For a normalized polynomial `P` of degree `d ≥ 2`, target `v ≠ 0` (`ρ = ‖v‖ > 0`), `s > 1/2`,
    connected component `U_s` of `P⁻¹(tangentDisc v s)` having `0` on its boundary (via the local
    inverse near `0`), and conformal bijection `ξ : U_s → {Re > 0}` satisfying
    `((s * v / P w - 1/2) / ξ w) → 1` as `w → 0` within `U_s`, for every `z ∈ U_s`:
    `2 * (ξ z).re / (d * s²) ≤ ρ² / ‖z‖²` and `(2 * (ξ z).re / d) * (‖P z‖ / (s * ρ))² ≤ ‖P z / z‖²`. -/
theorem cor_2_2_kernel_secant_bound {d : ℕ} (hd : 2 ≤ d) {P : ℂ[X]} (hP : IsNormalized d P)
    {v : ℂ} (hv : 0 < ‖v‖) {s : ℝ} (hs : 1 / 2 < s)
    {Us : Set ℂ}
    (hUs_comp : ∃ p₀ ∈ P.eval ⁻¹' tangentDisc v s, Us = connectedComponentIn (P.eval ⁻¹' tangentDisc v s) p₀)
    (hUs_local : ∃ (loc : ℂ → ℂ) (δ₀ : ℝ), 0 < δ₀ ∧
      DifferentiableOn ℂ loc (Metric.ball 0 δ₀) ∧ loc 0 = 0 ∧
      (∀ w ∈ Metric.ball (0 : ℂ) δ₀, P.eval (loc w) = w) ∧
      (∀ t : ℝ, 0 < t → t * ‖v‖ < δ₀ → t < 2 * s → loc ((t : ℂ) * v) ∈ Us))
    {ξ : ℂ → ℂ}
    (hξ_diff : DifferentiableOn ℂ ξ Us)
    (hξ_bij : BijOn ξ Us {w : ℂ | 0 < w.re})
    (hξ_asymp : Tendsto (fun w => ((s : ℂ) * v / P.eval w - (1 / 2 : ℂ)) / ξ w) (𝓝[Us] 0) (𝓝 1))
    {z : ℂ} (hz : z ∈ Us) :
    2 * (ξ z).re / ((d : ℝ) * s ^ 2) ≤ ‖v‖ ^ 2 / ‖z‖ ^ 2 ∧
    (2 * (ξ z).re / (d : ℝ)) * (‖P.eval z‖ / (s * ‖v‖)) ^ 2 ≤ ‖P.eval z / z‖ ^ 2 := by
  set ρ : ℝ := ‖v‖
  have hs_pos : 0 < s := by linarith
  have hsρ_pos : 0 < s * ρ := mul_pos hs_pos hv
  have hUs_open : IsOpen Us := by
    rcases hUs_comp with ⟨p₀, _, rfl⟩
    have hΔ_open : IsOpen (tangentDisc v s) :=
      isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    exact (hΔ_open.preimage P.continuous).connectedComponentIn
  have hUs_sub : Us ⊆ P.eval ⁻¹' tangentDisc v s := by
    rcases hUs_comp with ⟨p₀, _, rfl⟩
    exact connectedComponentIn_subset _ p₀
  have hUs_conn : IsConnected Us := by
    rcases hUs_comp with ⟨p₀, hp₀, rfl⟩
    exact ⟨⟨p₀, mem_connectedComponentIn hp₀⟩, isPreconnected_connectedComponentIn⟩
  have hPz_mem : P.eval z ∈ tangentDisc v s := hUs_sub hz
  have hz_ne0 : z ≠ 0 := by
    intro h0; subst h0
    have h1 : ‖P.eval 0 - (s : ℂ) * v‖ < s * ρ := hPz_mem
    rw [hP.2.1, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos)] at h1
    exact lt_irrefl _ h1
  -- Deduce the second inequality once the first is proved!
  suffices hfirst : 2 * (ξ z).re / ((d : ℝ) * s ^ 2) ≤ ρ ^ 2 / ‖z‖ ^ 2 by
    refine ⟨hfirst, ?_⟩
    rw [norm_div, div_pow, div_pow, mul_pow]
    have h1 := mul_le_mul_of_nonneg_left hfirst (sq_nonneg ‖P.eval z‖)
    have hρ_ne : ρ ≠ 0 := ne_of_gt hv
    have hs_ne : s ≠ 0 := ne_of_gt hs_pos
    have hz_ne : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne0
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hlhs : ‖P.eval z‖ ^ 2 * (2 * (ξ z).re / ((d : ℝ) * s ^ 2)) =
        2 * (ξ z).re / (d : ℝ) * (‖P.eval z‖ ^ 2 / (s ^ 2 * ρ ^ 2)) * ρ ^ 2 := by
      field_simp [hρ_ne, hs_ne, hd_ne]
    have hrhs : ‖P.eval z‖ ^ 2 * (ρ ^ 2 / ‖z‖ ^ 2) = ‖P.eval z‖ ^ 2 / ‖z‖ ^ 2 * ρ ^ 2 := by ring
    rw [hlhs, hrhs] at h1
    exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hv)
  -- Setup local inverse `loc` near `0`, unit direction `ζ₀ = -v / ρ`, and Möbius map `M(u) = ζ₀ * (1 - u) / (1 + u)`
  obtain ⟨loc, δ₀, hδ₀, hloc_diff, hloc0, hloc_inv, hloc_Us⟩ := hUs_local
  set ζ₀ : ℂ := -v / (ρ : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀]
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv), div_self (ne_of_gt hv)]
  have hζ₀_mul_ρ : (ρ : ℂ) * ζ₀ = -v := by
    dsimp [ζ₀]; field_simp [show (ρ : ℂ) ≠ 0 by exact_mod_cast ne_of_gt hv]
  let M : ℂ → ℂ := fun u => ζ₀ * ((1 - u) / (1 + u))
  have hM_norm_lt1 : ∀ u : ℂ, 0 < u.re → ‖M u‖ < 1 := by
    intro u hu
    dsimp [M]; rw [norm_mul, hζ₀_norm, one_mul, norm_div]
    have hden_pos : 0 < ‖1 + u‖ := norm_pos_iff.mpr (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [div_lt_one hden_pos]
    have hsq : ‖1 - u‖ ^ 2 < ‖1 + u‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im]
      nlinarith
    nlinarith [norm_nonneg (1 - u), norm_nonneg (1 + u)]
  -- Choose `η ∈ (0, 1/4)` small enough that for `r ∈ [r_min, s ρ]` and `u ∈ closedBall 0 η`:
  -- `s v + r * M u ∈ ball 0 δ₀` and `loc (s v + r * M u) ≠ z`!
  have hM0 : M 0 = ζ₀ := by simp [M]
  have hsv_add : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * ζ₀ = 0 := by
    push_cast; rw [mul_assoc, hζ₀_mul_ρ]; ring
  have hloc_cont0 : ContinuousAt loc 0 :=
    (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀))).continuousAt
  obtain ⟨δ₁, hδ₁, hloc_away_z⟩ := Metric.continuousAt_iff.mp hloc_cont0 (‖z‖ / 2)
    (half_pos (norm_pos_iff.mpr hz_ne0))
  set δ_ball : ℝ := min δ₀ δ₁
  have hδ_ball_pos : 0 < δ_ball := lt_min hδ₀ hδ₁
  -- Choose `η` and `r_min < s ρ` so that:
  -- (i) `‖s v + r M u‖ < δ_ball` for all `r ∈ [r_min, s ρ]` and `u ∈ closedBall 0 η`,
  -- (ii) `z ∈ U^{(r)}` for all `r ∈ [r_min, s ρ)`!
  -- First show `∃ r_z < s ρ` such that `z` lies in the same component of `{‖P - s v‖ < r}` as points near `0`!
  have hex_rz : ∃ r_z : ℝ, 0 < r_z ∧ r_z < s * ρ ∧ s * ρ - r_z < δ_ball ∧
      ∀ r : ℝ, r_z < r → r < s * ρ →
        z ∈ connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r}
          (loc (((s * ρ - r + (r - r_z) / 2 : ℝ) / ρ : ℂ) * v)) := by
    -- Take a fixed basepoint `p₁ = loc (t₁ * v) ∈ Us` with `t₁` tiny!
    set t₁ : ℝ := min (min (δ_ball / (2 * ρ)) s) (1 / 4)
    have ht₁_pos : 0 < t₁ := lt_min (lt_min (div_pos hδ_ball_pos (by positivity)) hs_pos) (by norm_num)
    have ht₁_ball : t₁ * ρ < δ₀ := by
      have h1 : t₁ ≤ δ_ball / (2 * ρ) := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : t₁ * ρ ≤ δ_ball / 2 := by
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hv)
        have hEq : δ_ball / (2 * ρ) * ρ = δ_ball / 2 := by field_simp [ne_of_gt hv]
        linarith
      linarith [min_le_left δ₀ δ₁]
    have ht₁_2s : t₁ < 2 * s := by
      have : t₁ ≤ s := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    set p₁ : ℂ := loc ((t₁ : ℂ) * v)
    have hp₁_Us : p₁ ∈ Us := hloc_Us t₁ ht₁_pos ht₁_ball ht₁_2s
    have hUs_pconn : IsPathConnected Us :=
      hUs_open.isConnected_iff_isPathConnected.mp hUs_conn
    obtain ⟨γ, hγ_mem⟩ := hUs_pconn.joinedIn p₁ hp₁_Us z hz
    have hcomp_img : IsCompact ((fun w => ‖P.eval w - (s : ℂ) * v‖) '' Set.range γ) :=
      (isCompact_range γ.continuous).image
        (continuous_norm.comp (P.continuous.sub continuous_const))
    obtain ⟨rmax, hrmax_mem, hrmax⟩ :=
      hcomp_img.exists_isMaxOn ⟨_, ⟨p₁, ⟨0, γ.source⟩, rfl⟩⟩ continuousOn_id
    rcases hrmax_mem with ⟨_, ⟨t_m, rfl⟩, hrmax_eq⟩
    have hrmax_nn : 0 ≤ rmax := by rw [← hrmax_eq]; exact norm_nonneg _
    have hrmax_lt : rmax < s * ρ := by rw [← hrmax_eq]; exact hUs_sub (hγ_mem t_m)
    set r_z : ℝ := max ((rmax + s * ρ) / 2) ((s - t₁ / 2) * ρ)
    have hr_z_lt : r_z < s * ρ := max_lt (by linarith) (by nlinarith)
    have hr_z_pos : 0 < r_z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr_z_gap : s * ρ - r_z < δ_ball := by
      have h1 : t₁ ≤ δ_ball / (2 * ρ) := le_trans (min_le_left _ _) (min_le_left _ _)
      have h2 : t₁ * ρ ≤ δ_ball / 2 := by
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hv)
        have hEq : δ_ball / (2 * ρ) * ρ = δ_ball / 2 := by field_simp [ne_of_gt hv]
        linarith
      have h3 : (s - t₁ / 2) * ρ ≤ r_z := le_max_right _ _
      nlinarith [hδ_ball_pos]
    refine ⟨r_z, hr_z_pos, hr_z_lt, hr_z_gap, ?_⟩
    intro r hrz hr_lt
    -- Both `z` and `p₁` lie on `Set.range γ ⊆ {‖P - s v‖ < r}` (connected!),
    -- and the straight segment in target plane from `(t₁ * v)` to `((s ρ - r + (r - r_z)/2)/ρ * v)` lies in `ball 0 δ₀ ∩ {‖w - s v‖ < r}`!
    have hγ_in : Set.range γ ⊆ {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} := by
      rintro _ ⟨u, rfl⟩
      have hle : ‖P.eval (γ u) - (s : ℂ) * v‖ ≤ rmax :=
        hrmax ⟨γ u, ⟨u, rfl⟩, rfl⟩
      have hrz_gt : rmax < r_z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      change ‖P.eval (γ u) - (s : ℂ) * v‖ < r
      linarith
    set t₂ : ℝ := (s * ρ - r + (r - r_z) / 2) / ρ
    have ht₂_pos : 0 < t₂ := div_pos (by linarith) hv
    have ht₂_le_t₁ : t₂ ≤ t₁ := by
      have h1 : (s - t₁ / 2) * ρ ≤ r_z := le_max_right _ _
      dsimp [t₂]; rw [div_le_iff₀ hv]; nlinarith
    -- Segment `τ ↦ loc (τ * v)` for `τ ∈ [t₂, t₁]` is connected inside `{‖P - s v‖ < r}`!
    have hseg_in : (fun τ : ℝ => loc ((τ : ℂ) * v)) '' Set.Icc t₂ t₁ ⊆
        {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} := by
      rintro _ ⟨τ, hτ, rfl⟩
      have hτ_ball : (τ : ℂ) * v ∈ Metric.ball (0 : ℂ) δ₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_trans (le_of_lt ht₂_pos) hτ.1)]
        nlinarith [hτ.2, ht₁_ball]
      change ‖P.eval (loc ((τ : ℂ) * v)) - (s : ℂ) * v‖ < r
      rw [hloc_inv _ hτ_ball]
      have hfac : (τ : ℂ) * v - (s : ℂ) * v = ((τ - s : ℝ) : ℂ) * v := by push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hτ_lt_s : τ < s := lt_of_le_of_lt hτ.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      rw [abs_of_neg (by linarith)]
      have h1 : (s - τ) * ρ ≤ (s - t₂) * ρ := by nlinarith [hτ.1]
      have h2 : (s - t₂) * ρ = r - (r - r_z) / 2 := by dsimp [t₂]; field_simp [ne_of_gt hv]; ring
      have h0 : -(τ - s) * ‖v‖ = (s - τ) * ρ := by dsimp [ρ]; ring
      linarith
    have hseg_conn : IsPreconnected ((fun τ : ℝ => loc ((τ : ℂ) * v)) '' Set.Icc t₂ t₁) := by
      refine (isPreconnected_Icc).image _ ?_
      refine hloc_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn ?_
      intro τ hτ
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_trans (le_of_lt ht₂_pos) hτ.1)]
      nlinarith [hτ.2, ht₁_ball]
    have hγ_conn : IsPreconnected (Set.range γ) := isPreconnected_range γ.continuous
    have hunion_conn : IsPreconnected ((fun τ : ℝ => loc ((τ : ℂ) * v)) '' Set.Icc t₂ t₁ ∪ Set.range γ) :=
      hseg_conn.union p₁ ⟨t₁, ⟨ht₂_le_t₁, le_rfl⟩, rfl⟩ ⟨0, γ.source⟩ hγ_conn
    have hbase : loc (((s * ρ - r + (r - r_z) / 2 : ℝ) / ρ : ℂ) * v) = loc ((t₂ : ℂ) * v) := by
      dsimp [t₂]; push_cast; rfl
    rw [hbase]
    exact hunion_conn.subset_connectedComponentIn (Or.inl ⟨t₂, ⟨le_rfl, ht₂_le_t₁⟩, rfl⟩)
      (union_subset hseg_in hγ_in) (Or.inr ⟨1, γ.target⟩)
  obtain ⟨r_z, hr_z_pos, hr_z_lt, hr_z_gap, hz_in_Ur⟩ := hex_rz
  -- Choose `η > 0` and `r₀ ∈ [r_z, s ρ)` so `w_r(M u) = loc (s v + r M u)` is well-defined and disjoint from `z`
  set η : ℝ := min (1 / 4) (δ_ball / (12 * s * ρ))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδ_ball_pos (by positivity))
  have hη_lt : η ≤ 1 / 4 := min_le_left _ _
  set r₀ : ℝ := max r_z (s * ρ - δ_ball / 4)
  have hr₀_lt : r₀ < s * ρ := max_lt hr_z_lt (by linarith)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hr_z_pos (le_max_left _ _)
  have harg_small : ∀ (r : ℝ) (u : ℂ), r₀ ≤ r → r ≤ s * ρ → u ∈ Metric.closedBall (0 : ℂ) η →
      (s : ℂ) * v + (r : ℂ) * M u ∈ Metric.ball (0 : ℂ) δ_ball := by
    intro r u hr1 hr2 hu
    have hu_le : ‖u‖ ≤ η := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hM_diff : ‖M u - ζ₀‖ ≤ 3 * ‖u‖ := by
      dsimp [M]
      have h1 : ζ₀ * ((1 - u) / (1 + u)) - ζ₀ = ζ₀ * (-2 * u / (1 + u)) := by
        have hne : 1 + u ≠ 0 := by
          intro h0; have := congr_arg norm (eq_neg_of_add_eq_zero_right h0)
          simp at this; linarith
        field_simp [hne]; ring
      rw [h1, norm_mul, hζ₀_norm, one_mul, norm_div, norm_mul, norm_neg, Complex.norm_ofNat]
      have hden : 3 / 4 ≤ ‖1 + u‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-u); simp at this; linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg u]
    have hsplit : (s : ℂ) * v + (r : ℂ) * M u =
        (((r - s * ρ : ℝ) : ℂ)) * ζ₀ + (r : ℂ) * (M u - ζ₀) := by
      have hsv' := hsv_add
      push_cast at hsv' ⊢
      linear_combination hsv'
    rw [Metric.mem_ball, dist_zero_right, hsplit]
    have h1 : ‖(((r - s * ρ : ℝ) : ℂ)) * ζ₀‖ ≤ δ_ball / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ₀_norm, mul_one, abs_of_nonpos (by linarith)]
      linarith [le_max_right r_z (s * ρ - δ_ball / 4)]
    have h2 : ‖(r : ℂ) * (M u - ζ₀)‖ ≤ δ_ball / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt (lt_of_lt_of_le hr₀_pos hr1))]
      have hη_le : η ≤ δ_ball / (12 * s * ρ) := min_le_right _ _
      have h3 : 3 * η * (s * ρ) ≤ δ_ball / 4 := by
        have := mul_le_mul_of_nonneg_right hη_le (by positivity : 0 ≤ 3 * (s * ρ))
        have heq : δ_ball / (12 * s * ρ) * (3 * (s * ρ)) = δ_ball / 4 := by field_simp [ne_of_gt hsρ_pos]; ring
        linarith
      calc
        r * ‖M u - ζ₀‖ ≤ (s * ρ) * (3 * η) :=
          mul_le_mul hr2 (le_trans hM_diff (by linarith)) (norm_nonneg _) (le_of_lt hsρ_pos)
        _ = 3 * η * (s * ρ) := by ring
        _ ≤ δ_ball / 4 := h3
    calc
      ‖(((r - s * ρ : ℝ) : ℂ)) * ζ₀ + (r : ℂ) * (M u - ζ₀)‖
          ≤ ‖(((r - s * ρ : ℝ) : ℂ)) * ζ₀‖ + ‖(r : ℂ) * (M u - ζ₀)‖ := norm_add_le _ _
      _ ≤ δ_ball / 4 + δ_ball / 4 := add_le_add h1 h2
      _ < δ_ball := by linarith
  -- Define `wr r u := loc (s v + r M u)` and the normalized Riemann map `φ_s : U_s → 𝔻` (`φ_s z = 0`, `φ_s' z > 0`)!
  let wr : ℝ → ℂ → ℂ := fun r u => loc ((s : ℂ) * v + (r : ℂ) * M u)
  have hξz_re : 0 < (ξ z).re := hξ_bij.mapsTo hz
  have hξ'_z : deriv ξ z ≠ 0 := deriv_ne_zero_of_injOn hUs_open hξ_diff hξ_bij.injOn z hz
  -- Normalized Riemann map `φs : U_s → 𝔻` with `φs z = 0` and `(deriv φs z).re > 0, (deriv φs z).im = 0`
  let rot : ℂ := star (deriv ξ z) / (‖deriv ξ z‖ : ℂ)
  have hrot_norm : ‖rot‖ = 1 := by
    dsimp [rot]; rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hξ'_z)]
  let φs : ℂ → ℂ := fun w => rot * ((ξ w - ξ z) / (ξ w + star (ξ z)))
  have hφs_norm_lt1 : ∀ w ∈ Us, ‖φs w‖ < 1 := by
    intro w hw
    have hw_re : 0 < (ξ w).re := hξ_bij.mapsTo hw
    dsimp [φs]; rw [norm_mul, hrot_norm, one_mul, norm_div]
    have hden_pos : 0 < ‖ξ w + (starRingEnd ℂ) (ξ z)‖ := norm_pos_iff.mpr (by
      intro h0; have := congr_arg Complex.re h0; simp at this; linarith)
    rw [div_lt_one hden_pos]
    have hsq : ‖ξ w - ξ z‖ ^ 2 < ‖ξ w + (starRingEnd ℂ) (ξ z)‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.conj_re, Complex.conj_im]
      nlinarith
    nlinarith [norm_nonneg (ξ w - ξ z), norm_nonneg (ξ w + (starRingEnd ℂ) (ξ z))]
  have hφs_diff : DifferentiableOn ℂ φs Us := by
    refine (differentiableOn_const rot).mul ((hξ_diff.sub (differentiableOn_const (ξ z))).div
      (hξ_diff.add (differentiableOn_const (star (ξ z)))) (fun w hw h0 => ?_))
    have hw_re : 0 < (ξ w).re := hξ_bij.mapsTo hw
    have := congr_arg Complex.re h0; simp [Complex.star_def] at this; linarith
  have hφs_bij : BijOn φs Us (Metric.ball 0 1) := by
    refine ⟨fun w hw => by rw [Metric.mem_ball, dist_zero_right]; exact hφs_norm_lt1 w hw, ?_, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have hrot_ne : rot ≠ 0 := norm_pos_iff.mp (by rw [hrot_norm]; exact zero_lt_one)
      have hq := mul_left_cancel₀ hrot_ne heq
      have hd1 : ξ w₁ + star (ξ z) ≠ 0 := fun h0 => by
        have := congr_arg Complex.re h0; simp [Complex.star_def] at this
        linarith [show 0 < (ξ w₁).re from hξ_bij.mapsTo hw₁]
      have hd2 : ξ w₂ + star (ξ z) ≠ 0 := fun h0 => by
        have := congr_arg Complex.re h0; simp [Complex.star_def] at this
        linarith [show 0 < (ξ w₂).re from hξ_bij.mapsTo hw₂]
      have hcross : (ξ w₁ - ξ z) * (ξ w₂ + star (ξ z)) = (ξ w₂ - ξ z) * (ξ w₁ + star (ξ z)) :=
        (div_eq_div_iff hd1 hd2).mp hq
      have hdiff : (ξ w₁ - ξ w₂) * (ξ z + star (ξ z)) = 0 := by linear_combination hcross
      have hre_ne : ξ z + star (ξ z) ≠ 0 := fun h0 => by
        have := congr_arg Complex.re h0; simp [Complex.star_def] at this; linarith
      exact hξ_bij.injOn hw₁ hw₂ (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hre_ne))
    · intro u hu
      have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      set u' : ℂ := rot⁻¹ * u
      have hu'1 : ‖u'‖ < 1 := by dsimp [u']; rw [norm_mul, norm_inv, hrot_norm, inv_one, one_mul]; exact hu1
      have h1mu' : 1 - u' ≠ 0 := fun h0 => by
        have : u' = 1 := (sub_eq_zero.mp h0).symm
        rw [this, norm_one] at hu'1; exact lt_irrefl 1 hu'1
      set ζw : ℂ := (ξ z + u' * star (ξ z)) / (1 - u')
      have hζw_re : 0 < ζw.re := by
        dsimp [ζw]
        rw [Complex.div_re]
        have hpos_den : 0 < Complex.normSq (1 - u') := Complex.normSq_pos.mpr h1mu'
        have hnum : ((ξ z + u' * (starRingEnd ℂ) (ξ z)).re * (1 - u').re + (ξ z + u' * (starRingEnd ℂ) (ξ z)).im * (1 - u').im) =
            (ξ z).re * (1 - ‖u'‖ ^ 2) := by
          rw [← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
            Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
            Complex.conj_re, Complex.conj_im]
          ring
        rw [← add_div, hnum]
        exact div_pos (mul_pos hξz_re (by nlinarith [norm_nonneg u'])) hpos_den
      obtain ⟨w, hw, hξw⟩ := hξ_bij.surjOn hζw_re
      refine ⟨w, hw, ?_⟩
      dsimp [φs]
      rw [hξw]
      have hrot_ne : rot ≠ 0 := norm_pos_iff.mp (by rw [hrot_norm]; exact zero_lt_one)
      have hden_ne : ζw + (starRingEnd ℂ) (ξ z) ≠ 0 := fun h0 => by
        have := congr_arg Complex.re h0; simp at this; linarith
      have hnum_eq : ζw - ξ z = u' * (ξ z + (starRingEnd ℂ) (ξ z)) / (1 - u') := by
        dsimp [ζw]; field_simp [h1mu']; ring
      have hden_eq : ζw + (starRingEnd ℂ) (ξ z) = (ξ z + (starRingEnd ℂ) (ξ z)) / (1 - u') := by
        dsimp [ζw]; field_simp [h1mu']; ring
      have hre_ne : ξ z + (starRingEnd ℂ) (ξ z) ≠ 0 := fun h0 => by
        have := congr_arg Complex.re h0; simp at this; linarith
      rw [hnum_eq, hden_eq]
      dsimp [u']
      have hrot_sub_ne : rot - u ≠ 0 := fun h0 => by
        have h1 : rot = u := sub_eq_zero.mp h0
        have h2 : ‖rot‖ = ‖u‖ := congr_arg norm h1
        rw [hrot_norm] at h2; linarith
      field_simp [h1mu', hre_ne, hrot_ne, hrot_sub_ne]
  have hφs_z : φs z = 0 := by simp [φs]
  have hφs'_z : deriv φs z = (((‖deriv ξ z‖ / (2 * (ξ z).re) : ℝ)) : ℂ) := by
    have h1 : HasDerivAt (fun w => ξ w - ξ z) (deriv ξ z) z :=
      (hξ_diff.differentiableAt (hUs_open.mem_nhds hz)).hasDerivAt.sub_const (ξ z)
    have h2 : HasDerivAt (fun w => ξ w + star (ξ z)) (deriv ξ z) z :=
      (hξ_diff.differentiableAt (hUs_open.mem_nhds hz)).hasDerivAt.add_const (star (ξ z))
    have hden_eq : ξ z + star (ξ z) = ((2 * (ξ z).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp; ring
    have hden_ne : ξ z + star (ξ z) ≠ 0 := by
      rw [hden_eq]; exact_mod_cast (by linarith : (2 * (ξ z).re : ℝ) ≠ 0)
    have hq : HasDerivAt φs
        (rot * ((deriv ξ z * (ξ z + star (ξ z)) - (ξ z - ξ z) * deriv ξ z) / (ξ z + star (ξ z)) ^ 2)) z :=
      (h1.div h2 hden_ne).const_mul rot
    rw [hq.deriv, sub_self, zero_mul, sub_zero]
    dsimp [rot]
    simp only [Complex.star_def] at hden_eq ⊢
    rw [hden_eq]
    have hcs : (starRingEnd ℂ) (deriv ξ z) * deriv ξ z = ((‖deriv ξ z‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm]; have h := Complex.mul_conj (deriv ξ z); rw [Complex.normSq_eq_norm_sq] at h; exact h
    have hne1 : ((‖deriv ξ z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hξ'_z
    have hne2 : ((2 * (ξ z).re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (2 * (ξ z).re : ℝ) ≠ 0)
    calc
      (starRingEnd ℂ) (deriv ξ z) / ((‖deriv ξ z‖ : ℝ) : ℂ) * (deriv ξ z * ((2 * (ξ z).re : ℝ) : ℂ) / ((2 * (ξ z).re : ℝ) : ℂ) ^ 2)
          = ((starRingEnd ℂ) (deriv ξ z) * deriv ξ z) / (((‖deriv ξ z‖ : ℝ) : ℂ) * ((2 * (ξ z).re : ℝ) : ℂ)) := by
              field_simp [hne1, hne2]
      _ = ((‖deriv ξ z‖ ^ 2 : ℝ) : ℂ) / (((‖deriv ξ z‖ : ℝ) : ℂ) * ((2 * (ξ z).re : ℝ) : ℂ)) := by rw [hcs]
      _ = (((‖deriv ξ z‖ / (2 * (ξ z).re) : ℝ)) : ℂ) := by
            push_cast; field_simp [hne1, hne2]
  -- Define `gs(u) := -Real.log ‖φs (wr (s * ρ) u)‖` on `closedBall 0 η ∩ {Re u ≥ 0}` (0 on `Re u = 0`)
  let gs : ℂ → ℝ := fun u => if 0 < u.re then -Real.log ‖φs (wr (s * ρ) u)‖ else 0
  have hgs_semi :
      4 * (ξ z).re = (2 / (Real.pi * η)) *
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
          Real.cos θ * gs ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :=
    cor_2_2_gs_semicircle_identity hv hs_pos hUs_comp hUs_open hUs_sub hξ_diff hξ_bij hξ_asymp
      hz hz_ne0 hδ₀ hloc_diff hloc0 hloc_inv hloc_Us hloc_cont0 hloc_away_z
      hη_pos hη_lt hr₀_lt harg_small hrot_norm hφs_norm_lt1 hφs_diff hφs_bij hφs_z
  -- Now for every regular level `r ∈ [r₀, s ρ)`, construct `U^{(r)}`, `φ_r`, `Ω_r*`, `ψ_r`,
  -- apply `mixed_grunsky_inequality` at `a_t = wr r t` and `a'_t = wr r (-t)`, and take `t ↓ 0`!
  -- Regular levels: `r ∈ (r₀, s ρ)` avoiding the finite set of critical values `{‖P c - s v‖ | P' c = 0}`
  have hcrit_fin : (criticalPoints P).Finite := by
    rw [criticalPoints_eq_coe_finset hd hP.1]; exact Finset.finite_toSet _
  set bad_r : Set ℝ := (fun c : ℂ => ‖P.eval c - (s : ℂ) * v‖) '' criticalPoints P
  have hbad_fin : bad_r.Finite := hcrit_fin.image _
  -- Because `bad_r` is finite, there exists `r_reg ∈ [r₀, s ρ)` with NO bad levels in `(r_reg, s ρ)`!
  have hex_rreg : ∃ r_reg : ℝ, r₀ ≤ r_reg ∧ r_reg < s * ρ ∧
      ∀ r : ℝ, r_reg < r → r < s * ρ → ∀ c : ℂ, P.derivative.eval c = 0 → ‖P.eval c - (s : ℂ) * v‖ ≠ r := by
    set below : Finset ℝ := hbad_fin.toFinset.filter (fun x => x < s * ρ)
    by_cases hne : below.Nonempty
    · obtain ⟨rmax, hrmax_mem, hrmax_max⟩ := below.exists_max_image id hne
      have hrmax_lt : rmax < s * ρ := (Finset.mem_filter.mp hrmax_mem).2
      refine ⟨max r₀ rmax, le_max_left _ _, max_lt hr₀_lt hrmax_lt, ?_⟩
      intro r hr1 hr2 c hc heq
      have hmem : ‖P.eval c - (s : ℂ) * v‖ ∈ below :=
        Finset.mem_filter.mpr ⟨hbad_fin.mem_toFinset.mpr ⟨c, hc, rfl⟩, by rw [heq]; exact hr2⟩
      have hle := hrmax_max _ hmem
      dsimp only [id] at hle
      linarith [le_max_right r₀ rmax, heq]
    · refine ⟨r₀, le_rfl, hr₀_lt, ?_⟩
      intro r _ hr2 c hc heq
      exact hne ⟨‖P.eval c - (s : ℂ) * v‖,
        Finset.mem_filter.mpr ⟨hbad_fin.mem_toFinset.mpr ⟨c, hc, rfl⟩, by rw [heq]; exact hr2⟩⟩
  obtain ⟨r_reg, hr_reg_ge, hr_reg_lt, hreg_all⟩ := hex_rreg
  -- For EVERY `r ∈ (r_reg, s ρ)`, define `Ur r` = component of `{‖P - s v‖ < r}` containing `z`
  let Ur : ℝ → Set ℂ := fun r => connectedComponentIn {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} z
  have hUr_props : ∀ r : ℝ, r_reg < r → r < s * ρ →
      IsOpen (Ur r) ∧ IsConnected (Ur r) ∧ Ur r ⊆ Us ∧
      z ∈ Ur r ∧ (∀ b ∈ frontier (Ur r), ‖P.eval b - (s : ℂ) * v‖ = r) ∧
      HasNoHoles (Ur r) := by
    intro r hr1 hr2
    have hPz_lt : ‖P.eval z - (s : ℂ) * v‖ < r := by
      have hz_in := hz_in_Ur r (lt_of_le_of_lt (le_max_left _ _) (lt_of_le_of_lt hr_reg_ge hr1)) hr2
      exact connectedComponentIn_subset {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} _ hz_in
    have hS_open : IsOpen {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ < r} :=
      isOpen_lt (continuous_norm.comp (P.continuous.sub continuous_const)) continuous_const
    have hopen : IsOpen (Ur r) := hS_open.connectedComponentIn
    have hconn : IsConnected (Ur r) := ⟨⟨z, mem_connectedComponentIn hPz_lt⟩, isPreconnected_connectedComponentIn⟩
    have hsub_Us : Ur r ⊆ Us := by
      rcases hUs_comp with ⟨p₀, _, hUs_eq⟩
      rw [hUs_eq] at hz ⊢
      rw [connectedComponentIn_eq hz]
      exact hconn.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hPz_lt)
        (fun w hw => lt_trans (show ‖P.eval w - (s : ℂ) * v‖ < r from connectedComponentIn_subset _ z hw) hr2)
    have hfront : ∀ b ∈ frontier (Ur r), ‖P.eval b - (s : ℂ) * v‖ = r := by
      intro b hb
      have hle : ‖P.eval b - (s : ℂ) * v‖ ≤ r := by
        have hcl : closure (Ur r) ⊆ {w : ℂ | ‖P.eval w - (s : ℂ) * v‖ ≤ r} :=
          closure_minimal (fun w hw => le_of_lt (show ‖P.eval w - (s : ℂ) * v‖ < r from connectedComponentIn_subset _ z hw))
            (isClosed_le (continuous_norm.comp (P.continuous.sub continuous_const)) continuous_const)
        exact hcl hb.1
      rcases lt_or_eq_of_le hle with hlt | heq
      · exfalso
        -- If `‖P b - s v‖ < r`, then a small ball around `b` lies in `{‖P - s v‖ < r}` and meets `Ur r`, so `b ∈ Ur r`!
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS_open b hlt
        obtain ⟨y, hyU, hy_dist⟩ := Metric.mem_closure_iff.mp hb.1 ε hε
        have hy_ball : y ∈ Metric.ball b ε := Metric.mem_ball.mpr (by rwa [dist_comm])
        have hu_conn := hconn.isPreconnected.union y hyU hy_ball (convex_ball b ε).isPreconnected
        have hbU : b ∈ Ur r :=
          hu_conn.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hPz_lt))
            (union_subset (connectedComponentIn_subset _ z) hball) (Or.inr (Metric.mem_ball_self hε))
        exact hb.2 (by rwa [hopen.interior_eq])
      · exact heq
    have hnh : HasNoHoles (Ur r) :=
      hasNoHoles_polySublevel_component P ((s : ℂ) * v) r (by rw [hP.1]; omega) hPz_lt
    exact ⟨hopen, hconn, hsub_Us, mem_connectedComponentIn hPz_lt, hfront, hnh⟩
  have hex_maps : ∀ r : ℝ, r_reg < r → r < s * ρ →
      ∃ (φr ψr_in : ℂ → ℂ),
        DifferentiableOn ℂ φr (Ur r) ∧ DifferentiableOn ℂ ψr_in (Metric.ball 0 1) ∧
        BijOn φr (Ur r) (Metric.ball 0 1) ∧ BijOn ψr_in (Metric.ball 0 1) (Ur r) ∧
        (∀ w ∈ Ur r, ψr_in (φr w) = w) ∧ (∀ w ∈ Metric.ball (0 : ℂ) 1, φr (ψr_in w) = w) ∧
        φr z = 0 ∧ 0 < (deriv φr z).re ∧ (deriv φr z).im = 0 ∧
        (∀ w ∈ Ur r, ‖φs w‖ ≤ ‖φr w‖) ∧
        (2 / (Real.pi * η) *
          ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            Real.cos θ * (-Real.log ‖φr (wr r ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖)) / (2 * (d : ℝ)) ≤
          (r / (‖P.derivative.eval (wr r 0)‖ * ‖wr r 0 - z‖)) ^ 2 := fun r hr1 hr2 => by
    obtain ⟨hUr_open, hUr_conn, hUr_sub_Us, hz_Ur, hUr_front, hUr_nh⟩ := hUr_props r hr1 hr2
    exact cor_2_2_regular_level_bound hd hP hv hs_pos hz_ne0 hδ₀ hloc_diff hloc0 hloc_inv hloc_away_z
      hr_z_pos hr_z_gap hz_in_Ur hη_pos hη_lt hr₀_pos hr₀_lt harg_small (le_max_left _ _)
      hφs_norm_lt1 hφs_diff hφs_z hr_reg_ge hr1 hr2 hreg_all hUr_open hUr_conn hUr_sub_Us hz_Ur hUr_front hUr_nh
  -- Pick a sequence `r_n ↑ s * ρ` in `(r_reg, s * ρ)` and apply Montel + Hurwitz + Schwarz equality + Dominated Convergence!
  let rn : ℕ → ℝ := fun n => s * ρ - (s * ρ - r_reg) / ((n : ℝ) + 2)
  have hrn_in : ∀ n : ℕ, r_reg < rn n ∧ rn n < s * ρ := fun n => by
    have hdiff : 0 < s * ρ - r_reg := sub_pos.mpr hr_reg_lt
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlt : (s * ρ - r_reg) / ((n : ℝ) + 2) < s * ρ - r_reg := (div_lt_self hdiff hden)
    dsimp [rn]; constructor <;> linarith [div_pos hdiff (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have hrn_mono : Monotone rn := fun m n hmn => by
    dsimp [rn]
    have hdiff : 0 < s * ρ - r_reg := sub_pos.mpr hr_reg_lt
    have hle : (s * ρ - r_reg) / ((n : ℝ) + 2) ≤ (s * ρ - r_reg) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left (le_of_lt hdiff) (by positivity) (by linarith [show (m : ℝ) ≤ (n : ℝ) by exact_mod_cast hmn])
    linarith
  have hrn_lim : Tendsto rn atTop (𝓝 (s * ρ)) := by
    have h0 : Tendsto (fun n : ℕ => (s * ρ - r_reg) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      have h2 := h1.const_mul (s * ρ - r_reg)
      simpa [mul_zero] using h2.congr (fun n => by push_cast; ring)
    simpa [rn, sub_zero] using tendsto_const_nhds.sub h0
  choose φn ψn hφn_diff hψn_diff hφn_bij hψn_bij hleft_n hright_n hφn_z hφn'_re hφn'_im hdom_n hineq_n using
    fun n => hex_maps (rn n) (hrn_in n).1 (hrn_in n).2
  -- Step 5: Quantitative Harnack-Schwarz convergence `φn n (wr (rn n) u) → φs (wr (s ρ) u)` + Dominated Convergence!
  -- Define `fn n := φs ∘ ψn n : 𝔻 → 𝔻` (`fn n 0 = 0`, `deriv (fn n) 0 ∈ (0, 1]`).
  let fn : ℕ → ℂ → ℂ := fun n w => φs (ψn n w)
  have hfn_diff : ∀ n : ℕ, DifferentiableOn ℂ (fn n) (Metric.ball 0 1) := fun n =>
    hφs_diff.comp (hψn_diff n) (fun w hw => (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).2.2.1 ((hψn_bij n).mapsTo hw))
  have hfn_maps : ∀ n : ℕ, MapsTo (fn n) (Metric.ball 0 1) (Metric.closedBall 0 1) := fun n w hw =>
    Metric.ball_subset_closedBall (by
      rw [Metric.mem_ball, dist_zero_right]
      exact hφs_norm_lt1 _ ((hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).2.2.1 ((hψn_bij n).mapsTo hw)))
  have hfn0 : ∀ n : ℕ, fn n 0 = 0 := fun n => by
    calc fn n 0 = φs (ψn n (φn n z)) := by dsimp [fn]; rw [hφn_z n]
      _ = φs z := by rw [hleft_n n z (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).2.2.2.1]
      _ = 0 := hφs_z
  -- Every compact subset `K ⊆ Us` is contained in `Ur (rn n)` for all large `n`!
  have hexhaust : ∀ K : Set ℂ, IsCompact K → K ⊆ Us → ∃ N : ℕ, ∀ n ≥ N, K ⊆ Ur (rn n) := by
    intro K hK hK_sub
    have hUr_open_n : ∀ n : ℕ, IsOpen (Ur (rn n)) := fun n => (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).1
    have hUr_mono : ∀ m n : ℕ, m ≤ n → Ur (rn m) ⊆ Ur (rn n) := by
      intro m n hmn
      have hm := hUr_props (rn m) (hrn_in m).1 (hrn_in m).2
      have hrm_le : rn m ≤ rn n := hrn_mono hmn
      exact hm.2.1.isPreconnected.subset_connectedComponentIn hm.2.2.2.1
        (fun w hw => lt_of_lt_of_le (show ‖P.eval w - (s : ℂ) * v‖ < rn m from connectedComponentIn_subset _ z hw) hrm_le)
    have hcov : K ⊆ ⋃ n : ℕ, Ur (rn n) := by
      intro w hw
      have hw_Us : w ∈ Us := hK_sub hw
      have hUs_pconn : IsPathConnected Us := hUs_open.isConnected_iff_isPathConnected.mp hUs_conn
      obtain ⟨γ, hγ⟩ := hUs_pconn.joinedIn z hz w hw_Us
      have hcomp_img : IsCompact ((fun x => ‖P.eval x - (s : ℂ) * v‖) '' Set.range γ) :=
        (isCompact_range γ.continuous).image (continuous_norm.comp (P.continuous.sub continuous_const))
      obtain ⟨rm, ⟨_, ⟨t_m, rfl⟩, hrm_eq⟩, hrm_max⟩ :=
        hcomp_img.exists_isMaxOn ⟨_, ⟨z, ⟨0, γ.source⟩, rfl⟩⟩ continuousOn_id
      have hrm_lt : rm < s * ρ := by rw [← hrm_eq]; exact hUs_sub (hγ t_m)
      obtain ⟨n, hn⟩ := (hrn_lim.eventually (Ioi_mem_nhds hrm_lt)).exists
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
        (by
          rintro _ ⟨u, rfl⟩
          exact lt_of_le_of_lt (hrm_max ⟨_, ⟨u, rfl⟩, rfl⟩) hn)
        ⟨1, γ.target⟩
    obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun n => Ur (rn n)) hUr_open_n hcov
    set N : ℕ := F.sup id
    refine ⟨N, fun n hn w hw => ?_⟩
    rcases Set.mem_iUnion₂.mp (hF_cov hw) with ⟨m, hmF, hwm⟩
    exact hUr_mono m n (le_trans (Finset.le_sup (f := id) hmF) hn) hwm
  -- Prove `(deriv (fn n) 0).re → 1` as `n → ∞`!
  have hfn'_real : ∀ n : ℕ, (deriv (fn n) 0).im = 0 ∧ 0 < (deriv (fn n) 0).re ∧ (deriv (fn n) 0).re ≤ 1 := by
    intro n
    have hz_Ur := (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).2.2.2.1
    have hUr_open := (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).1
    have hψ0 : ψn n 0 = z := by
      calc ψn n 0 = ψn n (φn n z) := by rw [hφn_z n]
        _ = z := hleft_n n z hz_Ur
    have hmul_inv : deriv (φn n) z * deriv (ψn n) 0 = 1 := by
      have h1 : HasDerivAt (fun u => φn n (ψn n u)) (deriv (φn n) z * deriv (ψn n) 0) 0 := by
        have hf : HasDerivAt (φn n) (deriv (φn n) z) (ψn n 0) := by
          rw [hψ0]; exact (hφn_diff n |>.differentiableAt (hUr_open.mem_nhds hz_Ur)).hasDerivAt
        have hg : HasDerivAt (ψn n) (deriv (ψn n) 0) 0 :=
          (hψn_diff n |>.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
        exact hf.comp 0 hg
      have h2 : HasDerivAt (fun u => φn n (ψn n u)) 1 0 :=
        (hasDerivAt_id 0).congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) (hright_n n))
      exact h1.unique h2
    have hchain : deriv (fn n) 0 = deriv φs z * deriv (ψn n) 0 := by
      have h1 : HasDerivAt (fn n) (deriv φs z * deriv (ψn n) 0) 0 := by
        have hf : HasDerivAt φs (deriv φs z) (ψn n 0) := by
          rw [hψ0]; exact (hφs_diff.differentiableAt (hUs_open.mem_nhds hz)).hasDerivAt
        have hg : HasDerivAt (ψn n) (deriv (ψn n) 0) 0 :=
          (hψn_diff n |>.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).hasDerivAt
        exact hf.comp 0 hg
      exact h1.deriv
    have hφn'_eq : deriv (φn n) z = (((deriv (φn n) z).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hφn'_im n]
    have hψ'_eq : deriv (ψn n) 0 = ((((deriv (φn n) z).re)⁻¹ : ℝ) : ℂ) := by
      rw [hφn'_eq] at hmul_inv
      have hne : (((deriv (φn n) z).re : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (hφn'_re n)
      have := eq_inv_of_mul_eq_one_right hmul_inv
      simpa [Complex.ofReal_inv] using this
    have hfn'_val : deriv (fn n) 0 = (((‖deriv ξ z‖ / (2 * (ξ z).re) * ((deriv (φn n) z).re)⁻¹ : ℝ)) : ℂ) := by
      rw [hchain, hφs'_z, hψ'_eq, ← Complex.ofReal_mul]
    have hnorm_le1 : ‖deriv (fn n) 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball (hfn_diff n) (by simpa [hfn0 n] using hfn_maps n) zero_lt_one
    rw [hfn'_val] at hnorm_le1 ⊢
    have hpos : 0 < ‖deriv ξ z‖ / (2 * (ξ z).re) * ((deriv (φn n) z).re)⁻¹ :=
      mul_pos (div_pos (norm_pos_iff.mpr hξ'_z) (by linarith)) (inv_pos.mpr (hφn'_re n))
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos)] at hnorm_le1
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · rwa [Complex.ofReal_re]
    · rwa [Complex.ofReal_re]
  have hfn'_lim : Tendsto (fun n => (deriv (fn n) 0).re) atTop (𝓝 1) :=
    cor_2_2_fn_deriv_tendsto_one hz hUs_open hφs_diff hφs_bij hφs_z hφn_diff hφn_bij hleft_n hφn_z
      hexhaust hfn_diff hfn'_real
  have hfn_quant : ∀ (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1),
      ‖fn n w - w‖ ^ 2 ≤ 2 * ((1 + ‖w‖) / (1 - ‖w‖)) * (1 - (deriv (fn n) 0).re) :=
    fun n _ hw => cor_2_2_harnack_schwarz_quant (hfn_diff n) (hfn_maps n) (hfn0 n) hw
  -- Apply Dominated Convergence to the semicircle integral in `hineq_n` as `n → ∞`!
  -- Dominating constant: for ALL `n` and ALL `θ ∈ (-π/2, π/2)`, `0 ≤ -log ‖φn n (wr (rn n) (η e^{iθ}))‖ ≤ -log ‖φs (wr (rn n) (η e^{iθ}))‖ ≤ C_dom`!
  have hdom_const : ∃ C_dom : ℝ, 0 ≤ C_dom ∧ ∀ n : ℕ, ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      0 ≤ -Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ∧
      -Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≤ C_dom ∧
      wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ∈ Ur (rn n) ∧
      ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ ≠ 0 := by
    -- `wr r u` for `r ∈ [r₀, s ρ]` and `u ∈ closedBall 0 η` stays in `closedBall 0 (‖z‖ / 2)`,
    -- so on compact `K_arc := {w ∈ closedBall 0 (‖z‖/2) | w ∈ Us}`, wait: `φs` is continuous on `Us` and `φs w = 0 ↔ w = z`,
    -- and `‖φs w‖ ≥ c₀ > 0` for all `w ∈ Us ∩ closedBall 0 (‖z‖ / 2)`!
    -- Even cleaner: `‖φs w‖ = ‖(ξ w - ξ z)/(ξ w + star(ξ z))‖`, and `φsinv '' ball 0 c₀ ⊂ ball z (‖z‖/2)` for small `c₀ > 0`!
    have hinv_s := differentiableOn_invFunOn_of_bijOn hUs_open Metric.isOpen_ball hφs_diff hφs_bij
    set φsinv := Function.invFunOn φs Us
    have hφsinv0 : φsinv 0 = z := by
      calc φsinv 0 = φsinv (φs z) := by rw [hφs_z]
        _ = z := hinv_s.2.1 z hz
    have hc_inv0 : ContinuousAt φsinv 0 :=
      (hinv_s.1.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).continuousAt
    obtain ⟨c₁, hc₁_pos, hc₁_ball⟩ := Metric.continuousAt_iff.mp hc_inv0 (‖z‖ / 2) (half_pos (norm_pos_iff.mpr hz_ne0))
    set c₀ : ℝ := min c₁ (1 / 2)
    have hc₀_pos : 0 < c₀ := lt_min hc₁_pos (by norm_num)
    have hc₀_lt1 : c₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨-Real.log c₀, by linarith [Real.log_neg hc₀_pos hc₀_lt1], fun n θ hθ => ?_⟩
    set u := (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hu_cb : u ∈ Metric.closedBall (0 : ℂ) η := by
      rw [Metric.mem_closedBall, dist_zero_right]; dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hη_pos),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hu_re : 0 < u.re := by
      dsimp [u]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero]
      exact mul_pos hη_pos (Real.cos_pos_of_mem_Ioo hθ)
    have hwr_Ur : wr (rn n) u ∈ Ur (rn n) :=
      cor_2_2_wr_r_in_Ur hv hs_pos hloc_diff hloc_inv hr_z_pos hr_z_gap hz_in_Ur hη_pos hη_lt hr₀_pos
        (le_max_left _ _) hr_reg_ge (hrn_in n).1 (hrn_in n).2 harg_small u ⟨hu_cb, hu_re⟩
    have hφs_ge : c₀ ≤ ‖φs (wr (rn n) u)‖ := by
      by_contra hlt; push Not at hlt
      have hlt1 : dist (φs (wr (rn n) u)) 0 < c₁ := by
        rw [dist_zero_right]; exact lt_of_lt_of_le hlt (min_le_left _ _)
      have hnear := hc₁_ball hlt1
      have hwr_Us : wr (rn n) u ∈ Us := (hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).2.2.1 hwr_Ur
      rw [hinv_s.2.1 _ hwr_Us, hφsinv0, dist_eq_norm] at hnear
      have hmem := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _)
        (harg_small (rn n) u (le_trans hr_reg_ge (le_of_lt (hrn_in n).1)) (le_of_lt (hrn_in n).2) hu_cb))
      have hnear0 := hloc_away_z hmem
      rw [dist_eq_norm, hloc0, sub_zero] at hnear0
      change ‖wr (rn n) u‖ < ‖z‖ / 2 at hnear0
      have htri : ‖z‖ ≤ ‖wr (rn n) u - z‖ + ‖wr (rn n) u‖ := by
        calc ‖z‖ = ‖wr (rn n) u - (wr (rn n) u - z)‖ := by ring_nf
          _ ≤ ‖wr (rn n) u‖ + ‖wr (rn n) u - z‖ := norm_sub_le _ _
          _ = ‖wr (rn n) u - z‖ + ‖wr (rn n) u‖ := add_comm _ _
      linarith
    have hφn_ge : c₀ ≤ ‖φn n (wr (rn n) u)‖ := le_trans hφs_ge (hdom_n n _ hwr_Ur)
    have hφn_lt1 : ‖φn n (wr (rn n) u)‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using (hφn_bij n).mapsTo hwr_Ur
    exact ⟨by linarith [Real.log_neg (lt_of_lt_of_le hc₀_pos hφn_ge) hφn_lt1],
      by linarith [Real.log_le_log hc₀_pos hφn_ge],
      hwr_Ur,
      ne_of_gt (lt_of_lt_of_le hc₀_pos hφn_ge)⟩
  have hptwise_lim : ∀ θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      Tendsto (fun n => Real.cos θ * (-Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖))
        atTop (𝓝 (Real.cos θ * gs ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) :=
    fun _ hθ => cor_2_2_ptwise_lim hv hs_pos hUs_comp hUs_open hz hz_ne0 hloc_diff hloc0 hloc_inv hloc_Us
      hloc_away_z hη_pos hη_lt hr₀_lt harg_small hφs_diff hφs_bij hφs_z hrn_in hrn_mono hrn_lim
      hUr_props hφn_diff hψn_diff hφn_bij hψn_bij hleft_n hφn_z hexhaust hfn'_real hfn'_lim hfn_quant hθ
  -- Dominated Convergence on `[-π/2, π/2]` gives LHS → `4 Re(ξ z) / (2 d) = 2 Re(ξ z) / d`!
  obtain ⟨C_dom, hC_dom_nn, hC_dom⟩ := hdom_const
  have hlhs_lim :
      Tendsto (fun n => (2 / (Real.pi * η) *
          ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            Real.cos θ * (-Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖)) / (2 * (d : ℝ)))
        atTop (𝓝 (2 * (ξ z).re / (d : ℝ))) := by
    have hint_lim :
        Tendsto (fun n => ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            Real.cos θ * (-Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖))
          atTop
          (𝓝 (∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
            Real.cos θ * gs ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ => C_dom) ?_ ?_ intervalIntegrable_const ?_
      · refine Filter.Eventually.of_forall (fun n => ?_)
        -- Continuous on `(-π/2, π/2)` (hence a.e. strongly measurable on `uIoc (-π/2) (π/2)`)
        have hcont_ae : ContinuousOn
            (fun θ : ℝ => Real.cos θ * (-Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖))
            (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
          intro θ hθ
          have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
          set u := (η : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
          have hu_cb : u ∈ Metric.closedBall (0 : ℂ) η := by
            rw [Metric.mem_closedBall, dist_zero_right]; dsimp [u]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hη_pos),
              Complex.norm_exp_ofReal_mul_I, mul_one]
          have harg_b := Metric.ball_subset_ball (min_le_left _ _)
            (harg_small (rn n) u (le_trans hr_reg_ge (le_of_lt (hrn_in n).1)) (le_of_lt (hrn_in n).2) hu_cb)
          have hφn_ne : ‖φn n (wr (rn n) u)‖ ≠ 0 := (hC_dom n θ hθ).2.2.2
          have hM_c : ContinuousAt M u := by
            dsimp [M]; refine continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div
              (continuousAt_const.add continuousAt_id) (by
                intro h0; have := congr_arg Complex.re h0
                have hre : 0 < u.re := by
                  dsimp [u]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
                    zero_mul, sub_zero]
                  exact mul_pos hη_pos hcos_pos
                simp at this; linarith))
          have harg_c : ContinuousAt (fun w => (s : ℂ) * v + (rn n : ℂ) * M w) u :=
            continuousAt_const.add (continuousAt_const.mul hM_c)
          have hwr_c : ContinuousAt (wr (rn n)) u :=
            ContinuousAt.comp (g := loc) (f := fun w => (s : ℂ) * v + (rn n : ℂ) * M w)
              (hloc_diff.differentiableAt (Metric.isOpen_ball.mem_nhds harg_b)).continuousAt harg_c
          have hφn_c : ContinuousAt (φn n) (wr (rn n) u) :=
            ((hφn_diff n).differentiableAt
              ((hUr_props (rn n) (hrn_in n).1 (hrn_in n).2).1.mem_nhds (hC_dom n θ hθ).2.2.1)).continuousAt
          have hu_c : Continuous (fun φ : ℝ => (η : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by fun_prop
          have hcomp_c : ContinuousAt (fun φ : ℝ => φn n (wr (rn n) ((η : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) θ :=
            ContinuousAt.comp (g := fun w => φn n (wr (rn n) w)) (f := fun φ : ℝ => (η : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
              (hφn_c.comp hwr_c) hu_c.continuousAt
          have hlog_c : ContinuousAt (fun φ : ℝ => Real.log ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))‖) θ :=
            ContinuousAt.comp (g := Real.log)
              (f := fun φ : ℝ => ‖φn n (wr (rn n) ((η : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))‖)
              (Real.continuousAt_log hφn_ne) hcomp_c.norm
          exact (Real.continuous_cos.continuousAt.mul hlog_c.neg).continuousWithinAt
        have hIoo_ae : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) =ᵐ[volume] Set.uIoc (-(Real.pi / 2)) (Real.pi / 2) := by
          rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
          exact MeasureTheory.Ioo_ae_eq_Ioc
        rw [← MeasureTheory.Measure.restrict_congr_set hIoo_ae]
        exact hcont_ae.aestronglyMeasurable isOpen_Ioo.measurableSet
      · refine Filter.Eventually.of_forall (fun n => ?_)
        have hne_ae : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 :=
          ae_iff.mpr (by simpa using Real.volume_singleton (x := Real.pi / 2))
        have hIoo_ae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2) →
            θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
          filter_upwards [hne_ae] with θ hθ hmem
          exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ⟩
        filter_upwards [hIoo_ae] with θ hθ hmem
        have hIoo := hθ hmem
        have hcos_nn : 0 ≤ Real.cos θ := le_of_lt (Real.cos_pos_of_mem_Ioo hIoo)
        have hcos_le1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
        have hbd := hC_dom n θ hIoo
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcos_nn hbd.1)]
        nlinarith [hC_dom_nn, hbd.2.1]
      · have hne_ae : ∀ᵐ θ ∂volume, θ ≠ Real.pi / 2 :=
          ae_iff.mpr (by simpa using Real.volume_singleton (x := Real.pi / 2))
        have hIoo_ae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-(Real.pi / 2)) (Real.pi / 2) →
            θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          rw [Set.uIoc_of_le (by linarith [Real.pi_pos])]
          filter_upwards [hne_ae] with θ hθ hmem
          exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hθ⟩
        filter_upwards [hIoo_ae] with θ hθ hmem
        exact hptwise_lim θ (hθ hmem)
    have hcomb := (hint_lim.const_mul (2 / (Real.pi * η))).div_const (2 * (d : ℝ))
    rw [← hgs_semi] at hcomb
    have hval : 4 * (ξ z).re / (2 * (d : ℝ)) = 2 * (ξ z).re / (d : ℝ) := by ring
    rwa [hval] at hcomb
  -- RHS converges to `(s * ρ / (1 * ‖z‖)) ^ 2 = s ^ 2 * ρ ^ 2 / ‖z‖ ^ 2`!
  have hrhs_lim :
      Tendsto (fun n => (rn n / (‖P.derivative.eval (wr (rn n) 0)‖ * ‖wr (rn n) 0 - z‖)) ^ 2)
        atTop (𝓝 ((s * ρ / ‖z‖) ^ 2)) := by
    have hwr0_lim : Tendsto (fun n => wr (rn n) 0) atTop (𝓝 0) := by
      have harg_lim : Tendsto (fun n => (s : ℂ) * v + (rn n : ℂ) * M 0) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (s : ℂ) * v + (rn n : ℂ) * M 0) atTop (𝓝 ((s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M 0)) :=
          tendsto_const_nhds.add (((Complex.continuous_ofReal.tendsto (s * ρ)).comp hrn_lim).mul tendsto_const_nhds)
        have hlim0 : (s : ℂ) * v + ((s * ρ : ℝ) : ℂ) * M 0 = 0 := by rw [hM0, hsv_add]
        rwa [hlim0] at h1
      have h2 := hloc_cont0.tendsto.comp harg_lim
      rw [hloc0] at h2
      exact h2
    have hP'_lim : Tendsto (fun n => ‖P.derivative.eval (wr (rn n) 0)‖) atTop (𝓝 1) := by
      have h1 := (P.derivative.continuous.norm.tendsto 0).comp hwr0_lim
      rw [hP.2.2, norm_one] at h1
      exact h1
    have hdist_lim : Tendsto (fun n => ‖wr (rn n) 0 - z‖) atTop (𝓝 ‖z‖) := by
      have h1 := (hwr0_lim.sub (tendsto_const_nhds (x := z))).norm
      rwa [zero_sub, norm_neg] at h1
    have hden_lim := hP'_lim.mul hdist_lim
    rw [one_mul] at hden_lim
    exact (hrn_lim.div hden_lim (norm_ne_zero_iff.mpr hz_ne0)).pow 2
  have hle_final := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.Eventually.of_forall hineq_n)
  rw [div_pow, mul_pow] at hle_final
  have hdiv := div_le_div_of_nonneg_right hle_final (sq_nonneg s)
  have hlhs_eq : 2 * (ξ z).re / (d : ℝ) / s ^ 2 = 2 * (ξ z).re / ((d : ℝ) * s ^ 2) := by rw [div_div]
  have hrhs_eq : s ^ 2 * ρ ^ 2 / ‖z‖ ^ 2 / s ^ 2 = ρ ^ 2 / ‖z‖ ^ 2 := by
    field_simp [ne_of_gt hs_pos, norm_ne_zero_iff.mpr hz_ne0]
  linarith [hdiv, hlhs_eq, hrhs_eq]

end DualSmale.Proofs
end
end

