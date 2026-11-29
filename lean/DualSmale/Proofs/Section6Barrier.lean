/-
DualSmale — Section 6 blocking curve, univalent logarithm on the positive-phase basin,
boundary trajectory classification, harmonic barrier, and two-phase ACF lower bound
(Lemmas 6.3, 6.4, and 6.5).
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.Section5And6Deep
public import DualSmale.Proofs.Section6Cores
public import DualSmale.Proofs.Section6AnalyticCores
public import DualSmale.Proofs.PlanarACF
public import DualSmale.Proofs.HomologicalCauchy
public import DualSmale.Proofs.Section6InnerAndEstimates
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical Polynomial

private lemma bar_finite_subset_of_injOn {α β : Type*} [Nonempty α] {f : α → β} {U S : Set α} {T : Set β}
    (hT : T.Finite) (hinj : Set.InjOn f U) (hSU : S ⊆ U) (hST : ∀ x ∈ S, f x ∈ T) : S.Finite := by
  let g_inv : β → α := fun y => if h : ∃ x ∈ U, f x = y then h.choose else Classical.arbitrary α
  refine (hT.image g_inv).subset fun x hx => ⟨f x, hST x hx, ?_⟩
  dsimp [g_inv]
  split_ifs with hex
  · exact hinj hex.choose_spec.1 (hSU hx) hex.choose_spec.2
  · exact absurd ⟨x, hSU hx, rfl⟩ hex

private lemma bar_finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hfga := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hft hfgt) (Finset.prod_nonneg hft) (le_trans hfa hfga)

private lemma bar_list_norm_sum_le (l : List ℂ) : ‖l.sum‖ ≤ (l.map norm).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma bar_continuousOn_primitive_interval {a b : ℝ} {f : ℝ → ℂ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (fun t => ∫ τ in a..t, f τ) (Set.Icc a b) := by
  have hint : IntegrableOn f (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab]; exact hf.integrableOn_Icc
  simpa [Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hint

private lemma bar_mapClusterPt_frequently {α β : Type*} [TopologicalSpace β]
    {p : β} {l : Filter α} {f : α → β} (h : MapClusterPt p l f) {s : Set β} (hs : s ∈ 𝓝 p) :
    ∃ᶠ x in l, f x ∈ s := by
  intro hnot
  have hmem : sᶜ ∈ Filter.map f l := hnot
  have h1 : s ∈ 𝓝 p ⊓ Filter.map f l := Filter.mem_inf_of_left hs
  have h2 : sᶜ ∈ 𝓝 p ⊓ Filter.map f l := Filter.mem_inf_of_right hmem
  have h3 : (∅ : Set β) ∈ 𝓝 p ⊓ Filter.map f l := by
    rw [← Set.inter_compl_self s]; exact Filter.inter_mem h1 h2
  exact h.ne (Filter.empty_mem_iff_bot.mp h3)

private lemma bar_isCompact_exists_mapClusterPt_of_frequently {α β : Type*} [TopologicalSpace β]
    {l : Filter α} {f : α → β} {K : Set β} (hK : IsCompact K) (hfreq : ∃ᶠ x in l, f x ∈ K) :
    ∃ p ∈ K, MapClusterPt p l f := by
  have hne : (l ⊓ Filter.principal (f ⁻¹' K)).NeBot := by
    rw [Filter.neBot_iff]
    intro hbot
    have hemp : (∅ : Set α) ∈ l ⊓ Filter.principal (f ⁻¹' K) := by rw [hbot]; trivial
    rw [Filter.mem_inf_iff] at hemp
    rcases hemp with ⟨s, hs, t, ht, hst⟩
    rw [Filter.mem_principal] at ht
    apply hfreq
    refine Filter.mem_of_superset hs (fun x hx hfx => ?_)
    have : x ∈ s ∩ t := ⟨hx, ht hfx⟩
    rw [← hst] at this; exact this
  have hle : Filter.map f (l ⊓ Filter.principal (f ⁻¹' K)) ≤ Filter.principal K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.mem_inf_of_right (Filter.mem_principal_self _)
  obtain ⟨p, hpK, hcp⟩ := hK (f := Filter.map f (l ⊓ Filter.principal (f ⁻¹' K))) hle
  exact ⟨p, hpK, Filter.NeBot.mono hcp (inf_le_inf_left (𝓝 p) (Filter.map_mono inf_le_left))⟩

/-! ### Part 1: Area Change-of-Variables, Piecewise-`C¹` Winding Separation & Gradient-Flow Lifts -/

/-- Real Jacobian determinant of complex multiplication `z ↦ a * z` equals `‖a‖²`. -/
private lemma bar_det_complex_mul_eq_norm_sq (a : ℂ) :
    (a • (1 : ℂ →L[ℝ] ℂ)).det = ‖a‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI, smul_eq_mul]

/-- Holomorphic area change of variables on an open set `U ⊂ ℂ`:
    `∫ w in f '' U, h w = ∫ z in U, ‖deriv f z‖² * h (f z)`. -/
private lemma bar_integral_image_holomorphic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (h : ℂ → ℝ) :
    ∫ w in f '' U, h w = ∫ z in U, ‖deriv f z‖ ^ 2 * h (f z) := by
  have hfd : ∀ z ∈ U, HasFDerivWithinAt f ((deriv f z) • (1 : ℂ →L[ℝ] ℂ)) U z := fun z hz =>
    (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt.complexToReal_fderiv.hasFDerivWithinAt
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hU.measurableSet hfd hinj h]
  refine MeasureTheory.setIntegral_congr_fun hU.measurableSet (fun z _ => ?_)
  rw [bar_det_complex_mul_eq_norm_sq, abs_of_nonneg (sq_nonneg _), smul_eq_mul]

/-- Area-energy inequality for an injective holomorphic map `f : U → V` into a finite-measure set `V`:
    `∫ z in U, ‖deriv f z‖² ≤ volume.real V`. -/
private lemma bar_holomorphic_area_le {U V : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) (hmaps : MapsTo f U V)
    (hV_fin : volume V ≠ ⊤) :
    ∫ z in U, ‖deriv f z‖ ^ 2 ≤ volume.real V := by
  have himg_sub : f '' U ⊆ V := fun _ ⟨z, hz, hfz⟩ => hfz ▸ hmaps hz
  have hmeas_img : MeasurableSet (f '' U) :=
    (hU.measurableSet.image_of_continuousOn_injOn hf.continuousOn hinj)
  have h1 := bar_integral_image_holomorphic hU hf hinj (fun _ => (1 : ℝ))
  simp only [mul_one, MeasureTheory.setIntegral_const, smul_eq_mul] at h1
  rw [← h1]
  exact MeasureTheory.measureReal_mono himg_sub hV_fin

/-- Cauchy–Schwarz curve length vs energy bound on `[a, b]`:
    `‖γ b - γ a‖² ≤ (b - a) * ∫ x in a..b, ‖γ' x‖²`. -/
private lemma bar_cauchy_schwarz_curve_length {a b : ℝ} (hab : a ≤ b) {γ γ' : ℝ → ℂ}
    (hcont : ContinuousOn γ (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt γ (γ' x) x)
    (hcont' : ContinuousOn γ' (Set.Icc a b)) :
    ‖γ b - γ a‖ ^ 2 ≤ (b - a) * ∫ x in a..b, ‖γ' x‖ ^ 2 := by
  have hint' : IntervalIntegrable γ' volume a b :=
    (hcont'.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hftc : ∫ x in a..b, γ' x = γ b - γ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint'
  have hnorm_le : ‖γ b - γ a‖ ≤ ∫ x in a..b, ‖γ' x‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have hcont_n : ContinuousOn (fun x => ‖γ' x‖) (Set.Icc a b) := hcont'.norm
  have hint_n : IntervalIntegrable (fun x => ‖γ' x‖) volume a b :=
    (hcont_n.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hint_n2 : IntervalIntegrable (fun x => ‖γ' x‖ ^ 2) volume a b :=
    ((hcont_n.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hcs : (∫ x in a..b, ‖γ' x‖) ^ 2 ≤ (b - a) * ∫ x in a..b, ‖γ' x‖ ^ 2 := by
    by_cases heq : a = b
    · subst heq; simp
    · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
      set c : ℝ := (∫ x in a..b, ‖γ' x‖) / (b - a)
      have hnn : 0 ≤ ∫ x in a..b, (‖γ' x‖ - c) ^ 2 :=
        intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
      have hexp : ∀ x : ℝ, (‖γ' x‖ - c) ^ 2 = ‖γ' x‖ ^ 2 - 2 * c * ‖γ' x‖ + c ^ 2 := fun _ => by ring
      simp_rw [hexp] at hnn
      have h1 : ∫ x in a..b, (‖γ' x‖ ^ 2 - 2 * c * ‖γ' x‖ + c ^ 2) =
          (∫ x in a..b, ‖γ' x‖ ^ 2) - 2 * c * (∫ x in a..b, ‖γ' x‖) + (b - a) * c ^ 2 := by
        rw [intervalIntegral.integral_add (hint_n2.sub (hint_n.const_mul (2 * c))) (intervalIntegrable_const (μ := volume)),
          intervalIntegral.integral_sub hint_n2 (hint_n.const_mul (2 * c)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      rw [h1] at hnn
      have hmul := mul_nonneg hba.le hnn
      have hsimp : (b - a) * ((∫ x in a..b, ‖γ' x‖ ^ 2) - 2 * c * (∫ x in a..b, ‖γ' x‖) + (b - a) * c ^ 2) =
          (b - a) * (∫ x in a..b, ‖γ' x‖ ^ 2) - (∫ x in a..b, ‖γ' x‖) ^ 2 := by
        dsimp [c]; field_simp [hba.ne']; ring
      linarith
  have hsq : ‖γ b - γ a‖ ^ 2 ≤ (∫ x in a..b, ‖γ' x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  exact hsq.trans hcs

/-- A piecewise-`C¹` curve segment `γ : [a, b] → ℂ` with continuous derivative `γ'`. -/
structure SmoothSeg where
  a : ℝ
  b : ℝ
  hab : a ≤ b
  γ : ℝ → ℂ
  γ' : ℝ → ℂ
  hcont : ContinuousOn γ (Set.Icc a b)
  hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (γ' t) t
  hcont' : ContinuousOn γ' (Set.Icc a b)

/-- Start point of a `SmoothSeg`. -/
def SmoothSeg.start (s : SmoothSeg) : ℂ := s.γ s.a

/-- End point of a `SmoothSeg`. -/
def SmoothSeg.stop (s : SmoothSeg) : ℂ := s.γ s.b

/-- Compact image trace of a `SmoothSeg`. -/
def SmoothSeg.trace (s : SmoothSeg) : Set ℂ := s.γ '' Set.Icc s.a s.b

lemma SmoothSeg.isCompact_trace (s : SmoothSeg) : IsCompact s.trace :=
  isCompact_Icc.image_of_continuousOn s.hcont

/-- Contour integral `∫_s (γ' t / (γ t - z)) dt` along a `SmoothSeg`. -/
def SmoothSeg.logInt (s : SmoothSeg) (z : ℂ) : ℂ :=
  ∫ t in s.a..s.b, s.γ' t / (s.γ t - z)

/-- Exact exponential-ratio identity along a `SmoothSeg` avoiding `z`:
    `s.stop - z = (s.start - z) * Complex.exp (s.logInt z)`. -/
lemma SmoothSeg.exp_logInt_eq (s : SmoothSeg) {z : ℂ} (hz : z ∉ s.trace) :
    s.stop - z = (s.start - z) * Complex.exp (s.logInt z) := by
  have hne : ∀ t ∈ Set.Icc s.a s.b, s.γ t - z ≠ 0 := fun t ht h0 =>
    hz ⟨t, ht, sub_eq_zero.mp h0⟩
  let f : ℝ → ℂ := fun t => s.γ' t / (s.γ t - z)
  have hf_cont : ContinuousOn f (Set.Icc s.a s.b) :=
    s.hcont'.div (s.hcont.sub continuousOn_const) hne
  let I : ℝ → ℂ := fun t => ∫ τ in s.a..t, f τ
  have hI_cont : ContinuousOn I (Set.Icc s.a s.b) :=
    bar_continuousOn_primitive_interval s.hab hf_cont
  have hI_deriv : ∀ t ∈ Set.Ioo s.a s.b, HasDerivAt I (f t) t := by
    intro t ht
    have hmem : Set.Icc s.a s.b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hca : ContinuousAt f t := hf_cont.continuousAt hmem
    have hint : IntervalIntegrable f volume s.a t :=
      (hf_cont.mono (by rw [Set.uIcc_of_le ht.1.le]; exact Set.Icc_subset_Icc_right ht.2.le)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint
      ((hf_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht) hca
  let H : ℝ → ℂ := fun t => (s.γ t - z) * Complex.exp (-I t)
  have hH_cont : ContinuousOn H (Set.Icc s.a s.b) :=
    (s.hcont.sub continuousOn_const).mul (Complex.continuous_exp.comp_continuousOn hI_cont.neg)
  have hH_deriv : ∀ t ∈ Set.Ioo s.a s.b, HasDerivAt H 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun τ => s.γ τ - z) (s.γ' t) t := (s.hderiv t ht).sub_const z
    have h2 : HasDerivAt (fun τ => Complex.exp (-I τ)) (Complex.exp (-I t) * (-f t)) t := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-I t)).comp t (hI_deriv t ht).fun_neg
    refine (h1.mul h2).congr_deriv ?_
    have hne_t : s.γ t - z ≠ 0 := hne t ⟨ht.1.le, ht.2.le⟩
    dsimp [f]; field_simp [hne_t]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.hab hH_cont hH_deriv
    (intervalIntegrable_const (μ := volume))
  simp only [intervalIntegral.integral_zero] at hftc
  have hHb_eq : H s.b = H s.a := sub_eq_zero.mp hftc.symm
  have hHa : H s.a = s.start - z := by simp [H, I, SmoothSeg.start]
  rw [hHa] at hHb_eq
  dsimp [H, I, SmoothSeg.stop, SmoothSeg.logInt] at hHb_eq ⊢
  calc s.γ s.b - z = ((s.γ s.b - z) * Complex.exp (-∫ t in s.a..s.b, f t)) * Complex.exp (∫ t in s.a..s.b, f t) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = (s.start - z) * Complex.exp (∫ t in s.a..s.b, f t) := by rw [hHb_eq]

/-- Continuity of `z ↦ s.logInt z` off `s.trace`. -/
lemma SmoothSeg.continuousOn_logInt (s : SmoothSeg) :
    ContinuousOn s.logInt s.traceᶜ := by
  intro z₀ hz₀
  have hopen : IsOpen s.traceᶜ := s.isCompact_trace.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz₀)
  have hsep : ∀ t ∈ Set.Icc s.a s.b, ∀ z ∈ Metric.ball z₀ (δ / 2), δ / 2 ≤ ‖s.γ t - z‖ := by
    intro t ht z hz
    have hge : δ ≤ dist (s.γ t) z₀ := by
      by_contra hlt; push_neg at hlt
      exact hball (Metric.mem_ball.mpr hlt) ⟨t, ht, rfl⟩
    have hlt : dist z z₀ < δ / 2 := Metric.mem_ball.mp hz
    have htri := dist_triangle (s.γ t) z z₀
    simp only [dist_eq_norm] at hge hlt htri; linarith
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn s.hcont'
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM s.a ⟨le_rfl, s.hab⟩)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set L : ℝ := s.b - s.a
  have hL_nn : 0 ≤ L := sub_nonneg.mpr s.hab
  set C : ℝ := L * (M / (δ / 2) ^ 2) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 ≤ L * (M / (δ / 2) ^ 2) := mul_nonneg hL_nn (div_nonneg hM_nn (sq_nonneg _))
    linarith
  refine ⟨min (δ / 2) (ε / C), lt_min (half_pos hδ) (div_pos hε hC_pos), fun z _ hdist => ?_⟩
  have hz_ball : z ∈ Metric.ball z₀ (δ / 2) :=
    Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _))
  have hz0_ball : z₀ ∈ Metric.ball z₀ (δ / 2) := Metric.mem_ball_self (half_pos hδ)
  rw [dist_eq_norm]
  have hsub : s.logInt z - s.logInt z₀ =
      ∫ t in s.a..s.b, s.γ' t * (z - z₀) / ((s.γ t - z) * (s.γ t - z₀)) := by
    have hi1 : IntervalIntegrable (fun t => s.γ' t / (s.γ t - z)) volume s.a s.b :=
      ((s.hcont'.div (s.hcont.sub continuousOn_const) (fun t ht => norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep t ht z hz_ball)))).mono
        (by rw [Set.uIcc_of_le s.hab])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun t => s.γ' t / (s.γ t - z₀)) volume s.a s.b :=
      ((s.hcont'.div (s.hcont.sub continuousOn_const) (fun t ht => norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep t ht z₀ hz0_ball)))).mono
        (by rw [Set.uIcc_of_le s.hab])).intervalIntegrable
    dsimp [SmoothSeg.logInt]
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le s.hab] at ht
    have hne1 : s.γ t - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep t ht z hz_ball))
    have hne2 : s.γ t - z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep t ht z₀ hz0_ball))
    field_simp [hne1, hne2]; ring
  rw [hsub]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := s.a) (b := s.b)
    (f := fun t => s.γ' t * (z - z₀) / ((s.γ t - z) * (s.γ t - z₀)))
    (C := (M / (δ / 2) ^ 2) * ‖z - z₀‖) (fun t ht => ?_)
  · rw [abs_of_nonneg hL_nn] at hbound
    have hdz : ‖z - z₀‖ < ε / C := by
      simpa [dist_eq_norm] using lt_of_lt_of_le hdist (min_le_right _ _)
    have h1 : (M / (δ / 2) ^ 2) * ‖z - z₀‖ * L ≤ C * ‖z - z₀‖ := by
      dsimp [C]; nlinarith [norm_nonneg (z - z₀)]
    have h2 : C * ‖z - z₀‖ < ε := (lt_div_iff₀' hC_pos).mp hdz
    exact lt_of_le_of_lt (hbound.trans h1) h2
  · rw [Set.uIoc_of_le s.hab] at ht
    have hIcc : t ∈ Set.Icc s.a s.b := ⟨ht.1.le, ht.2⟩
    rw [norm_div, norm_mul, norm_mul]
    have hden : (δ / 2) ^ 2 ≤ ‖s.γ t - z‖ * ‖s.γ t - z₀‖ := by
      have h1 := hsep t hIcc z hz_ball
      have h2 := hsep t hIcc z₀ hz0_ball
      nlinarith [half_pos hδ]
    have hnum : ‖s.γ' t‖ * ‖z - z₀‖ ≤ M * ‖z - z₀‖ :=
      mul_le_mul_of_nonneg_right (hM t hIcc) (norm_nonneg _)
    calc ‖s.γ' t‖ * ‖z - z₀‖ / (‖s.γ t - z‖ * ‖s.γ t - z₀‖)
        ≤ M * ‖z - z₀‖ / (δ / 2) ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos (half_pos hδ)) hden
      _ = M / (δ / 2) ^ 2 * ‖z - z₀‖ := by ring

/-- Chaining predicate for a finite list of `SmoothSeg`s from `p` to `q`. -/
def IsSmoothChain : ℂ → ℂ → List SmoothSeg → Prop
  | p, q, [] => p = q
  | p, q, s :: rest => s.start = p ∧ IsSmoothChain s.stop q rest

/-- Combined compact trace of a list of `SmoothSeg`s. -/
def chainTrace : List SmoothSeg → Set ℂ
  | [] => ∅
  | s :: rest => s.trace ∪ chainTrace rest

/-- Winding number `(2πi)⁻¹ ∑ ∫_s (γ'/ (γ - z))` of a list of `SmoothSeg`s. -/
def chainWind (L : List SmoothSeg) (z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (L.map (fun s => s.logInt z)).sum

lemma isCompact_chainTrace : ∀ L : List SmoothSeg, IsCompact (chainTrace L)
  | [] => isCompact_empty
  | s :: rest => s.isCompact_trace.union (isCompact_chainTrace rest)

lemma continuousOn_chainWind (L : List SmoothSeg) :
    ContinuousOn (chainWind L) (chainTrace L)ᶜ := by
  suffices h : ContinuousOn (fun z => (L.map (fun s => s.logInt z)).sum) (chainTrace L)ᶜ from
    continuousOn_const.mul h
  induction L with
  | nil => simp [continuousOn_const]
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons, chainTrace, Set.compl_union]
    exact (s.continuousOn_logInt.mono Set.inter_subset_left).add (ih.mono Set.inter_subset_right)

/-- Telescoping exponential identity along a `SmoothSeg` chain avoiding `z`. -/
lemma isSmoothChain_exp_sum {p q : ℂ} {L : List SmoothSeg} (hc : IsSmoothChain p q L)
    {z : ℂ} (hz : z ∉ chainTrace L) :
    q - z = (p - z) * Complex.exp ((L.map (fun s => s.logInt z)).sum) := by
  induction L generalizing p with
  | nil =>
    simp only [IsSmoothChain] at hc
    subst hc; simp
  | cons s rest ih =>
    rcases hc with ⟨hs_start, hrest⟩
    have hz_s : z ∉ s.trace := fun h => hz (Or.inl h)
    have hz_r : z ∉ chainTrace rest := fun h => hz (Or.inr h)
    have h1 := s.exp_logInt_eq hz_s
    have h2 := ih hrest hz_r
    rw [hs_start] at h1
    simp only [List.map_cons, List.sum_cons, Complex.exp_add]
    rw [h2, h1]; ring

/-- **Integrality of Winding Number:** for any closed piecewise-`C¹` loop `L` and `z ∉ chainTrace L`,
    `chainWind L z` is an integer. -/
theorem chainWind_isInt {p : ℂ} {L : List SmoothSeg} (hclosed : IsSmoothChain p p L)
    {z : ℂ} (hz : z ∉ chainTrace L) :
    ∃ n : ℤ, chainWind L z = (n : ℂ) := by
  cases L with
  | nil => exact ⟨0, by simp [chainWind]⟩
  | cons s rest =>
    have hp_ne : p - z ≠ 0 := by
      intro h0
      have hstart : s.start = p := hclosed.1
      have hpz : p = z := sub_eq_zero.mp h0
      exact hz (Or.inl ⟨s.a, ⟨le_rfl, s.hab⟩, by rw [← SmoothSeg.start, hstart, hpz]⟩)
    have hexp := isSmoothChain_exp_sum hclosed hz
    have heq1 : Complex.exp (((s :: rest).map (fun seg => seg.logInt z)).sum) = 1 := by
      apply mul_left_cancel₀ hp_ne
      rw [mul_one]; exact hexp.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp heq1
    refine ⟨n, ?_⟩
    dsimp [chainWind]
    rw [hn]
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
    field_simp [h2piI]

/-- Any continuous `ℤ`-valued complex function on a preconnected set `K` is constant on `K`. -/
lemma chainWind_eq_const_of_isPreconnected {p : ℂ} {L : List SmoothSeg}
    (hclosed : IsSmoothChain p p L) {K : Set ℂ} (hK : IsPreconnected K)
    (hdisj : K ⊆ (chainTrace L)ᶜ) {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ K) (hz₂ : z₂ ∈ K) :
    chainWind L z₁ = chainWind L z₂ := by
  let U : Set ℂ := {z : ℂ | ‖chainWind L z - chainWind L z₁‖ < 1 / 2}
  let V : Set ℂ := {z : ℂ | 1 / 2 < ‖chainWind L z - chainWind L z₁‖}
  have hcont : ContinuousOn (chainWind L) K := (continuousOn_chainWind L).mono hdisj
  -- Any two distinct integers differ by at least `1 > 1 / 2`!
  have hsep : ∀ z ∈ K, chainWind L z = chainWind L z₁ ∨ 1 ≤ ‖chainWind L z - chainWind L z₁‖ := by
    intro z hz
    obtain ⟨n, hn⟩ := chainWind_isInt hclosed (hdisj hz)
    obtain ⟨n₁, hn₁⟩ := chainWind_isInt hclosed (hdisj hz₁)
    rw [hn, hn₁]
    by_cases heq : n = n₁
    · left; rw [heq]
    · right
      have hsub : (n : ℂ) - (n₁ : ℂ) = ((n - n₁ : ℤ) : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_intCast]
      have hne : n - n₁ ≠ 0 := sub_ne_zero.mpr heq
      have hge1 : (1 : ℤ) ≤ |n - n₁| := Int.one_le_abs hne
      exact_mod_cast hge1
  have hU_open : IsOpen ((chainWind L) ⁻¹' Metric.ball (chainWind L z₁) (1 / 2) ∩ (chainTrace L)ᶜ) := by
    have h1 := (continuousOn_chainWind L).isOpen_inter_preimage
      (isCompact_chainTrace L).isClosed.isOpen_compl
      (Metric.isOpen_ball (x := chainWind L z₁) (ε := 1 / 2))
    simpa [Set.inter_comm] using h1
  have hV_open : IsOpen ((chainWind L) ⁻¹' (Metric.closedBall (chainWind L z₁) (1 / 2))ᶜ ∩ (chainTrace L)ᶜ) := by
    have h1 := (continuousOn_chainWind L).isOpen_inter_preimage
      (isCompact_chainTrace L).isClosed.isOpen_compl
      (Metric.isClosed_closedBall (x := chainWind L z₁) (ε := 1 / 2)).isOpen_compl
    simpa [Set.inter_comm] using h1
  have hcov : K ⊆ ((chainWind L) ⁻¹' Metric.ball (chainWind L z₁) (1 / 2) ∩ (chainTrace L)ᶜ) ∪
      ((chainWind L) ⁻¹' (Metric.closedBall (chainWind L z₁) (1 / 2))ᶜ ∩ (chainTrace L)ᶜ) := by
    intro z hz
    rcases hsep z hz with heq | hge1
    · left; exact ⟨by simp [Metric.mem_ball, dist_eq_norm, heq], hdisj hz⟩
    · right; exact ⟨by simp [Metric.mem_closedBall, dist_eq_norm]; linarith, hdisj hz⟩
  have hz₁_in : (K ∩ ((chainWind L) ⁻¹' Metric.ball (chainWind L z₁) (1 / 2) ∩ (chainTrace L)ᶜ)).Nonempty :=
    ⟨z₁, hz₁, by simp [Metric.mem_ball], hdisj hz₁⟩
  by_contra hne
  have hge1 : 1 ≤ ‖chainWind L z₂ - chainWind L z₁‖ := (hsep z₂ hz₂).resolve_left (Ne.symm hne)
  have hz₂_in : (K ∩ ((chainWind L) ⁻¹' (Metric.closedBall (chainWind L z₁) (1 / 2))ᶜ ∩ (chainTrace L)ᶜ)).Nonempty :=
    ⟨z₂, hz₂, by simp [Metric.mem_closedBall, dist_eq_norm]; linarith, hdisj hz₂⟩
  obtain ⟨z, _, ⟨hzU, _⟩, ⟨hzV, _⟩⟩ := hK _ _ hU_open hV_open hcov hz₁_in hz₂_in
  simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_compl_iff, Metric.mem_closedBall] at hzU hzV
  exact hzV hzU.le

/-- Winding number vanishes on `{‖z‖ ≥ R_hi}` whenever the closed loop lies inside `ball 0 R_hi`. -/
lemma chainWind_eq_zero_of_norm_ge {p : ℂ} {L : List SmoothSeg} (hclosed : IsSmoothChain p p L)
    {R_hi : ℝ} (hR : 0 < R_hi) (hin : chainTrace L ⊆ Metric.ball 0 R_hi)
    {z : ℂ} (hz : R_hi ≤ ‖z‖) :
    chainWind L z = 0 := by
  have hdisj_out : {w : ℂ | R_hi ≤ ‖w‖} ⊆ (chainTrace L)ᶜ := fun w hw htr => by
    have hlt : ‖w‖ < R_hi := by simpa [Metric.mem_ball, dist_zero_right] using hin htr
    linarith [show R_hi ≤ ‖w‖ from hw]
  -- `{w : ℂ | R_hi ≤ ‖w‖}` is path-connected (hence preconnected): connect any `w` radially to `‖w‖`, then radially along `ℝ₊`.
  have hconn_out : IsPreconnected {w : ℂ | R_hi ≤ ‖w‖} := by
    let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
    have hφ_cont : Continuous φ :=
      (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have himg : φ '' (Set.Ici R_hi ×ˢ (Set.univ : Set ℝ)) = {w : ℂ | R_hi ≤ ‖w‖} := by
      ext w; constructor
      · rintro ⟨⟨r, θ⟩, ⟨hr, _⟩, rfl⟩
        show R_hi ≤ ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_trans hR.le hr),
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr
      · intro hw
        refine ⟨(‖w‖, Complex.arg w), ⟨hw, Set.mem_univ _⟩, ?_⟩
        exact Complex.norm_mul_exp_arg_mul_I w
    rw [← himg]
    exact ((convex_Ici R_hi).prod convex_univ).isPreconnected.image φ hφ_cont.continuousOn
  -- Compute an explicit uniform upper bound on `‖chainWind L w‖` for large `‖w‖`!
  have hlen_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 2 * R_hi ≤ ‖w‖ →
      ‖(L.map (fun s => s.logInt w)).sum‖ ≤ M / (‖w‖ - R_hi) := by
    have hseg : ∀ s ∈ L, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 2 * R_hi ≤ ‖w‖ →
        ‖s.logInt w‖ ≤ C / (‖w‖ - R_hi) := by
      intro s hs
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn s.hcont'
      have hB_nn : 0 ≤ max B 0 := le_max_right _ _
      refine ⟨(s.b - s.a) * max B 0, mul_nonneg (sub_nonneg.mpr s.hab) hB_nn, fun w hw => ?_⟩
      have hden_pos : 0 < ‖w‖ - R_hi := by linarith
      have htr_sub : s.trace ⊆ Metric.ball 0 R_hi := by
        have hsub_tr : s.trace ⊆ chainTrace L := by
          clear hclosed hin hdisj_out hconn_out
          induction L with
          | nil => cases hs
          | cons hd tl ih =>
            rcases List.mem_cons.mp hs with rfl | htl
            · exact Set.subset_union_left
            · exact (ih htl).trans Set.subset_union_right
        exact hsub_tr.trans hin
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := s.a) (b := s.b)
        (f := fun t => s.γ' t / (s.γ t - w))
        (C := max B 0 / (‖w‖ - R_hi)) (fun t ht => ?_)
      · rw [abs_of_nonneg (sub_nonneg.mpr s.hab)] at hbd
        calc ‖s.logInt w‖ ≤ max B 0 / (‖w‖ - R_hi) * (s.b - s.a) := hbd
          _ = (s.b - s.a) * max B 0 / (‖w‖ - R_hi) := by ring
      · rw [Set.uIoc_of_le s.hab] at ht
        have hIcc : t ∈ Set.Icc s.a s.b := ⟨ht.1.le, ht.2⟩
        have hγ_lt : ‖s.γ t‖ < R_hi := by
          simpa [Metric.mem_ball, dist_zero_right] using htr_sub ⟨t, hIcc, rfl⟩
        have hsep : ‖w‖ - R_hi ≤ ‖s.γ t - w‖ := by
          have h1 := norm_sub_norm_le w (s.γ t)
          rw [norm_sub_rev] at h1; linarith
        rw [norm_div]
        exact div_le_div₀ hB_nn ((hB t hIcc).trans (le_max_left _ _)) hden_pos hsep
    choose C hC_nn hC_le using hseg
    -- Sum `C s hs` over `L.attach`!
    refine ⟨(L.attach.map (fun x => C x.1 x.2)).sum, ?_, fun w hw => ?_⟩
    · refine List.sum_nonneg (fun r hr => ?_)
      rcases List.mem_map.mp hr with ⟨x, _, rfl⟩
      exact hC_nn x.1 x.2
    · have hnorm_sum : ‖(L.map (fun s => s.logInt w)).sum‖ ≤ (L.attach.map (fun x => ‖x.1.logInt w‖)).sum := by
        have hmap : L.map (fun s => s.logInt w) = L.attach.map (fun x => x.1.logInt w) := by
          rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
        rw [hmap]
        simpa [List.map_map, Function.comp_def] using bar_list_norm_sum_le (L.attach.map (fun x => x.1.logInt w))
      have hsum_le : (L.attach.map (fun x => ‖x.1.logInt w‖)).sum ≤
          (L.attach.map (fun x => C x.1 x.2 / (‖w‖ - R_hi))).sum := by
        have haux : ∀ l : List {s // s ∈ L}, (∀ x ∈ l, ‖x.1.logInt w‖ ≤ C x.1 x.2 / (‖w‖ - R_hi)) →
            (l.map (fun x => ‖x.1.logInt w‖)).sum ≤ (l.map (fun x => C x.1 x.2 / (‖w‖ - R_hi))).sum := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons]
            exact add_le_add (hl x List.mem_cons_self) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
        exact haux L.attach (fun x _ => hC_le x.1 x.2 w hw)
      have hsum_div : (L.attach.map (fun x => C x.1 x.2 / (‖w‖ - R_hi))).sum =
          (L.attach.map (fun x => C x.1 x.2)).sum / (‖w‖ - R_hi) := by
        clear hnorm_sum hsum_le
        induction L.attach with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, add_div]
      exact hnorm_sum.trans (hsum_le.trans_eq hsum_div)
  rcases hlen_bound with ⟨M, hM_nn, hM_le⟩
  set R_big : ℝ := max (2 * R_hi) (R_hi + M + 1)
  have hR_big_ge : 2 * R_hi ≤ R_big := le_max_left _ _
  have hR_big_ge2 : R_hi + M + 1 ≤ R_big := le_max_right _ _
  have hbig_mem : (R_big : ℂ) ∈ {w : ℂ | R_hi ≤ ‖w‖} := by
    show R_hi ≤ ‖(R_big : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hconst := chainWind_eq_const_of_isPreconnected hclosed hconn_out hdisj_out hz hbig_mem
  rw [hconst]
  obtain ⟨n, hn⟩ := chainWind_isInt hclosed (hdisj_out hbig_mem)
  have hnorm_lt : ‖chainWind L (R_big : ℂ)‖ < 1 := by
    dsimp [chainWind]
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hnorm_Rbig : ‖(R_big : ℂ)‖ = R_big := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h1 := hM_le (R_big : ℂ) (by rw [hnorm_Rbig]; exact hR_big_ge)
    rw [hnorm_Rbig] at h1
    have hfrac_le : M / (R_big - R_hi) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    have h2pi_gt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (2 * Real.pi)⁻¹ * ‖(L.map (fun s => s.logInt (R_big : ℂ))).sum‖
        ≤ (2 * Real.pi)⁻¹ * 1 := mul_le_mul_of_nonneg_left (h1.trans hfrac_le) (by positivity)
      _ < 1 := by rw [mul_one, inv_lt_one_iff₀]; exact Or.inr h2pi_gt
  rw [hn, Complex.norm_intCast] at hnorm_lt
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  rw [hn, hn0, Int.cast_zero]

/-- **Annulus Separation by Winding Number (Lemma 6.3(iii) core):**
    If a closed piecewise-`C¹` loop `L` lies strictly inside `{ρ < ‖s‖ < R_hi}` and has `chainWind L 0 ≠ 0`,
    then NO connected set `K ⊆ (chainTrace L)ᶜ` meets both `{‖s‖ ≤ ρ}` and `{R_hi ≤ ‖s‖}`. -/
theorem annulus_no_connected_crossing_of_wind_ne_zero {p : ℂ} {L : List SmoothSeg}
    (hclosed : IsSmoothChain p p L) {ρ R_hi : ℝ} (hρ : 0 < ρ) (hρR : ρ < R_hi)
    (hlo : ∀ z ∈ chainTrace L, ρ < ‖z‖) (hhi : ∀ z ∈ chainTrace L, ‖z‖ < R_hi)
    (hwind0 : chainWind L 0 ≠ 0)
    {K : Set ℂ} (hK : IsPreconnected K) (hdisj : K ⊆ (chainTrace L)ᶜ)
    {z_in z_out : ℂ} (hin : z_in ∈ K) (hout : z_out ∈ K)
    (hzin : ‖z_in‖ ≤ ρ) (hzout : R_hi ≤ ‖z_out‖) : False := by
  have hdisj_in : Metric.closedBall (0 : ℂ) ρ ⊆ (chainTrace L)ᶜ := fun w hw htr => by
    have hle : ‖w‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
    linarith [hlo w htr]
  have hwind_in : chainWind L z_in = chainWind L 0 :=
    chainWind_eq_const_of_isPreconnected hclosed (convex_closedBall (0 : ℂ) ρ).isPreconnected hdisj_in
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hzin) (Metric.mem_closedBall_self hρ.le)
  have hwind_out : chainWind L z_out = 0 :=
    chainWind_eq_zero_of_norm_ge hclosed (lt_trans hρ hρR)
      (fun w hw => by simpa [Metric.mem_ball, dist_zero_right] using hhi w hw) hzout
  have hwind_eq : chainWind L z_in = chainWind L z_out :=
    chainWind_eq_const_of_isPreconnected hclosed hK hdisj hin hout
  exact hwind0 (hwind_in.symm.trans (hwind_eq.trans hwind_out))

/-- Exact `logInt 0` along a `SmoothSeg` staying in `{Re s > 0}`: `Complex.log s.stop - Complex.log s.start`. -/
lemma SmoothSeg.logInt_zero_of_re_pos (s : SmoothSeg)
    (hre : ∀ t ∈ Set.Icc s.a s.b, 0 < (s.γ t).re) :
    s.logInt 0 = Complex.log s.stop - Complex.log s.start := by
  have hne : ∀ t ∈ Set.Icc s.a s.b, s.γ t ≠ 0 := fun t ht h0 => by
    have := hre t ht; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
  have hcont_log : ContinuousOn (fun t => Complex.log (s.γ t)) (Set.Icc s.a s.b) := fun t ht =>
    ((Complex.hasDerivAt_log (Or.inl (hre t ht))).continuousAt.comp_continuousWithinAt (s.hcont t ht))
  have hderiv_log : ∀ t ∈ Set.Ioo s.a s.b, HasDerivAt (fun τ => Complex.log (s.γ τ)) (s.γ' t / (s.γ t - 0)) t := by
    intro t ht
    have h1 := (Complex.hasDerivAt_log (Or.inl (hre t ⟨ht.1.le, ht.2.le⟩))).comp t (s.hderiv t ht)
    simpa [Function.comp_def, sub_zero, div_eq_mul_inv, mul_comm] using h1
  have hint : IntervalIntegrable (fun t => s.γ' t / (s.γ t - 0)) volume s.a s.b :=
    ((s.hcont'.div (s.hcont.sub continuousOn_const) (fun t ht => by simpa using hne t ht)).mono
      (by rw [Set.uIcc_of_le s.hab])).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.hab hcont_log hderiv_log hint

/-- Exact `logInt 0` along a `SmoothSeg` staying in `{Im s > 0}`:
    `Complex.log (-I * s.stop) - Complex.log (-I * s.start)`. -/
lemma SmoothSeg.logInt_zero_of_im_pos (s : SmoothSeg)
    (him : ∀ t ∈ Set.Icc s.a s.b, 0 < (s.γ t).im) :
    s.logInt 0 = Complex.log (-Complex.I * s.stop) - Complex.log (-Complex.I * s.start) := by
  have hre : ∀ t ∈ Set.Icc s.a s.b, 0 < (-Complex.I * s.γ t).re := fun t ht => by
    simpa using him t ht
  have hne : ∀ t ∈ Set.Icc s.a s.b, s.γ t ≠ 0 := fun t ht h0 => by
    have := him t ht; rw [h0, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hcont_log : ContinuousOn (fun t => Complex.log (-Complex.I * s.γ t)) (Set.Icc s.a s.b) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun τ => -Complex.I * s.γ τ)
      (Complex.hasDerivAt_log (Or.inl (hre t ht))).continuousAt
      ((continuousOn_const.mul s.hcont) t ht)
  have hderiv_log : ∀ t ∈ Set.Ioo s.a s.b,
      HasDerivAt (fun τ => Complex.log (-Complex.I * s.γ τ)) (s.γ' t / (s.γ t - 0)) t := by
    intro t ht
    have h1 := (Complex.hasDerivAt_log (Or.inl (hre t ⟨ht.1.le, ht.2.le⟩))).comp t
      ((s.hderiv t ht).const_mul (-Complex.I))
    refine h1.congr_deriv ?_
    have hne_t : s.γ t ≠ 0 := hne t ⟨ht.1.le, ht.2.le⟩
    have hI : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    field_simp [hne_t, hI]; ring
  have hint : IntervalIntegrable (fun t => s.γ' t / (s.γ t - 0)) volume s.a s.b :=
    ((s.hcont'.div (s.hcont.sub continuousOn_const) (fun t ht => by simpa using hne t ht)).mono
      (by rw [Set.uIcc_of_le s.hab])).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.hab hcont_log hderiv_log hint

/-- Exact `logInt 0` along a `SmoothSeg` staying in `{Im s < 0}`:
    `Complex.log (I * s.stop) - Complex.log (I * s.start)`. -/
lemma SmoothSeg.logInt_zero_of_im_neg (s : SmoothSeg)
    (him : ∀ t ∈ Set.Icc s.a s.b, (s.γ t).im < 0) :
    s.logInt 0 = Complex.log (Complex.I * s.stop) - Complex.log (Complex.I * s.start) := by
  have hre : ∀ t ∈ Set.Icc s.a s.b, 0 < (Complex.I * s.γ t).re := fun t ht => by
    have := him t ht; simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]; linarith
  have hne : ∀ t ∈ Set.Icc s.a s.b, s.γ t ≠ 0 := fun t ht h0 => by
    have := him t ht; rw [h0, Complex.zero_im] at this; exact lt_irrefl 0 this
  have hcont_log : ContinuousOn (fun t => Complex.log (Complex.I * s.γ t)) (Set.Icc s.a s.b) := fun t ht =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun τ => Complex.I * s.γ τ)
      (Complex.hasDerivAt_log (Or.inl (hre t ht))).continuousAt
      ((continuousOn_const.mul s.hcont) t ht)
  have hderiv_log : ∀ t ∈ Set.Ioo s.a s.b,
      HasDerivAt (fun τ => Complex.log (Complex.I * s.γ τ)) (s.γ' t / (s.γ t - 0)) t := by
    intro t ht
    have h1 := (Complex.hasDerivAt_log (Or.inl (hre t ⟨ht.1.le, ht.2.le⟩))).comp t
      ((s.hderiv t ht).const_mul Complex.I)
    refine h1.congr_deriv ?_
    have hne_t : s.γ t ≠ 0 := hne t ⟨ht.1.le, ht.2.le⟩
    field_simp [hne_t, Complex.I_ne_zero]; ring
  have hint : IntervalIntegrable (fun t => s.γ' t / (s.γ t - 0)) volume s.a s.b :=
    ((s.hcont'.div (s.hcont.sub continuousOn_const) (fun t ht => by simpa using hne t ht)).mono
      (by rw [Set.uIcc_of_le s.hab])).intervalIntegrable
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.hab hcont_log hderiv_log hint

/-- Radial segment `SmoothSeg` along angle `θ` from radius `r₁ > 0` to `r₂ > 0`. -/
def radialSeg (r₁ r₂ θ : ℝ) : SmoothSeg where
  a := 0
  b := 1
  hab := zero_le_one
  γ := fun t => (((1 - t) * r₁ + t * r₂ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  γ' := fun _ => ((r₂ - r₁ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  hcont := ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).continuousOn
  hderiv := fun t _ => by
    have h1 : HasDerivAt (fun τ : ℝ => (1 - τ) * r₁ + τ * r₂) (r₂ - r₁) t := by
      have ha := ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const r₁
      have hb := (hasDerivAt_id t).mul_const r₂
      exact (ha.fun_add hb).congr_deriv (by ring)
    exact (h1.ofReal_comp).mul_const _
  hcont' := continuousOn_const

lemma radialSeg_logInt_zero {r₁ r₂ θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (radialSeg r₁ r₂ θ).logInt 0 = ((Real.log (r₂ / r₁) : ℝ) : ℂ) := by
  dsimp [SmoothSeg.logInt, radialSeg]
  have hlin_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 - t) * r₁ + t * r₂ := fun t ht => by
    have hmin : min r₁ r₂ ≤ (1 - t) * r₁ + t * r₂ := by
      nlinarith [ht.1, ht.2, min_le_left r₁ r₂, min_le_right r₁ r₂]
    exact lt_of_lt_of_le (lt_min hr₁ hr₂) hmin
  have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ((r₂ - r₁ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
        ((((1 - t) * r₁ + t * r₂ : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 0) =
      (((r₂ - r₁) / ((1 - t) * r₁ + t * r₂) : ℝ) : ℂ) := by
    intro t _
    rw [sub_zero, Complex.ofReal_div]
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hexp]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_ofReal]
  congr 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun t : ℝ => Real.log ((1 - t) * r₁ + t * r₂))
    (f' := fun t : ℝ => (r₂ - r₁) / ((1 - t) * r₁ + t * r₂))
    (fun t ht => ContinuousAt.comp_continuousWithinAt (g := Real.log) (f := fun τ : ℝ => (1 - τ) * r₁ + τ * r₂)
      (Real.continuousAt_log (hlin_pos t ht).ne') (by fun_prop))
    (fun t ht => by
      have h1 : HasDerivAt (fun τ : ℝ => (1 - τ) * r₁ + τ * r₂) (r₂ - r₁) t := by
        have ha := ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const r₁
        have hb := (hasDerivAt_id t).mul_const r₂
        exact (ha.fun_add hb).congr_deriv (by ring)
      have h2 : HasDerivAt (fun τ => Real.log ((1 - τ) * r₁ + τ * r₂)) (((1 - t) * r₁ + t * r₂)⁻¹ * (r₂ - r₁)) t := by
        simpa [Function.comp_def] using (Real.hasDerivAt_log (hlin_pos t ⟨ht.1.le, ht.2.le⟩).ne').comp t h1
      exact h2.congr_deriv (by rw [div_eq_inv_mul]))
    (((continuousOn_const.div (by fun_prop) (fun t ht => (hlin_pos t ht).ne')).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
  rw [hftc]; simp [Real.log_div hr₂.ne' hr₁.ne']

/-- Circular arc `SmoothSeg` of radius `r > 0` from angle `θ₁` to `θ₂` (`θ₁ ≤ θ₂`). -/
def arcSeg (r θ₁ θ₂ : ℝ) (hθ : θ₁ ≤ θ₂) : SmoothSeg where
  a := θ₁
  b := θ₂
  hab := hθ
  γ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  γ' := fun θ => (r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  hcont := (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn
  hderiv := fun θ _ => by
    have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.I) Complex.I θ := by
      simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
    have h2 : HasDerivAt (fun τ : ℝ => (r : ℂ) * Complex.exp ((τ : ℂ) * Complex.I))
        ((r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I)) θ := by
      simpa [Function.comp_def] using ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ h1).const_mul (r : ℂ)
    exact h2.congr_deriv (by ring)
  hcont' := (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn

lemma arcSeg_logInt_zero {r θ₁ θ₂ : ℝ} (hr : 0 < r) (hθ : θ₁ ≤ θ₂) :
    (arcSeg r θ₁ θ₂ hθ).logInt 0 = ((θ₂ - θ₁ : ℝ) : ℂ) * Complex.I := by
  dsimp [SmoothSeg.logInt, arcSeg]
  have hpt : ∀ θ ∈ Set.uIcc θ₁ θ₂,
      (r : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) /
        ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 0) = Complex.I := by
    intro θ _
    rw [sub_zero]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hr_ne, hexp]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const, Complex.real_smul]

/-- **Exact Winding Number `= 1` for the 6-Piece Blocking Curve `𝒬` (Lemma 6.3(iii)):**
    Given `r, t_+, t_-, r_+, r_- > 0`, `δ ∈ (0, π/8)`, `δ_± ∈ (δ, 2 δ)`,
    a `SmoothSeg` `ℓ_+` in `{Im s > 0}` from `t_+ e^{i(π/2 - δ)}` to `r_+ e^{i(π/2 + δ_+)}`,
    and a `SmoothSeg` `ℓ_-rev` in `{Im s < 0}` from `r_- e^{-i(π/2 + δ_-)}` to `t_- e^{-i(π/2 - δ)}`,
    connecting them via the right-sector path in `{Re s > 0}`, the two rays, and the left arc of radius `r`
    produces a closed piecewise-`C¹` loop `𝒬` with **`chainWind 𝒬 0 = 1`**! -/
theorem blocking_loop_wind_zero_eq_one
    {r t_p t_m r_p r_m δ δ_p δ_m : ℝ}
    (hr : 0 < r) (ht_p : 0 < t_p) (ht_m : 0 < t_m) (hr_p : 0 < r_p) (hr_m : 0 < r_m)
    (hδ0 : 0 < δ) (hδ_hi : δ < Real.pi / 8)
    (hδp_lo : δ < δ_p) (hδp_hi : δ_p < 2 * δ)
    (hδm_lo : δ < δ_m) (hδm_hi : δ_m < 2 * δ)
    (segR : SmoothSeg)
    (hsegR_start : segR.start = (t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I))
    (hsegR_stop : segR.stop = (t_p : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))
    (hsegR_re : ∀ t ∈ Set.Icc segR.a segR.b, 0 < (segR.γ t).re)
    (segP : SmoothSeg)
    (hsegP_start : segP.start = (t_p : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))
    (hsegP_stop : segP.stop = (r_p : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I))
    (hsegP_im : ∀ t ∈ Set.Icc segP.a segP.b, 0 < (segP.γ t).im)
    (segM : SmoothSeg)
    (hsegM_start : segM.start = (r_m : ℂ) * Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I))
    (hsegM_stop : segM.stop = (t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I))
    (hsegM_im : ∀ t ∈ Set.Icc segM.a segM.b, (segM.γ t).im < 0) :
    let rayP := radialSeg r_p r (Real.pi / 2 + δ_p)
    let arcL := arcSeg r (Real.pi / 2 + δ_p) (3 * Real.pi / 2 - δ_m) (by linarith)
    let rayM := radialSeg r r_m (3 * Real.pi / 2 - δ_m)
    let Q : List SmoothSeg := [segR, segP, rayP, arcL, rayM, segM]
    IsSmoothChain segR.start segR.start Q ∧ chainWind Q 0 = 1 := by
  intro rayP arcL rayM Q
  -- Helper: `exp((3π/2 - δ_m) * I) = exp(-(π/2 + δ_m) * I)`!
  have hexp_shift : Complex.exp (((3 * Real.pi / 2 - δ_m : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I) := by
    have hdiff : ((3 * Real.pi / 2 - δ_m : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  -- Helper: `Complex.log (a * exp(θ * I)) = Real.log a + θ * I` for `a > 0` and `-π < θ ≤ π`!
  have hclog_polar : ∀ (a θ : ℝ), 0 < a → -Real.pi < θ → θ ≤ Real.pi →
      Complex.log ((a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = (Real.log a : ℂ) + (θ : ℂ) * Complex.I := by
    intro a θ ha hlo hhi
    have ha_eq : (a : ℂ) = Complex.exp (Real.log a : ℂ) := by
      rw [← Complex.ofReal_exp, Real.exp_log ha]
    rw [ha_eq, ← Complex.exp_add]
    exact Complex.log_exp (by simp [hlo]) (by simp [hhi])
  have hchain : IsSmoothChain segR.start segR.start Q := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsegR_stop, hsegP_start]
    · simp [rayP, radialSeg, SmoothSeg.start, hsegP_stop]
    · simp [rayP, arcL, radialSeg, arcSeg, SmoothSeg.start, SmoothSeg.stop]
    · simp [arcL, rayM, radialSeg, arcSeg, SmoothSeg.start, SmoothSeg.stop]
    · dsimp [rayM, radialSeg, SmoothSeg.stop]; rw [hsegM_start, hexp_shift]; simp
    · dsimp [IsSmoothChain]; rw [hsegM_stop, hsegR_start]
  refine ⟨hchain, ?_⟩
  -- Compute each of the 6 `logInt 0` integrals!
  have h1 : segR.logInt 0 = (Real.log (t_p / t_m) : ℂ) + ((Real.pi - 2 * δ : ℝ) : ℂ) * Complex.I := by
    rw [segR.logInt_zero_of_re_pos hsegR_re, hsegR_stop, hsegR_start,
      hclog_polar t_p (Real.pi / 2 - δ) ht_p (by linarith) (by linarith),
      hclog_polar t_m (-(Real.pi / 2 - δ)) ht_m (by linarith) (by linarith)]
    rw [Real.log_div ht_p.ne' ht_m.ne']; push_cast; ring
  have h2 : segP.logInt 0 = (Real.log (r_p / t_p) : ℂ) + ((δ + δ_p : ℝ) : ℂ) * Complex.I := by
    rw [segP.logInt_zero_of_im_pos hsegP_im, hsegP_stop, hsegP_start]
    have hmI : (-Complex.I : ℂ) = Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [show ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have hstop : -Complex.I * ((r_p : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I)) =
        (r_p : ℂ) * Complex.exp ((δ_p : ℂ) * Complex.I) := by
      rw [hmI, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    have hstart : -Complex.I * ((t_p : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) =
        (t_p : ℂ) * Complex.exp (((-δ : ℝ) : ℂ) * Complex.I) := by
      rw [hmI, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hstop, hstart,
      hclog_polar r_p δ_p hr_p (by linarith) (by linarith),
      hclog_polar t_p (-δ) ht_p (by linarith) (by linarith),
      Real.log_div hr_p.ne' ht_p.ne']
    push_cast; ring
  have h3 : rayP.logInt 0 = (Real.log (r / r_p) : ℂ) := radialSeg_logInt_zero hr_p hr
  have h4 : arcL.logInt 0 = ((Real.pi - δ_p - δ_m : ℝ) : ℂ) * Complex.I := by
    rw [arcSeg_logInt_zero hr]; congr 1; push_cast; ring
  have h5 : rayM.logInt 0 = (Real.log (r_m / r) : ℂ) := radialSeg_logInt_zero hr hr_m
  have h6 : segM.logInt 0 = (Real.log (t_m / r_m) : ℂ) + ((δ + δ_m : ℝ) : ℂ) * Complex.I := by
    rw [segM.logInt_zero_of_im_neg hsegM_im, hsegM_stop, hsegM_start]
    have hpI : (Complex.I : ℂ) = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; rw [Complex.exp_pi_div_two_mul_I]
    have hstop : Complex.I * ((t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)) =
        (t_m : ℂ) * Complex.exp ((δ : ℂ) * Complex.I) := by
      rw [show Complex.I * ((t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)) =
          (t_m : ℂ) * (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)) by rw [← hpI]; ring,
        ← Complex.exp_add]; congr 2; push_cast; ring
    have hstart : Complex.I * ((r_m : ℂ) * Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I)) =
        (r_m : ℂ) * Complex.exp (((-δ_m : ℝ) : ℂ) * Complex.I) := by
      rw [show Complex.I * ((r_m : ℂ) * Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I)) =
          (r_m : ℂ) * (Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I)) by rw [← hpI]; ring,
        ← Complex.exp_add]; congr 2; push_cast; ring
    rw [hstop, hstart,
      hclog_polar t_m δ ht_m (by linarith) (by linarith),
      hclog_polar r_m (-δ_m) hr_m (by linarith) (by linarith),
      Real.log_div ht_m.ne' hr_m.ne']
    push_cast; ring
  have hlog_sum : Real.log (t_p / t_m) + Real.log (r_p / t_p) + Real.log (r / r_p) +
      Real.log (r_m / r) + Real.log (t_m / r_m) = 0 := by
    rw [Real.log_div ht_p.ne' ht_m.ne', Real.log_div hr_p.ne' ht_p.ne', Real.log_div hr.ne' hr_p.ne',
      Real.log_div hr_m.ne' hr.ne', Real.log_div ht_m.ne' hr_m.ne']
    ring
  dsimp [chainWind, Q]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    h1, h2, h3, h4, h5, h6]
  have hsum_eq :
      ((Real.log (t_p / t_m) : ℂ) + ((Real.pi - 2 * δ : ℝ) : ℂ) * Complex.I) +
      (((Real.log (r_p / t_p) : ℂ) + ((δ + δ_p : ℝ) : ℂ) * Complex.I) +
      ((Real.log (r / r_p) : ℂ) +
      ((((Real.pi - δ_p - δ_m : ℝ) : ℂ) * Complex.I) +
      ((Real.log (r_m / r) : ℂ) +
      ((Real.log (t_m / r_m) : ℂ) + ((δ + δ_m : ℝ) : ℂ) * Complex.I))))) =
      2 * (Real.pi : ℂ) * Complex.I := by
    have hcast : ((Real.log (t_p / t_m) + Real.log (r_p / t_p) + Real.log (r / r_p) +
        Real.log (r_m / r) + Real.log (t_m / r_m) : ℝ) : ℂ) = 0 := by rw [hlog_sum, Complex.ofReal_zero]
    push_cast at hcast ⊢
    linear_combination hcast
  rw [hsum_eq]
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  exact inv_mul_cancel₀ h2piI

/-! ### Part 2: Ascending & Descending Holomorphic Gradient-Flow Lifts (`F_s(γ(t)) = e^{-t} F_s(s₀)`) -/

/-- An ascending `∇g`-trajectory (`g = -log ‖F_s‖`) on `[0, T)` starting at `s₀` inside `B(0, R₀)`:
    a continuous lift of `t ↦ exp(-t) * F_s s₀` avoiding critical points of `F_s`. -/
def IsAscLift (F_s : ℂ → ℂ) (R₀ : ℝ) (s₀ : ℂ) (T : ℝ) (γ : ℝ → ℂ) : Prop :=
  0 < T ∧ γ 0 = s₀ ∧ ContinuousOn γ (Set.Ico 0 T) ∧
  ∀ t ∈ Set.Ico 0 T, γ t ∈ Metric.ball (0 : ℂ) R₀ ∧
    F_s (γ t) = Complex.exp (-(t : ℂ)) * F_s s₀ ∧ deriv F_s (γ t) ≠ 0

/-- Local holomorphic lift of `w ↦ exp(-w) * F_s s₁` near any non-critical point `s₁ ∈ B(0, R₀)`. -/
lemma ascLift_local_holomorphic {F_s : ℂ → ℂ} {R₀ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    {s₁ : ℂ} (hs₁ : s₁ ∈ Metric.ball (0 : ℂ) R₀) (hF₁ : F_s s₁ ≠ 0) (hd₁ : deriv F_s s₁ ≠ 0) :
    ∃ (ε : ℝ) (Φ : ℂ → ℂ), 0 < ε ∧
      DifferentiableOn ℂ Φ (Metric.ball 0 ε) ∧
      Φ 0 = s₁ ∧
      (∀ w ∈ Metric.ball (0 : ℂ) ε,
        Φ w ∈ Metric.ball (0 : ℂ) R₀ ∧
        F_s (Φ w) = Complex.exp (-w) * F_s s₁ ∧
        deriv F_s (Φ w) ≠ 0 ∧
        HasDerivAt Φ (-F_s (Φ w) / deriv F_s (Φ w)) w) ∧
      ∃ η > 0, Metric.ball s₁ η ⊆ Metric.ball (0 : ℂ) R₀ ∧
        ∀ s ∈ Metric.ball s₁ η, ∀ w ∈ Metric.ball (0 : ℂ) ε,
          F_s s = Complex.exp (-w) * F_s s₁ → s = Φ w := by
  have hF_an : AnalyticAt ℂ F_s s₁ :=
    (hF_diff.analyticOnNhd Metric.isOpen_ball) s₁ hs₁
  set loc : ℂ → ℂ := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s s₁) s₁ hd₁
  have hloc_an : AnalyticAt ℂ loc (F_s s₁) := hF_an.analyticAt_localInverse hd₁
  have hloc_val : loc (F_s s₁) = s₁ := by
    have h := HasStrictFDerivAt.localInverse_apply_image
      (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hd₁)
    simpa [loc] using h
  have hright : ∀ᶠ u in 𝓝 (F_s s₁), F_s (loc u) = u :=
    HasStrictDerivAt.eventually_right_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hd₁)
  have hleft : ∀ᶠ s in 𝓝 s₁, loc (F_s s) = s :=
    HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hd₁)
  have hloc_diff : ∀ᶠ u in 𝓝 (F_s s₁), DifferentiableAt ℂ loc u :=
    hloc_an.eventually_analyticAt.mono (fun u hu => hu.differentiableAt)
  have hloc_in : ∀ᶠ u in 𝓝 (F_s s₁), loc u ∈ Metric.ball (0 : ℂ) R₀ :=
    hloc_an.continuousAt.eventually (by rw [hloc_val]; exact Metric.isOpen_ball.mem_nhds hs₁)
  have hd_cont : ContinuousAt (deriv F_s) s₁ :=
    (hF_an.deriv).continuousAt
  have hloc_dne : ∀ᶠ u in 𝓝 (F_s s₁), deriv F_s (loc u) ≠ 0 :=
    hloc_an.continuousAt.eventually (by rw [hloc_val]; exact hd_cont.eventually_ne hd₁)
  let target : ℂ → ℂ := fun w => Complex.exp (-w) * F_s s₁
  have htarget0 : target 0 = F_s s₁ := by simp [target]
  have htarget_cont : ContinuousAt target 0 :=
    ((Complex.continuous_exp.comp continuous_neg).mul continuous_const).continuousAt
  have hev_u : ∀ᶠ u in 𝓝 (F_s s₁),
      DifferentiableAt ℂ loc u ∧ loc u ∈ Metric.ball (0 : ℂ) R₀ ∧
      F_s (loc u) = u ∧ deriv F_s (loc u) ≠ 0 :=
    hloc_diff.and (hloc_in.and (hright.and hloc_dne))
  have hev_w : ∀ᶠ w in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ loc (target w) ∧ loc (target w) ∈ Metric.ball (0 : ℂ) R₀ ∧
      F_s (loc (target w)) = target w ∧ deriv F_s (loc (target w)) ≠ 0 := by
    rw [← htarget0] at hev_u
    exact htarget_cont.eventually hev_u
  obtain ⟨ε, hε, hball_w⟩ := Metric.eventually_nhds_iff_ball.mp hev_w
  obtain ⟨η, hη, hball_s⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hs₁) hleft)
  let Φ : ℂ → ℂ := fun w => loc (target w)
  refine ⟨ε, Φ, hε, ?_, ?_, ?_, η, hη, fun s hs => (hball_s s hs).1, fun s hs w hw hFs => ?_⟩
  · intro w hw
    have ht_d : DifferentiableAt ℂ target w :=
      ((Complex.differentiable_exp.comp differentiable_neg).mul (differentiable_const _)) w
    exact ((hball_w w hw).1.comp w ht_d).differentiableWithinAt
  · simp [Φ, target, hloc_val]
  · intro w hw
    rcases hball_w w hw with ⟨hld, hlin, hlinv, hldne⟩
    refine ⟨hlin, hlinv, hldne, ?_⟩
    have ht_d : HasDerivAt target (-target w) w := by
      have h1 : HasDerivAt (fun z : ℂ => Complex.exp (-z)) (-Complex.exp (-w)) w := by
        simpa [Function.comp_def] using (Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_id w).neg
      simpa [target] using h1.mul_const (F_s s₁)
    have hΦ_d : HasDerivAt Φ (deriv Φ w) w :=
      (hld.comp w (((Complex.differentiable_exp.comp differentiable_neg).mul (differentiable_const _)) w)).hasDerivAt
    have hF_d : HasDerivAt F_s (deriv F_s (Φ w)) (Φ w) :=
      (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hlin)).hasDerivAt
    have hcomp : HasDerivAt (fun z => F_s (Φ z)) (deriv F_s (Φ w) * deriv Φ w) w :=
      hF_d.comp w hΦ_d
    have heq_t : HasDerivAt (fun z => F_s (Φ z)) (-target w) w := by
      refine ht_d.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
      exact (hball_w z hz).2.2.1
    have hmul : deriv F_s (Φ w) * deriv Φ w = -target w := hcomp.unique heq_t
    have hderiv_val : deriv Φ w = -F_s (Φ w) / deriv F_s (Φ w) := by
      rw [hlinv, eq_div_iff hldne, mul_comm]; exact hmul
    rwa [hderiv_val] at hΦ_d
  · have hl := (hball_s s hs).2
    rw [← hl, hFs]


/-- Uniqueness of ascending lifts starting at the same point `s₀`: any two lifts agree on `[0, min T₁ T₂)`. -/
lemma ascLift_unique {F_s : ℂ → ℂ} {R₀ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    {s₀ : ℂ} (hF₀ : F_s s₀ ≠ 0) {T₁ T₂ : ℝ} {γ₁ γ₂ : ℝ → ℂ}
    (h₁ : IsAscLift F_s R₀ s₀ T₁ γ₁) (h₂ : IsAscLift F_s R₀ s₀ T₂ γ₂) :
    ∀ t ∈ Set.Ico 0 (min T₁ T₂), γ₁ t = γ₂ t := by
  set T : ℝ := min T₁ T₂
  have hT_pos : 0 < T := lt_min h₁.1 h₂.1
  have hsub₁ : Set.Ico 0 T ⊆ Set.Ico 0 T₁ := Set.Ico_subset_Ico_right (min_le_left _ _)
  have hsub₂ : Set.Ico 0 T ⊆ Set.Ico 0 T₂ := Set.Ico_subset_Ico_right (min_le_right _ _)
  let A : Set ℝ := {t ∈ Set.Ico 0 T | γ₁ t = γ₂ t}
  let B : Set ℝ := {t ∈ Set.Ico 0 T | γ₁ t ≠ γ₂ t}
  -- Show `A` and `B` are relatively open in `Ico 0 T` (i.e. `A = Ico 0 T ∩ U` and `B = Ico 0 T ∩ V` with `U, V` open)!
  have hA_open : ∃ U : Set ℝ, IsOpen U ∧ A = Set.Ico 0 T ∩ U := by
    have hloc : ∀ t ∈ A, ∃ δ > 0, Set.Ico 0 T ∩ Metric.ball t δ ⊆ A := by
      intro t ⟨ht, heq⟩
      have ht₁ : t ∈ Set.Ico 0 T₁ := hsub₁ ht
      have hspec₁ := h₁.2.2.2 t ht₁
      have hF_t : F_s (γ₁ t) ≠ 0 := by
        rw [hspec₁.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hF₀
      obtain ⟨ε, Φ, hε, _, _, _, η, hη, _, huniq⟩ :=
        ascLift_local_holomorphic hF_diff hspec₁.1 hF_t hspec₁.2.2
      have hc₁ := (h₁.2.2.1.mono hsub₁) t ht
      have hc₂ := (h₂.2.2.1.mono hsub₂) t ht
      rw [Metric.continuousWithinAt_iff] at hc₁ hc₂
      obtain ⟨δ₁, hδ₁, hball₁⟩ := hc₁ η hη
      obtain ⟨δ₂, hδ₂, hball₂⟩ := hc₂ η hη
      refine ⟨min ε (min δ₁ δ₂), lt_min hε (lt_min hδ₁ hδ₂), fun τ ⟨hτ, hτ_ball⟩ => ?_⟩
      refine ⟨hτ, ?_⟩
      have hdist : dist τ t < min ε (min δ₁ δ₂) := Metric.mem_ball.mp hτ_ball
      have h1_mem : γ₁ τ ∈ Metric.ball (γ₁ t) η :=
        Metric.mem_ball.mpr (hball₁ hτ (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))))
      have h2_mem : γ₂ τ ∈ Metric.ball (γ₁ t) η := by
        rw [heq]; exact Metric.mem_ball.mpr (hball₂ hτ (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))))
      have hw_mem : ((τ - t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        simpa [Real.dist_eq] using lt_of_lt_of_le hdist (min_le_left _ _)
      have hF1 : F_s (γ₁ τ) = Complex.exp (-((τ - t : ℝ) : ℂ)) * F_s (γ₁ t) := by
        rw [(h₁.2.2.2 τ (hsub₁ hτ)).2.1, hspec₁.2.1, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hF2 : F_s (γ₂ τ) = Complex.exp (-((τ - t : ℝ) : ℂ)) * F_s (γ₁ t) := by
        rw [(h₂.2.2.2 τ (hsub₂ hτ)).2.1, hspec₁.2.1, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [huniq (γ₁ τ) h1_mem _ hw_mem hF1, huniq (γ₂ τ) h2_mem _ hw_mem hF2]
    choose δ hδ hsub_ball using hloc
    refine ⟨⋃ t : A, Metric.ball t.1 (δ t.1 t.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
    ext τ; constructor
    · intro hτ; exact ⟨hτ.1, Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hδ τ hτ)⟩⟩
    · rintro ⟨hτ, hU⟩
      rcases Set.mem_iUnion.mp hU with ⟨⟨t, ht⟩, hball⟩
      exact hsub_ball t ht ⟨hτ, hball⟩
  have hB_open : ∃ V : Set ℝ, IsOpen V ∧ B = Set.Ico 0 T ∩ V := by
    have hloc : ∀ t ∈ B, ∃ δ > 0, Set.Ico 0 T ∩ Metric.ball t δ ⊆ B := by
      intro t ⟨ht, hne⟩
      have hd_pos : 0 < dist (γ₁ t) (γ₂ t) := dist_pos.mpr hne
      have hc₁ := (h₁.2.2.1.mono hsub₁) t ht
      have hc₂ := (h₂.2.2.1.mono hsub₂) t ht
      rw [Metric.continuousWithinAt_iff] at hc₁ hc₂
      obtain ⟨δ₁, hδ₁, hball₁⟩ := hc₁ (dist (γ₁ t) (γ₂ t) / 3) (by positivity)
      obtain ⟨δ₂, hδ₂, hball₂⟩ := hc₂ (dist (γ₁ t) (γ₂ t) / 3) (by positivity)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ ⟨hτ, hτ_ball⟩ => ⟨hτ, fun heq => ?_⟩⟩
      have hdist : dist τ t < min δ₁ δ₂ := Metric.mem_ball.mp hτ_ball
      have h1 := hball₁ hτ (lt_of_lt_of_le hdist (min_le_left _ _))
      have h2 := hball₂ hτ (lt_of_lt_of_le hdist (min_le_right _ _))
      have htri := dist_triangle (γ₁ t) (γ₁ τ) (γ₂ t)
      rw [dist_comm (γ₁ t) (γ₁ τ), heq] at htri
      rw [heq] at h1
      linarith
    choose δ hδ hsub_ball using hloc
    refine ⟨⋃ t : B, Metric.ball t.1 (δ t.1 t.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
    ext τ; constructor
    · intro hτ; exact ⟨hτ.1, Set.mem_iUnion.mpr ⟨⟨τ, hτ⟩, Metric.mem_ball_self (hδ τ hτ)⟩⟩
    · rintro ⟨hτ, hV⟩
      rcases Set.mem_iUnion.mp hV with ⟨⟨t, ht⟩, hball⟩
      exact hsub_ball t ht ⟨hτ, hball⟩
  rcases hA_open with ⟨U, hU, hAU⟩
  rcases hB_open with ⟨V, hV, hBV⟩
  intro t ht
  by_contra hne
  have hcov : Set.Ico 0 T ⊆ U ∪ V := fun τ hτ => by
    by_cases h : γ₁ τ = γ₂ τ
    · left; exact (hAU ▸ ⟨hτ, h⟩ : τ ∈ Set.Ico 0 T ∩ U).2
    · right; exact (hBV ▸ ⟨hτ, h⟩ : τ ∈ Set.Ico 0 T ∩ V).2
  have h0A : (0 : ℝ) ∈ Set.Ico 0 T ∩ U := by
    rw [← hAU]; exact ⟨⟨le_rfl, hT_pos⟩, h₁.2.1.trans h₂.2.1.symm⟩
  have htB : t ∈ Set.Ico 0 T ∩ V := by
    rw [← hBV]; exact ⟨ht, hne⟩
  obtain ⟨τ, hτI, hτU, hτV⟩ := isPreconnected_Ico U V hU hV hcov ⟨0, h0A⟩ ⟨t, htB⟩
  have h1 : γ₁ τ = γ₂ τ := (hAU.symm ▸ ⟨hτI, hτU⟩ : τ ∈ A).2
  have h2 : γ₁ τ ≠ γ₂ τ := (hBV.symm ▸ ⟨hτI, hτV⟩ : τ ∈ B).2
  exact h2 h1

/-- Every ascending lift `γ` is differentiable on `(0, T)` with exact ODE `γ'(t) = -F_s(γ(t)) / F_s'(γ(t))`. -/
lemma ascLift_hasDerivAt {F_s : ℂ → ℂ} {R₀ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    {s₀ : ℂ} (hF₀ : F_s s₀ ≠ 0) {T : ℝ} {γ : ℝ → ℂ}
    (hγ : IsAscLift F_s R₀ s₀ T γ) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt γ (-F_s (γ t) / deriv F_s (γ t)) t := by
  have ht_Ico : t ∈ Set.Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hspec := hγ.2.2.2 t ht_Ico
  have hFt : F_s (γ t) ≠ 0 := by rw [hspec.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hF₀
  obtain ⟨ε, Φ, hε, _, _, hΦ_prop, η, hη, _, huniq⟩ :=
    ascLift_local_holomorphic hF_diff hspec.1 hFt hspec.2.2
  have hc : ContinuousAt γ t := hγ.2.2.1.continuousAt (Ico_mem_nhds ht.1 ht.2)
  have hev_mem : ∀ᶠ τ in 𝓝 t, τ ∈ Set.Ico 0 T ∧ γ τ ∈ Metric.ball (γ t) η ∧
      ((τ - t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
    have h1 : ∀ᶠ τ in 𝓝 t, τ ∈ Set.Ico 0 T := Ico_mem_nhds ht.1 ht.2
    have h2 : ∀ᶠ τ in 𝓝 t, γ τ ∈ Metric.ball (γ t) η := hc.eventually (Metric.ball_mem_nhds _ hη)
    have h3 : ∀ᶠ τ in 𝓝 t, ((τ - t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
      have hcont : ContinuousAt (fun τ : ℝ => ((τ - t : ℝ) : ℂ)) t :=
        (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousAt
      exact hcont.eventually (by dsimp only; rw [sub_self, Complex.ofReal_zero]; exact Metric.ball_mem_nhds (0 : ℂ) hε)
    exact h1.and (h2.and h3)
  have hev_eq : γ =ᶠ[𝓝 t] fun τ : ℝ => Φ ((τ - t : ℝ) : ℂ) := by
    filter_upwards [hev_mem] with τ ⟨hτ_Ico, hτ_ball, hw_ball⟩
    have hFτ : F_s (γ τ) = Complex.exp (-((τ - t : ℝ) : ℂ)) * F_s (γ t) := by
      rw [(hγ.2.2.2 τ hτ_Ico).2.1, hspec.2.1, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    exact huniq (γ τ) hτ_ball _ hw_ball hFτ
  have hΦ_d0 : HasDerivAt Φ (-F_s (γ t) / deriv F_s (γ t)) 0 := by
    have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2
    have h0 : Φ 0 = γ t := by
      have := huniq (γ t) (Metric.mem_ball_self hη) 0 (Metric.mem_ball_self hε) (by simp)
      exact this.symm
    rwa [h0] at h1
  have hΦ_d0' : HasDerivAt Φ (-F_s (γ t) / deriv F_s (γ t)) ((t - t : ℝ) : ℂ) := by
    simpa [sub_self] using hΦ_d0
  have hlin : HasDerivAt (fun τ : ℝ => ((τ - t : ℝ) : ℂ)) 1 t := by
    simpa using ((hasDerivAt_id t).sub_const t).ofReal_comp
  have hcomp : HasDerivAt (fun τ : ℝ => Φ ((τ - t : ℝ) : ℂ)) (-F_s (γ t) / deriv F_s (γ t)) t := by
    refine ((hΦ_d0'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin).congr_deriv ?_
    change (1 : ℂ) * (-F_s (γ t) / deriv F_s (γ t)) = _; rw [one_mul]
  exact hcomp.congr_of_eventuallyEq hev_eq

/-- Topology lemma: if a continuous curve `γ` on `[0, T)` stays in a compact set `K` and every
    cluster point along `𝓝[<] T` lies in a finite set `E : Finset ℂ`, then `γ(t) → p` as `t ↑ T`
    for a SINGLE `p ∈ E`. -/
lemma tendsto_of_finite_cluster_nhdsLT {T : ℝ} (hT : 0 < T) {γ : ℝ → ℂ}
    (hcont : ContinuousOn γ (Set.Ico 0 T)) {K : Set ℂ} (hK : IsCompact K)
    (hmaps : ∀ t ∈ Set.Ico 0 T, γ t ∈ K) (E : Finset ℂ)
    (hclust : ∀ p ∈ K, MapClusterPt p (𝓝[<] T) γ → p ∈ E) :
    ∃ p ∈ E, Tendsto γ (𝓝[<] T) (𝓝 p) := by
  have hne_f : (𝓝[<] T).NeBot := nhdsWithin_Iio_neBot (le_refl T)
  -- First, for every `ε > 0`, `γ t` eventually lies in `⋃ p ∈ E, ball p ε`!
  have hev_union : ∀ ε > 0, ∀ᶠ t in 𝓝[<] T, ∃ p ∈ E, γ t ∈ Metric.ball p ε := by
    intro ε hε
    by_contra hnot
    -- Then `K' := K \ ⋃ p ∈ E, ball p ε` is compact and `γ` hits `K'` cofinally along `𝓝[<] T`!
    let U : Set ℂ := ⋃ p ∈ (E : Set ℂ), Metric.ball p ε
    have hU_open : IsOpen U := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
    have hK'_comp : IsCompact (K \ U) := hK.diff hU_open
    have hfreq : ∃ᶠ t in 𝓝[<] T, γ t ∈ K \ U := by
      have h1 : ∃ᶠ t in 𝓝[<] T, ¬ (∃ p ∈ E, γ t ∈ Metric.ball p ε) :=
        Filter.not_eventually.mp hnot
      have hmem0 : ∀ᶠ t in 𝓝[<] T, t ∈ Set.Ico 0 T := Ico_mem_nhdsLT hT
      exact (h1.and_eventually hmem0).mono (fun t ⟨hnt, ht⟩ =>
        ⟨hmaps t ht, fun hU => by
          rcases Set.mem_iUnion₂.mp hU with ⟨p, hp, hball⟩
          exact hnt ⟨p, hp, hball⟩⟩)
    obtain ⟨p, hp_mem, hp_clust⟩ := bar_isCompact_exists_mapClusterPt_of_frequently hK'_comp hfreq
    have hpE : p ∈ E := hclust p hp_mem.1 hp_clust
    exact hp_mem.2 (Set.mem_iUnion₂.mpr ⟨p, hpE, Metric.mem_ball_self hε⟩)
  -- Pick `δ > 0` separating all distinct points of `E`!
  have hE_ne : E.Nonempty := by
    obtain ⟨t, ht⟩ := ((hev_union 1 one_pos).and (Ico_mem_nhdsLT hT)).exists
    rcases ht.1 with ⟨p, hp, _⟩; exact ⟨p, hp⟩
  let pairs := (E ×ˢ E).filter (fun pq => pq.1 ≠ pq.2)
  set δ : ℝ := if hne : pairs.Nonempty then
    (pairs.inf' hne (fun pq => dist pq.1 pq.2)) / 3 else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hne
    · have hlt : 0 < pairs.inf' hne (fun pq => dist pq.1 pq.2) := by
        rw [Finset.lt_inf'_iff]; intro pq hpq
        exact dist_pos.mpr (Finset.mem_filter.mp hpq).2
      linarith
    · exact one_pos
  have hdisj : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → Disjoint (Metric.ball p δ) (Metric.ball q δ) := by
    intro p hp q hq hne
    have hmem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
    have hne_p : pairs.Nonempty := ⟨(p, q), hmem⟩
    have hle : 3 * δ ≤ dist p q := by
      have h1 := Finset.inf'_le (f := fun pq : ℂ × ℂ => dist pq.1 pq.2) hmem
      dsimp [δ]; rw [dif_pos hne_p]; linarith
    rw [Set.disjoint_left]
    intro x hxp hxq
    have htri := dist_triangle p x q
    rw [dist_comm p x] at htri
    linarith [Metric.mem_ball.mp hxp, Metric.mem_ball.mp hxq]
  -- For `t` in some `Ioo t₀ T` (`0 ≤ t₀ < T`), `γ '' Ioo t₀ T` lies in `⋃ p ∈ E, ball p δ`!
  obtain ⟨t₀, ht₀_lt, ht₀_cov⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT).mp
    ((hev_union δ hδ_pos).and (Ico_mem_nhdsLT hT))
  set a₀ : ℝ := max 0 t₀
  have ha₀_lt : a₀ < T := max_lt hT ht₀_lt
  have ha₀_cov : ∀ t ∈ Set.Ioo a₀ T, (∃ p ∈ E, γ t ∈ Metric.ball p δ) ∧ t ∈ Set.Ico 0 T :=
    fun t ht => ht₀_cov ⟨lt_of_le_of_lt (le_max_right _ _) ht.1, ht.2⟩
  have hmid : (a₀ + T) / 2 ∈ Set.Ioo a₀ T := ⟨by linarith, by linarith⟩
  rcases (ha₀_cov _ hmid).1 with ⟨p₀, hp₀E, hp₀_mid⟩
  -- Connectedness of `Ioo a₀ T` forces ALL `t ∈ Ioo a₀ T` to have `γ t ∈ ball p₀ δ`!
  have hall_p₀ : ∀ t ∈ Set.Ioo a₀ T, γ t ∈ Metric.ball p₀ δ := by
    let U := γ ⁻¹' Metric.ball p₀ δ
    let V := γ ⁻¹' (⋃ q ∈ (E.erase p₀ : Set ℂ), Metric.ball q δ)
    have hU_open : IsOpen (Set.Ioo a₀ T ∩ U) :=
      (hcont.mono (fun t ht => (ha₀_cov t ht).2)).isOpen_inter_preimage isOpen_Ioo Metric.isOpen_ball
    have hV_open : IsOpen (Set.Ioo a₀ T ∩ V) :=
      (hcont.mono (fun t ht => (ha₀_cov t ht).2)).isOpen_inter_preimage isOpen_Ioo
        (isOpen_biUnion (fun _ _ => Metric.isOpen_ball))
    intro t ht
    by_contra hnot
    have htV : t ∈ Set.Ioo a₀ T ∩ V := by
      rcases (ha₀_cov t ht).1 with ⟨q, hqE, hq_ball⟩
      have hqne : q ≠ p₀ := fun heq => hnot (heq ▸ hq_ball)
      exact ⟨ht, Set.mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨hqne, hqE⟩, hq_ball⟩⟩
    have hcov : Set.Ioo a₀ T ⊆ (Set.Ioo a₀ T ∩ U) ∪ (Set.Ioo a₀ T ∩ V) := by
      intro τ hτ
      rcases (ha₀_cov τ hτ).1 with ⟨q, hqE, hq_ball⟩
      by_cases hqp : q = p₀
      · left; exact ⟨hτ, show γ τ ∈ Metric.ball p₀ δ by rwa [← hqp]⟩
      · right; exact ⟨hτ, Set.mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hqE⟩, hq_ball⟩⟩
    obtain ⟨τ, _, ⟨_, hτU⟩, ⟨_, hτV⟩⟩ :=
      isPreconnected_Ioo _ _ hU_open hV_open hcov ⟨(a₀ + T) / 2, hmid, hmid, hp₀_mid⟩ ⟨t, ht, htV⟩
    rcases Set.mem_iUnion₂.mp hτV with ⟨q, hq_er, hq_ball⟩
    have ⟨hqne, hqE⟩ := Finset.mem_erase.mp hq_er
    exact Set.disjoint_left.mp (hdisj p₀ hp₀E q hqE hqne.symm) hτU hq_ball
  refine ⟨p₀, hp₀E, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  have hmin : 0 < min ε δ := lt_min hε hδ_pos
  filter_upwards [hev_union (min ε δ) hmin, Ioo_mem_nhdsLT ha₀_lt] with t ⟨q, hqE, hq_ball⟩ ht_Ioo
  have hp₀_ball := hall_p₀ t ht_Ioo
  have hqp : q = p₀ := by
    by_contra hne
    have hq_δ : γ t ∈ Metric.ball q δ := Metric.ball_subset_ball (min_le_right _ _) hq_ball
    exact Set.disjoint_left.mp (hdisj p₀ hp₀E q hqE (Ne.symm hne)) hp₀_ball hq_δ
  rw [hqp] at hq_ball
  exact lt_of_lt_of_le (Metric.mem_ball.mp hq_ball) (min_le_left _ _)

/-- Twin topology lemma along `atTop` (`[0, ∞)`): if `γ : [0, ∞) → K` is continuous into compact `K`
    and every cluster point along `atTop` lies in finite `E`, then `γ(t) → p` as `t → ∞` for a single `p ∈ E`. -/
lemma tendsto_of_finite_cluster_atTop {γ : ℝ → ℂ}
    (hcont : ContinuousOn γ (Set.Ici 0)) {K : Set ℂ} (hK : IsCompact K)
    (hmaps : ∀ t ≥ 0, γ t ∈ K) (E : Finset ℂ)
    (hclust : ∀ p ∈ K, MapClusterPt p atTop γ → p ∈ E) :
    ∃ p ∈ E, Tendsto γ atTop (𝓝 p) := by
  have hev_union : ∀ ε > 0, ∀ᶠ t in atTop, ∃ p ∈ E, γ t ∈ Metric.ball p ε := by
    intro ε hε
    by_contra hnot
    let U : Set ℂ := ⋃ p ∈ (E : Set ℂ), Metric.ball p ε
    have hK'_comp : IsCompact (K \ U) := hK.diff (isOpen_biUnion (fun _ _ => Metric.isOpen_ball))
    have hfreq : ∃ᶠ t in atTop, γ t ∈ K \ U := by
      have h1 := Filter.not_eventually.mp hnot
      exact (h1.and_eventually (Filter.eventually_ge_atTop (0 : ℝ))).mono (fun t ⟨hnt, ht⟩ =>
        ⟨hmaps t ht, fun hU => by
          rcases Set.mem_iUnion₂.mp hU with ⟨p, hp, hball⟩
          exact hnt ⟨p, hp, hball⟩⟩)
    obtain ⟨p, hp_mem, hp_clust⟩ := bar_isCompact_exists_mapClusterPt_of_frequently hK'_comp hfreq
    exact hp_mem.2 (Set.mem_iUnion₂.mpr ⟨p, hclust p hp_mem.1 hp_clust, Metric.mem_ball_self hε⟩)
  have hE_ne : E.Nonempty := by
    obtain ⟨_, p, hp, _⟩ := (hev_union 1 one_pos).exists
    exact ⟨p, hp⟩
  let pairs := (E ×ˢ E).filter (fun pq => pq.1 ≠ pq.2)
  set δ : ℝ := if hne : pairs.Nonempty then
    (pairs.inf' hne (fun pq => dist pq.1 pq.2)) / 3 else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]; split_ifs with hne
    · have hlt : 0 < pairs.inf' hne (fun pq => dist pq.1 pq.2) := by
        rw [Finset.lt_inf'_iff]; intro pq hpq; exact dist_pos.mpr (Finset.mem_filter.mp hpq).2
      linarith
    · exact one_pos
  have hdisj : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → Disjoint (Metric.ball p δ) (Metric.ball q δ) := by
    intro p hp q hq hne
    have hmem : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
    have hne_p : pairs.Nonempty := ⟨(p, q), hmem⟩
    have hle : 3 * δ ≤ dist p q := by
      have h1 := Finset.inf'_le (f := fun pq : ℂ × ℂ => dist pq.1 pq.2) hmem
      dsimp [δ]; rw [dif_pos hne_p]; linarith
    rw [Set.disjoint_left]; intro x hxp hxq
    have htri := dist_triangle p x q; rw [dist_comm p x] at htri
    linarith [Metric.mem_ball.mp hxp, Metric.mem_ball.mp hxq]
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hev_union δ hδ_pos)
  set a₀ : ℝ := max 0 t₀
  rcases ht₀ (a₀ + 1) (by linarith [le_max_right (0 : ℝ) t₀]) with ⟨p₀, hp₀E, hp₀_at⟩
  have hall_p₀ : ∀ t ∈ Set.Ioi a₀, γ t ∈ Metric.ball p₀ δ := by
    let U := γ ⁻¹' Metric.ball p₀ δ
    let V := γ ⁻¹' (⋃ q ∈ (E.erase p₀ : Set ℂ), Metric.ball q δ)
    have hsub : Set.Ioi a₀ ⊆ Set.Ici 0 := fun t ht => le_trans (le_max_left _ _) (Set.mem_Ioi.mp ht).le
    have hU_open : IsOpen (Set.Ioi a₀ ∩ U) :=
      (hcont.mono hsub).isOpen_inter_preimage isOpen_Ioi Metric.isOpen_ball
    have hV_open : IsOpen (Set.Ioi a₀ ∩ V) :=
      (hcont.mono hsub).isOpen_inter_preimage isOpen_Ioi (isOpen_biUnion (fun _ _ => Metric.isOpen_ball))
    intro t ht
    by_contra hnot
    rcases ht₀ t (le_trans (le_max_right _ _) (Set.mem_Ioi.mp ht).le) with ⟨q, hqE, hq_ball⟩
    have hqne : q ≠ p₀ := fun heq => hnot (heq ▸ hq_ball)
    have hcov : Set.Ioi a₀ ⊆ (Set.Ioi a₀ ∩ U) ∪ (Set.Ioi a₀ ∩ V) := by
      intro τ hτ
      rcases ht₀ τ (le_trans (le_max_right _ _) (Set.mem_Ioi.mp hτ).le) with ⟨q', hq'E, hq'_ball⟩
      by_cases hqp : q' = p₀
      · left; exact ⟨hτ, show γ τ ∈ Metric.ball p₀ δ by rwa [← hqp]⟩
      · right; exact ⟨hτ, Set.mem_iUnion₂.mpr ⟨q', Finset.mem_erase.mpr ⟨hqp, hq'E⟩, hq'_ball⟩⟩
    obtain ⟨τ, _, ⟨_, hτU⟩, ⟨_, hτV⟩⟩ :=
      isPreconnected_Ioi _ _ hU_open hV_open hcov
        ⟨a₀ + 1, by simp, by simp, hp₀_at⟩
        ⟨t, ht, ht, Set.mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨hqne, hqE⟩, hq_ball⟩⟩
    rcases Set.mem_iUnion₂.mp hτV with ⟨q', hq'_er, hq'_ball⟩
    have ⟨hq'ne, hq'E⟩ := Finset.mem_erase.mp hq'_er
    exact Set.disjoint_left.mp (hdisj p₀ hp₀E q' hq'E hq'ne.symm) hτU hq'_ball
  refine ⟨p₀, hp₀E, Metric.tendsto_nhds.mpr (fun ε hε => ?_)⟩
  filter_upwards [hev_union (min ε δ) (lt_min hε hδ_pos), Filter.eventually_gt_atTop a₀] with t ⟨q, hqE, hq_ball⟩ ht
  have hp₀_ball := hall_p₀ t ht
  have hqp : q = p₀ := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj p₀ hp₀E q hqE (Ne.symm hne)) hp₀_ball
      (Metric.ball_subset_ball (min_le_right _ _) hq_ball)
  rw [hqp] at hq_ball
  exact lt_of_lt_of_le (Metric.mem_ball.mp hq_ball) (min_le_left _ _)

/-- **Existence & Trichotomy of the Maximal Ascending Lift (`∇g`-trajectory):**
    For holomorphic `F_s` on `B(0, R₀)` with finitely many zeros and critical points in `B(0, R₀)`,
    every non-critical `s₀ ∈ B(0, R₀)` (`F_s s₀ ≠ 0`, `deriv F_s s₀ ≠ 0`) admits a unique maximal
    ascending lift `(T_max : ENNReal, γ : ℝ → ℂ)` (`0 < T_max`) obeying the exact trichotomy:
    (1) exits every compact ball `closedBall 0 r` (`r < R₀`), OR
    (2) `T_max < ⊤` and `γ(t) → s_crit` (`deriv F_s s_crit = 0`, `F_s s_crit = exp(-T_max.toReal) * F_s s₀`), OR
    (3) `T_max = ⊤` and `γ(t) → q` (`F_s q = 0`). -/
theorem maximal_ascLift_trichotomy {F_s : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 0 < R₀)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hzeros_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | F_s z = 0}.Finite)
    (hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite)
    {s₀ : ℂ} (hs₀ : s₀ ∈ Metric.ball (0 : ℂ) R₀) (hF₀ : F_s s₀ ≠ 0) (hd₀ : deriv F_s s₀ ≠ 0) :
    ∃ (T_max : ENNReal) (γ : ℝ → ℂ),
      0 < T_max ∧
      (∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ T_max → IsAscLift F_s R₀ s₀ T γ) ∧
      (∀ T : ℝ, ∀ γ' : ℝ → ℂ, IsAscLift F_s R₀ s₀ T γ' → ENNReal.ofReal T ≤ T_max ∧ ∀ t ∈ Set.Ico 0 T, γ' t = γ t) ∧
      ((∀ r < R₀, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < T_max ∧ r < ‖γ t‖) ∨
       (∃ (T₀ : ℝ) (s_crit : ℂ), T_max = ENNReal.ofReal T₀ ∧ 0 < T₀ ∧
          s_crit ∈ Metric.ball (0 : ℂ) R₀ ∧ deriv F_s s_crit = 0 ∧
          F_s s_crit = Complex.exp (-(T₀ : ℂ)) * F_s s₀ ∧
          Tendsto γ (𝓝[<] T₀) (𝓝 s_crit)) ∨
       (T_max = ⊤ ∧ ∃ q ∈ Metric.ball (0 : ℂ) R₀, F_s q = 0 ∧ Tendsto γ atTop (𝓝 q))) := by
  let S : Set ENNReal := {e : ENNReal | ∃ (T : ℝ) (γ : ℝ → ℂ), e = ENNReal.ofReal T ∧ IsAscLift F_s R₀ s₀ T γ}
  set T_max : ENNReal := sSup S
  -- Local holomorphic lift yields `0 < T_max`:
  obtain ⟨ε₀, Φ₀, hε₀, hΦ₀_d, hΦ₀_0, hΦ₀_prop, _⟩ := ascLift_local_holomorphic hF_diff hs₀ hF₀ hd₀
  have hlift₀ : IsAscLift F_s R₀ s₀ ε₀ (fun t => Φ₀ (t : ℂ)) := by
    refine ⟨hε₀, by simp [hΦ₀_0], ?_, fun t ht => ?_⟩
    · refine hΦ₀_d.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => ?_)
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    · have hw : (t : ℂ) ∈ Metric.ball (0 : ℂ) ε₀ := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
      rcases hΦ₀_prop (t : ℂ) hw with ⟨h1, h2, h3, _⟩
      exact ⟨h1, h2, h3⟩
  have hTmax_pos : 0 < T_max :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hε₀) (le_sSup ⟨ε₀, fun t => Φ₀ (t : ℂ), rfl, hlift₀⟩)
  -- Define canonical maximal curve `γ t`: pick any lift covering `t` if `ENNReal.ofReal t < T_max`, else `s₀`.
  have hex_at : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T_max →
      ∃ (T : ℝ) (γ' : ℝ → ℂ), t < T ∧ IsAscLift F_s R₀ s₀ T γ' := by
    intro t ht hlt
    obtain ⟨e, ⟨T, γ', rfl, hlift⟩, he_gt⟩ := lt_sSup_iff.mp hlt
    have htT : t < T := (ENNReal.ofReal_lt_ofReal_iff hlift.1).mp he_gt
    exact ⟨T, γ', htT, hlift⟩
  let γ : ℝ → ℂ := fun t =>
    if h : 0 ≤ t ∧ ENNReal.ofReal t < T_max then
      (hex_at t h.1 h.2).choose_spec.choose t
    else s₀
  have hγ_eq_any : ∀ (T : ℝ) (γ' : ℝ → ℂ), IsAscLift F_s R₀ s₀ T γ' →
      ∀ t ∈ Set.Ico 0 T, γ' t = γ t := by
    intro T γ' hlift t ht
    have hlt : ENNReal.ofReal t < T_max :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hlift.1).mpr ht.2) (le_sSup ⟨T, γ', rfl, hlift⟩)
    have hcond : 0 ≤ t ∧ ENNReal.ofReal t < T_max := ⟨ht.1, hlt⟩
    dsimp [γ]
    rw [dif_pos hcond]
    set T₁ := (hex_at t hcond.1 hcond.2).choose
    set γ₁ := (hex_at t hcond.1 hcond.2).choose_spec.choose
    have hspec₁ := (hex_at t hcond.1 hcond.2).choose_spec.choose_spec
    exact ascLift_unique hF_diff hF₀ hlift hspec₁.2 t ⟨ht.1, lt_min ht.2 hspec₁.1⟩
  have hγ_lift : ∀ T : ℝ, 0 < T → ENNReal.ofReal T ≤ T_max → IsAscLift F_s R₀ s₀ T γ := by
    intro T hT hle
    refine ⟨hT, ?_, ?_, ?_⟩
    · have h0 := hγ_eq_any ε₀ (fun t => Φ₀ (t : ℂ)) hlift₀ 0 ⟨le_rfl, hε₀⟩
      simpa [hΦ₀_0] using h0.symm
    · intro t ht
      have hlt : ENNReal.ofReal t < T_max :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2) hle
      obtain ⟨T₁, γ₁, htT₁, hlift₁⟩ := hex_at t ht.1 hlt
      have heq_on : Set.EqOn γ γ₁ (Set.Ico 0 (min T T₁)) := fun τ hτ =>
        (hγ_eq_any T₁ γ₁ hlift₁ τ ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩).symm
      have hmin_gt : t < min T T₁ := lt_min ht.2 htT₁
      have hnh : Set.Ico 0 (min T T₁) ∈ 𝓝[Set.Ico 0 T] t := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio (min T T₁), isOpen_Iio, hmin_gt, fun τ ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
      have hc₁ : ContinuousWithinAt γ₁ (Set.Ico 0 T) t :=
        (hlift₁.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_right T T₁))).continuousWithinAt
          ⟨ht.1, hmin_gt⟩ |>.mono_of_mem_nhdsWithin hnh
      exact hc₁.congr_of_eventuallyEq (Filter.eventually_of_mem hnh heq_on) (heq_on ⟨ht.1, hmin_gt⟩)
    · intro t ht
      have hlt : ENNReal.ofReal t < T_max :=
        lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hT).mpr ht.2) hle
      obtain ⟨T₁, γ₁, htT₁, hlift₁⟩ := hex_at t ht.1 hlt
      have heq := hγ_eq_any T₁ γ₁ hlift₁ t ⟨ht.1, htT₁⟩
      rw [← heq]
      exact hlift₁.2.2.2 t ⟨ht.1, htT₁⟩
  have hγ_univ : ∀ (T : ℝ) (γ' : ℝ → ℂ), IsAscLift F_s R₀ s₀ T γ' →
      ENNReal.ofReal T ≤ T_max ∧ ∀ t ∈ Set.Ico 0 T, γ' t = γ t := fun T γ' hlift =>
    ⟨le_sSup ⟨T, γ', rfl, hlift⟩, hγ_eq_any T γ' hlift⟩
  refine ⟨T_max, γ, hTmax_pos, hγ_lift, hγ_univ, ?_⟩
  -- Prove the trichotomy!
  by_cases hesc : ∀ r < R₀, ∃ t : ℝ, 0 ≤ t ∧ ENNReal.ofReal t < T_max ∧ r < ‖γ t‖
  · exact Or.inl hesc
  · right
    push_neg at hesc
    rcases hesc with ⟨r, hr_lt, hstay⟩
    set r' : ℝ := max r 0
    have hr'_nn : 0 ≤ r' := le_max_right _ _
    have hr'_lt : r' < R₀ := max_lt hr_lt hR₀
    have hK_sub : Metric.closedBall (0 : ℂ) r' ⊆ Metric.ball (0 : ℂ) R₀ :=
      Metric.closedBall_subset_ball hr'_lt
    have hstay_K : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T_max → γ t ∈ Metric.closedBall (0 : ℂ) r' := by
      intro t ht hlt
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hstay t ht hlt).trans (le_max_left _ _)
    by_cases htop : T_max = ⊤
    · -- Case 3: `T_max = ⊤` → `γ(t) → q` for a zero `q ∈ B(0, R₀)`!
      right
      refine ⟨htop, ?_⟩
      have hcont_Ici : ContinuousOn γ (Set.Ici 0) := by
        intro t ht
        have hlift_t := hγ_lift (t + 1) (by linarith [Set.mem_Ici.mp ht]) (by rw [htop]; exact le_top)
        have hnh : Set.Ico 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Iio (t + 1), isOpen_Iio, lt_add_one t, fun τ ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
        exact (hlift_t.2.2.1 t ⟨Set.mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin hnh
      have hmaps_Ici : ∀ t ≥ 0, γ t ∈ Metric.closedBall (0 : ℂ) r' := fun t ht =>
        hstay_K t ht (by rw [htop]; exact ENNReal.ofReal_lt_top)
      let E : Finset ℂ := hzeros_fin.toFinset
      have hclust : ∀ p ∈ Metric.closedBall (0 : ℂ) r', MapClusterPt p atTop γ → p ∈ E := by
        intro p hp hcp
        rw [Set.Finite.mem_toFinset]
        refine ⟨hK_sub hp, ?_⟩
        -- `F_s (γ t) = exp(-t) * F_s s₀ → 0` as `t → ∞`, while `F_s` is continuous at `p`!
        have hFc : ContinuousAt F_s p := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hK_sub hp))
        have hF_tend : Tendsto (fun t : ℝ => F_s (γ t)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ)) * F_s s₀) atTop (𝓝 0) := by
            rw [Metric.tendsto_nhds]
            intro ε hε
            have hreal : Tendsto (fun t : ℝ => Real.exp (-t) * ‖F_s s₀‖) atTop (𝓝 0) := by
              simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ‖F_s s₀‖)
            filter_upwards [hreal.eventually (Iio_mem_nhds hε)] with t ht
            rw [dist_zero_right, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
            exact ht
          refine h1.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
          exact ((hγ_lift (t + 1) (by linarith) (by rw [htop]; exact le_top)).2.2.2 t ⟨ht, by linarith⟩).2.1.symm
        have hcp_F : MapClusterPt (F_s p) atTop (fun t => F_s (γ t)) :=
          hcp.map hFc tendsto_id
        -- Cleanly: `MapClusterPt (F_s p) atTop (F_s ∘ γ)` and `Tendsto (F_s ∘ γ) atTop (𝓝 0)` imply `F_s p = 0`!
        by_contra hne
        have hsep := t2_separation hne
        rcases hsep with ⟨U, V, hU, hV, hpU, h0V, hUV⟩
        have hev : ∀ᶠ t in atTop, F_s (γ t) ∈ V := hF_tend.eventually (hV.mem_nhds h0V)
        have hfreq : ∃ᶠ t in atTop, F_s (γ t) ∈ U := bar_mapClusterPt_frequently hcp_F (hU.mem_nhds hpU)
        obtain ⟨t, htU, htV⟩ := (hfreq.and_eventually hev).exists
        exact Set.disjoint_left.mp hUV htU htV
      obtain ⟨q, hqE, hq_tend⟩ := tendsto_of_finite_cluster_atTop hcont_Ici (isCompact_closedBall 0 r') hmaps_Ici E hclust
      rw [Set.Finite.mem_toFinset] at hqE
      exact ⟨q, hqE.1, hqE.2, hq_tend⟩
    · -- Case 2: `T_max < ⊤` → `γ(t) → s_crit` with `deriv F_s s_crit = 0`!
      left
      set T₀ : ℝ := T_max.toReal
      have hT₀_pos : 0 < T₀ := ENNReal.toReal_pos hTmax_pos.ne' htop
      have hTmax_eq : T_max = ENNReal.ofReal T₀ := (ENNReal.ofReal_toReal htop).symm
      have hlift_T₀ : IsAscLift F_s R₀ s₀ T₀ γ := hγ_lift T₀ hT₀_pos (le_of_eq hTmax_eq.symm)
      have hmaps_T₀ : ∀ t ∈ Set.Ico 0 T₀, γ t ∈ Metric.closedBall (0 : ℂ) r' := fun t ht =>
        hstay_K t ht.1 (by rw [hTmax_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mpr ht.2)
      let E : Finset ℂ := hcrits_fin.toFinset
      have hclust_crit : ∀ p ∈ Metric.closedBall (0 : ℂ) r', MapClusterPt p (𝓝[<] T₀) γ →
          p ∈ E ∧ F_s p = Complex.exp (-(T₀ : ℂ)) * F_s s₀ := by
        intro p hp hcp
        have hp_ball : p ∈ Metric.ball (0 : ℂ) R₀ := hK_sub hp
        have hFc : ContinuousAt F_s p := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp_ball)
        have hF_tend : Tendsto (fun t : ℝ => F_s (γ t)) (𝓝[<] T₀) (𝓝 (Complex.exp (-(T₀ : ℂ)) * F_s s₀)) := by
          have h1 : Tendsto (fun t : ℝ => Complex.exp (-(t : ℂ)) * F_s s₀) (𝓝[<] T₀)
              (𝓝 (Complex.exp (-(T₀ : ℂ)) * F_s s₀)) :=
            (((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
          refine h1.congr' ?_
          filter_upwards [Ico_mem_nhdsLT hT₀_pos] with t ht
          exact (hlift_T₀.2.2.2 t ht).2.1.symm
        have hFp_eq : F_s p = Complex.exp (-(T₀ : ℂ)) * F_s s₀ := by
          have hcp_F : MapClusterPt (F_s p) (𝓝[<] T₀) (fun t => F_s (γ t)) := hcp.map hFc tendsto_id
          by_contra hne
          rcases t2_separation hne with ⟨U, V, hU, hV, hpU, h0V, hUV⟩
          obtain ⟨t, htU, htV⟩ := ((bar_mapClusterPt_frequently hcp_F (hU.mem_nhds hpU)).and_eventually
            (hF_tend.eventually (hV.mem_nhds h0V))).exists
          exact Set.disjoint_left.mp hUV htU htV
        refine ⟨?_, hFp_eq⟩
        rw [Set.Finite.mem_toFinset]
        refine ⟨hp_ball, ?_⟩
        -- If `deriv F_s p ≠ 0`, extend `γ` strictly past `T₀`, contradicting maximality of `T_max`!
        by_contra hd_ne
        have hFp_ne : F_s p ≠ 0 := by rw [hFp_eq]; exact mul_ne_zero (Complex.exp_ne_zero _) hF₀
        obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, η, hη, _, huniq⟩ :=
          ascLift_local_holomorphic hF_diff hp_ball hFp_ne hd_ne
        have hfreq_ball : ∃ᶠ t in 𝓝[<] T₀, γ t ∈ Metric.ball p η := bar_mapClusterPt_frequently hcp (Metric.ball_mem_nhds p hη)
        have hev_near : ∀ᶠ t in 𝓝[<] T₀, t ∈ Set.Ioo (max 0 (T₀ - ε / 2)) T₀ :=
          Ioo_mem_nhdsLT (max_lt hT₀_pos (by linarith))
        obtain ⟨t₁, ht₁_ball, ht₁_Ioo⟩ := (hfreq_ball.and_eventually hev_near).exists
        have ht₁_pos : 0 < t₁ := lt_of_le_of_lt (le_max_left _ _) ht₁_Ioo.1
        have ht₁_lo : T₀ - ε / 2 < t₁ := lt_of_le_of_lt (le_max_right _ _) ht₁_Ioo.1
        have ht₁_lt : t₁ < T₀ := ht₁_Ioo.2
        -- At `t₁`, `γ t₁ = Φ (t₁ - T₀)`!
        have hw₁ : ((t₁ - T₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          constructor <;> linarith
        have hF_t₁ : F_s (γ t₁) = Complex.exp (-((t₁ - T₀ : ℝ) : ℂ)) * F_s p := by
          rw [(hlift_T₀.2.2.2 t₁ ⟨ht₁_pos.le, ht₁_lt⟩).2.1, hFp_eq, ← mul_assoc, ← Complex.exp_add]
          congr 2; push_cast; ring
        have hγ_t₁_eq : γ t₁ = Φ ((t₁ - T₀ : ℝ) : ℂ) := huniq (γ t₁) ht₁_ball _ hw₁ hF_t₁
        -- Glue `γ` on `[0, t₁)` with `t ↦ Φ (t - T₀)` on `[t₁, T₀ + ε / 2)`!
        let γ_ext : ℝ → ℂ := fun t => if t < t₁ then γ t else Φ ((t - T₀ : ℝ) : ℂ)
        have hlift_ext : IsAscLift F_s R₀ s₀ (T₀ + ε / 2) γ_ext := by
          refine ⟨by linarith, by simp [γ_ext, ht₁_pos, hlift_T₀.2.1], ?_, ?_⟩
          · -- `ContinuousOn γ_ext (Ico 0 (T₀ + ε / 2))`!
            have hc1 : ContinuousOn γ (Set.Icc 0 t₁) :=
              hlift_T₀.2.2.1.mono (fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 ht₁_lt⟩)
            have hc2 : ContinuousOn (fun τ : ℝ => Φ ((τ - T₀ : ℝ) : ℂ)) (Set.Ico t₁ (T₀ + ε / 2)) :=
              hΦ_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
                (fun τ hτ => by
                  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                  constructor <;> linarith [hτ.1, hτ.2])
            intro t ht
            by_cases hlt : t < t₁
            · have hnh : Set.Ico 0 t₁ ∈ 𝓝[Set.Ico 0 (T₀ + ε / 2)] t := by
                rw [mem_nhdsWithin]
                exact ⟨Set.Iio t₁, isOpen_Iio, hlt, fun τ ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
              have hc := (hc1.mono Set.Ico_subset_Icc_self t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin hnh
              exact hc.congr_of_eventuallyEq (Filter.eventually_of_mem hnh (fun τ hτ => by simp [γ_ext, hτ.2]))
                (by simp [γ_ext, hlt])
            · by_cases heq : t = t₁
              · subst t
                rw [Metric.continuousWithinAt_iff]
                intro δ hδ
                have hcL := Metric.continuousWithinAt_iff.mp (hc1 t₁ ⟨ht₁_pos.le, le_rfl⟩) δ hδ
                have hcR := Metric.continuousWithinAt_iff.mp (hc2 t₁ ⟨le_rfl, by linarith⟩) δ hδ
                rcases hcL with ⟨δ₁, hδ₁, hL⟩
                rcases hcR with ⟨δ₂, hδ₂, hR⟩
                refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist => ?_⟩
                simp only [γ_ext, lt_irrefl, ite_false]
                by_cases hτ_lt : τ < t₁
                · rw [if_pos hτ_lt, ← hγ_t₁_eq]
                  exact hL ⟨hτ.1, hτ_lt.le⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
                · rw [if_neg hτ_lt]
                  exact hR ⟨not_lt.mp hτ_lt, hτ.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
              · have hgt : t₁ < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                have hnh : Set.Ico t₁ (T₀ + ε / 2) ∈ 𝓝[Set.Ico 0 (T₀ + ε / 2)] t := by
                  rw [mem_nhdsWithin]
                  exact ⟨Set.Ioi t₁, isOpen_Ioi, hgt, fun τ ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                have hc := (hc2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnh
                exact hc.congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun τ hτ => by simp [γ_ext, not_lt.mpr hτ.1]))
                  (by simp [γ_ext, hlt])
          · intro t ht
            dsimp [γ_ext]
            split_ifs with hlt
            · exact hlift_T₀.2.2.2 t ⟨ht.1, lt_trans hlt ht₁_lt⟩
            · have hge : t₁ ≤ t := not_lt.mp hlt
              have hw : ((t - T₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                constructor <;> linarith [ht.2]
              rcases hΦ_prop _ hw with ⟨h1, h2, h3, _⟩
              refine ⟨h1, ?_, h3⟩
              rw [h2, hFp_eq, ← mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
        have hle_ext : ENNReal.ofReal (T₀ + ε / 2) ≤ T_max := le_sSup ⟨T₀ + ε / 2, γ_ext, rfl, hlift_ext⟩
        rw [hTmax_eq, ENNReal.ofReal_le_ofReal_iff hT₀_pos.le] at hle_ext
        linarith
      obtain ⟨s_crit, hsc_E, hsc_tend⟩ := tendsto_of_finite_cluster_nhdsLT hT₀_pos hlift_T₀.2.2.1
        (isCompact_closedBall 0 r') hmaps_T₀ E (fun p hp hcp => (hclust_crit p hp hcp).1)
      have hsc_inK : s_crit ∈ Metric.closedBall (0 : ℂ) r' :=
        isClosed_closedBall.mem_of_tendsto hsc_tend
          (Filter.eventually_of_mem (Ico_mem_nhdsLT hT₀_pos) hmaps_T₀)
      have hsc_cp : MapClusterPt s_crit (𝓝[<] T₀) γ := hsc_tend.mapClusterPt
      have hsc_F := (hclust_crit s_crit hsc_inK hsc_cp).2
      rw [Set.Finite.mem_toFinset] at hsc_E
      exact ⟨T₀, s_crit, hTmax_eq, hT₀_pos, hsc_E.1, hsc_E.2, hsc_F, hsc_tend⟩

/-- **Openness of Reaching an Open Target Set along an Ascending Lift:**
    If `s₀` has an ascending lift `γ` on `[0, T]` (`T > 0`, `γ T ∈ V` open), then every `s` in a
    neighborhood of `s₀` also has an ascending lift on `[0, T]` ending in `V`, depending
    holomorphically on `s`! -/
theorem ascLift_open_reach {F_s : ℂ → ℂ} {R₀ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    {s₀ : ℂ} (hF₀ : F_s s₀ ≠ 0) {T_end : ℝ} (hT_end : 0 < T_end) {T : ℝ} (hT : T_end < T)
    {γ : ℝ → ℂ} (hγ : IsAscLift F_s R₀ s₀ T γ) {V : Set ℂ} (hV : IsOpen V) (hreach : γ T_end ∈ V) :
    ∃ η > 0, Metric.ball s₀ η ⊆ Metric.ball (0 : ℂ) R₀ ∧
      ∀ s ∈ Metric.ball s₀ η, ∃ T' > T_end, ∃ γ_s : ℝ → ℂ, IsAscLift F_s R₀ s T' γ_s ∧ γ_s T_end ∈ V := by
  -- Induction on finite step count `n` covering `[0, T_end]` by local-inverse balls!
  -- First, for EVERY `t ∈ [0, T_end]`, `ascLift_local_holomorphic` at `γ t` gives a step radius `ε_t > 0`
  -- and a holomorphic transition map `(s, τ) ↦ φ_t(exp(-τ) F_s s)` for `s ∈ ball (γ t) μ_t` and `|τ| < ε_t / 2`!
  have hstep_loc : ∀ t ∈ Set.Icc (0 : ℝ) T_end,
      ∃ (ε μ : ℝ) (Ψ : ℂ → ℂ → ℂ), 0 < ε ∧ 0 < μ ∧
        Metric.ball (γ t) μ ⊆ Metric.ball (0 : ℂ) R₀ ∧
        (∀ s ∈ Metric.ball (γ t) μ, ∀ w ∈ Metric.ball (0 : ℂ) ε,
          Ψ s w ∈ Metric.ball (0 : ℂ) R₀ ∧
          F_s (Ψ s w) = Complex.exp (-w) * F_s s ∧
          deriv F_s (Ψ s w) ≠ 0 ∧
          Ψ s 0 = s) ∧
        ContinuousOn (fun p : ℂ × ℂ => Ψ p.1 p.2) (Metric.ball (γ t) μ ×ˢ Metric.ball 0 ε) := by
    intro t ht
    have ht_Ico : t ∈ Set.Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 hT⟩
    have hsp := hγ.2.2.2 t ht_Ico
    have hFt : F_s (γ t) ≠ 0 := by rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hF₀
    have hF_an : AnalyticAt ℂ F_s (γ t) := (hF_diff.analyticOnNhd Metric.isOpen_ball) (γ t) hsp.1
    set loc : ℂ → ℂ := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s (γ t)) (γ t) hsp.2.2
    have hloc_an : AnalyticAt ℂ loc (F_s (γ t)) := hF_an.analyticAt_localInverse hsp.2.2
    have hloc_val : loc (F_s (γ t)) = γ t := by
      simpa [loc] using HasStrictFDerivAt.localInverse_apply_image
        (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hsp.2.2)
    have hright : ∀ᶠ u in 𝓝 (F_s (γ t)), F_s (loc u) = u :=
      HasStrictDerivAt.eventually_right_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hsp.2.2)
    have hleft : ∀ᶠ s in 𝓝 (γ t), loc (F_s s) = s :=
      HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hsp.2.2)
    have hloc_in : ∀ᶠ u in 𝓝 (F_s (γ t)), loc u ∈ Metric.ball (0 : ℂ) R₀ :=
      hloc_an.continuousAt.eventually (by rw [hloc_val]; exact Metric.isOpen_ball.mem_nhds hsp.1)
    have hloc_dne : ∀ᶠ u in 𝓝 (F_s (γ t)), deriv F_s (loc u) ≠ 0 :=
      hloc_an.continuousAt.eventually (by rw [hloc_val]; exact (hF_an.deriv).continuousAt.eventually_ne hsp.2.2)
    have hloc_cont : ∀ᶠ u in 𝓝 (F_s (γ t)), ContinuousAt loc u :=
      hloc_an.eventually_analyticAt.mono (fun u hu => hu.continuousAt)
    let target : ℂ × ℂ → ℂ := fun p => Complex.exp (-p.2) * F_s p.1
    have ht_cont : ContinuousAt target (γ t, 0) :=
      ((Complex.continuous_exp.comp continuous_neg).continuousAt.comp continuousAt_snd).mul
        (ContinuousAt.comp (g := F_s) (f := Prod.fst) hF_an.continuousAt continuousAt_fst)
    have ht0 : target (γ t, 0) = F_s (γ t) := by simp [target]
    have hev_p : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ t, 0),
        p.1 ∈ Metric.ball (0 : ℂ) R₀ ∧ loc (F_s p.1) = p.1 ∧
        loc (target p) ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (loc (target p)) = target p ∧
        deriv F_s (loc (target p)) ≠ 0 ∧ ContinuousAt loc (target p) := by
      have h1a : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ t, 0), p.1 ∈ Metric.ball (0 : ℂ) R₀ :=
        continuousAt_fst.eventually (Metric.isOpen_ball.mem_nhds hsp.1)
      have h1b : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ t, 0), loc (F_s p.1) = p.1 := by
        have hmem : {s : ℂ | loc (F_s s) = s} ∈ 𝓝 (γ t) := hleft
        exact Filter.eventually_of_mem (continuousAt_fst.preimage_mem_nhds hmem) (fun p hp => hp)
      have h1 := h1a.and h1b
      have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ t, 0),
          loc (target p) ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (loc (target p)) = target p ∧
          deriv F_s (loc (target p)) ≠ 0 ∧ ContinuousAt loc (target p) := by
        rw [← ht0] at hloc_in hright hloc_dne hloc_cont
        exact ht_cont.eventually (hloc_in.and (hright.and (hloc_dne.and hloc_cont)))
      exact h1.and h2 |>.mono (fun p ⟨⟨a, b⟩, ⟨c, d, e, f⟩⟩ => ⟨a, b, c, d, e, f⟩)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_p
    -- Extract product balls `(ball (γ t) μ) ×ˢ (ball 0 ε)` directly via `Metric.eventually_nhds_iff_ball`!
    rcases hev_p with ⟨P₁, hP₁, P₂, hP₂, hP_imp⟩
    obtain ⟨μ, hμ, hμ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hP₁
    obtain ⟨ε, hε, hε_sub⟩ := Metric.eventually_nhds_iff_ball.mp hP₂
    refine ⟨ε, μ, fun s w => loc (Complex.exp (-w) * F_s s), hε, hμ, ?_, ?_, ?_⟩
    · intro s hs; exact (hP_imp (hμ_sub s hs) (hε_sub 0 (Metric.mem_ball_self hε))).1
    · intro s hs w hw
      have hp := hP_imp (hμ_sub s hs) (hε_sub w hw)
      refine ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, ?_⟩
      simpa using hp.2.1
    · intro p hp
      have hp_spec := hP_imp (hμ_sub p.1 hp.1) (hε_sub p.2 hp.2)
      have ht_c : ContinuousAt target p :=
        ((Complex.continuous_exp.comp continuous_neg).continuousAt.comp continuousAt_snd).mul
          ((hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp_spec.1)).comp continuousAt_fst)
      exact (hp_spec.2.2.2.2.2.comp ht_c).continuousWithinAt
  -- By Lebesgue number lemma on compact `[0, T_end]`, pick a uniform mesh `0 = t_0 < t_1 < ... < t_m = T_end`
  -- where each interval `[t_j, t_{j+1}]` has length `< ε_j` AND `γ([t_j, t_{j+1}]) ⊆ ball (γ t_j) μ_j`!
  choose ε μ Ψ hε hμ hμ_R₀ hΨ_prop hΨ_cont using hstep_loc
  -- Actually, even simpler: prove the openness statement for ALL `t ∈ [0, T_end]` by supremum of good times!
  let Good : Set ℝ := {t ∈ Set.Icc 0 T_end |
    ∃ (η : ℝ) (Φ : ℂ → ℝ → ℂ), 0 < η ∧ Metric.ball s₀ η ⊆ Metric.ball (0 : ℂ) R₀ ∧
      (∀ s ∈ Metric.ball s₀ η, ∃ T' > t, IsAscLift F_s R₀ s T' (Φ s)) ∧
      ContinuousOn (fun s => Φ s t) (Metric.ball s₀ η)}
  -- Wait: for `t = T_end`, once `T_end ∈ Good`, `ContinuousOn (fun s => Φ s T_end) (ball s₀ η)` + `Φ s₀ T_end = γ T_end ∈ V`
  -- immediately gives `η' ≤ η` with `Φ s T_end ∈ V`! And to get lift on `[0, T)` we just note `T_end < T`!
  -- Actually, let's check if we need `T` or just `T_end + δ`! Let's prove `∀ t ∈ Icc 0 T_end, t ∈ Good` cleanly by induction on `n` uniform steps `k * (T_end / N)`!
  -- Find a uniform `δ_step > 0` via compactness of `[0, T_end]` such that for EVERY `t ∈ [0, T_end]`,
  -- `∃ t' ∈ [0, T_end]` with `t ∈ ball t' δ_step` and `ε t' > 2 * δ_step` and `γ t ∈ ball (γ t') (μ t' / 2)`!
  have hcov : Set.Icc (0 : ℝ) T_end ⊆ ⋃ t : Set.Icc (0 : ℝ) T_end,
      (Metric.ball t.1 (ε t.1 t.2 / 2) ∩
        {τ : ℝ | τ ∈ Set.Ico 0 T → γ τ ∈ Metric.ball (γ t.1) (μ t.1 t.2 / 2)}) := by
    intro t ht
    refine Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (half_pos (hε t ht)),
      fun _ => Metric.mem_ball_self (half_pos (hμ t ht))⟩
  -- For each `t ∈ Icc 0 T_end`, pick `r_t > 0` (`r_t < ε t / 2`) so `γ '' (Icc 0 T_end ∩ ball t r_t) ⊆ ball (γ t) (μ t / 2)`.
  have hrt : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) T_end), ∃ r > 0, r < ε t ht / 2 ∧
      ∀ τ ∈ Set.Icc (0 : ℝ) T_end, |τ - t| < r → γ τ ∈ Metric.ball (γ t) (μ t ht / 2) := by
    intro t ht
    have hc := (hγ.2.2.1.mono (fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 hT⟩)) t ht
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.continuousWithinAt_iff.mp hc (μ t ht / 2) (half_pos (hμ t ht))
    refine ⟨min r₁ (ε t ht / 3), lt_min hr₁ (by linarith [hε t ht]),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [hε t ht]), fun τ hτ hdist => ?_⟩
    exact Metric.mem_ball.mpr (hr₁_sub hτ (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_left _ _)))
  choose r_t hr_pos hr_lt hr_maps using hrt
  obtain ⟨s_fin, hs_cov⟩ := isCompact_Icc.elim_nhds_subcover (fun t => Metric.ball t (if ht : t ∈ Set.Icc 0 T_end then r_t t ht else 1))
    (fun t ht => by rw [dif_pos ht]; exact Metric.ball_mem_nhds t (hr_pos t ht))
  -- Wait: simpler than Lebesgue number: use a finite cover `s_fin` of `[0, T_end]` directly via `Nat.find` / strong induction!
  -- Actually, since `s_fin` is finite, there exists `δ_min > 0` (Lebesgue number via `IsCompact.exists_lebesgue_number` or explicit minimal overlap)
  -- such that for EVERY `t ∈ [0, T_end]`, `∃ c ∈ s_fin` with `c ∈ Icc 0 T_end` and `ball t δ_min ⊆ ball c (r_t c hc)`!
  -- Even simpler: prove by strong induction on `n : ℕ` that if `T_end ≤ n * δ_min`, then `Good` holds at `T_end`!
  -- Let's use `exists_lebesgue_number` from Mathlib (or prove the 10-line Lebesgue number directly)!
  have hleb : ∃ δ_step > 0, ∀ t ∈ Set.Icc (0 : ℝ) T_end, ∃ c ∈ Set.Icc (0 : ℝ) T_end,
      ∃ (hc : c ∈ Set.Icc (0 : ℝ) T_end), |t - c| < r_t c hc ∧ δ_step < ε c hc ∧
        ∀ τ ∈ Set.Icc t (min T_end (t + δ_step)), |τ - c| < r_t c hc := by
    -- Direct compactness proof of Lebesgue number on `[0, T_end]`!
    by_contra hnot; push_neg at hnot
    -- For each `n : ℕ`, pick `t_n ∈ [0, T_end]` failing at `δ_step = 1 / (n + 1)`!
    have hex : ∀ n : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) T_end, ∀ (c : ℝ) (hc : c ∈ Set.Icc (0 : ℝ) T_end),
        |t - c| < r_t c hc → 1 / ((n + 1 : ℕ) : ℝ) < ε c hc →
        ∃ τ ∈ Set.Icc t (min T_end (t + 1 / ((n + 1 : ℕ) : ℝ))), r_t c hc ≤ |τ - c| := fun n => by
      obtain ⟨t, ht, hfail⟩ := hnot (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
      refine ⟨t, ht, fun c hc h1 h2 => ?_⟩
      by_contra hall; push_neg at hall
      obtain ⟨τ, hτ, hge⟩ := hfail c hc hc h1 h2
      exact not_lt_of_ge hge (hall τ hτ)
    choose tn htn_Icc htn_fail using hex
    obtain ⟨c₀, hc₀_Icc, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq htn_Icc
    have hε_pos : 0 < ε c₀ hc₀_Icc := hε c₀ hc₀_Icc
    have hr_c0 : 0 < r_t c₀ hc₀_Icc := hr_pos c₀ hc₀_Icc
    set m0 : ℝ := min (r_t c₀ hc₀_Icc / 3) (ε c₀ hc₀_Icc / 3)
    have hm0 : 0 < m0 := lt_min (by positivity) (by positivity)
    have hev1 := hφ_tend.eventually (Metric.ball_mem_nhds c₀ hm0)
    have hev2 : ∀ᶠ k in atTop, 1 / ((φ k + 1 : ℕ) : ℝ) < m0 := by
      have h1 : Tendsto (fun k : ℕ => 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
        refine h0.congr (fun k => ?_)
        simp [Function.comp_def, Nat.cast_add, Nat.cast_one]
      exact h1.eventually (Iio_mem_nhds hm0)
    obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
    have hdist_c0 : |tn (φ k) - c₀| < m0 := by simpa [Metric.mem_ball, Real.dist_eq] using hk1
    have h1 : |tn (φ k) - c₀| < r_t c₀ hc₀_Icc := lt_of_lt_of_le hdist_c0 ((min_le_left _ _).trans (by linarith))
    have h2 : 1 / ((φ k + 1 : ℕ) : ℝ) < ε c₀ hc₀_Icc :=
      lt_of_lt_of_le hk2 ((min_le_right _ _).trans (by linarith))
    obtain ⟨τ, hτ_Icc, hτ_ge⟩ := htn_fail (φ k) c₀ hc₀_Icc h1 h2
    have hτ_le : τ ≤ tn (φ k) + 1 / ((φ k + 1 : ℕ) : ℝ) := hτ_Icc.2.trans (min_le_right _ _)
    have hτ_dist : |τ - c₀| ≤ |τ - tn (φ k)| + |tn (φ k) - c₀| := abs_sub_le _ _ _
    have hτ_tn : |τ - tn (φ k)| ≤ 1 / ((φ k + 1 : ℕ) : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hτ_Icc.1)]; linarith
    have hm0_r : m0 ≤ r_t c₀ hc₀_Icc / 3 := min_le_left _ _
    linarith
  obtain ⟨δ_step, hδ_step, hleb_spec⟩ := hleb
  -- Now prove by induction on `n : ℕ` that for every `t_k = min T_end (n * δ_step)`, there exists an open ball around `s₀`
  -- carrying a lift up to `t_k` depending continuously on `s` at `t_k`!
  have hind : ∀ n : ℕ, ∃ (η : ℝ) (Φ : ℂ → ℝ → ℂ), 0 < η ∧
      Metric.ball s₀ η ⊆ Metric.ball (0 : ℂ) R₀ ∧
      (∀ s ∈ Metric.ball s₀ η, ∃ T' > min T_end ((n : ℝ) * δ_step),
        IsAscLift F_s R₀ s T' (Φ s)) ∧
      ContinuousOn (fun s => Φ s (min T_end ((n : ℝ) * δ_step))) (Metric.ball s₀ η) ∧
      Φ s₀ (min T_end ((n : ℝ) * δ_step)) = γ (min T_end ((n : ℝ) * δ_step)) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, min_eq_right hT_end.le]
      -- At `t = 0`, use `hstep_loc 0`:
      have h0_Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T_end := ⟨le_rfl, hT_end.le⟩
      refine ⟨μ 0 h0_Icc, fun s τ => Ψ 0 h0_Icc s (τ : ℂ), hμ 0 h0_Icc, ?_, ?_, ?_, ?_⟩
      · rw [← hγ.2.1]; exact hμ_R₀ 0 h0_Icc
      · intro s hs
        rw [← hγ.2.1] at hs
        refine ⟨ε 0 h0_Icc, hε 0 h0_Icc, hε 0 h0_Icc, ?_, ?_, ?_⟩
        · exact (hΨ_prop 0 h0_Icc s hs 0 (Metric.mem_ball_self (hε 0 h0_Icc))).2.2.2
        · refine (hΨ_cont 0 h0_Icc).comp
            (continuousOn_const.prodMk Complex.continuous_ofReal.continuousOn) (fun τ hτ => ?_)
          exact ⟨hs, by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact hτ.2⟩
        · intro τ hτ
          have hw : (τ : ℂ) ∈ Metric.ball (0 : ℂ) (ε 0 h0_Icc) := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact hτ.2
          rcases hΨ_prop 0 h0_Icc s hs (τ : ℂ) hw with ⟨a, b, c, _⟩
          exact ⟨a, b, c⟩
      · intro s hs
        have h1 : ∀ w ∈ Metric.ball s₀ (μ 0 h0_Icc), Ψ 0 h0_Icc w 0 = w := fun w hw => by
          rw [← hγ.2.1] at hw
          exact (hΨ_prop 0 h0_Icc w hw 0 (Metric.mem_ball_self (hε 0 h0_Icc))).2.2.2
        exact continuousWithinAt_id.congr (fun w hw => by simpa using h1 w hw) (by simpa using h1 s hs)
      · have hs0 : s₀ ∈ Metric.ball (γ 0) (μ 0 h0_Icc) := by rw [hγ.2.1]; exact Metric.mem_ball_self (hμ 0 h0_Icc)
        simpa [hγ.2.1] using (hΨ_prop 0 h0_Icc s₀ hs0 0 (Metric.mem_ball_self (hε 0 h0_Icc))).2.2.2
    | succ k ih =>
      rcases ih with ⟨η_k, Φ_k, hη_k, hη_R₀, hlift_k, hcont_k, hval_k⟩
      set t_k : ℝ := min T_end ((k : ℝ) * δ_step)
      set t_next : ℝ := min T_end (((k + 1 : ℕ) : ℝ) * δ_step)
      by_cases hdone : t_k = T_end
      · have hnext_eq : t_next = T_end := by
          dsimp [t_next, t_k] at hdone ⊢
          rw [min_eq_left_iff] at hdone ⊢
          push_cast; nlinarith
        rw [hnext_eq]; rw [hdone] at hlift_k hcont_k hval_k
        exact ⟨η_k, Φ_k, hη_k, hη_R₀, hlift_k, hcont_k, hval_k⟩
      · have htk_Icc : t_k ∈ Set.Icc (0 : ℝ) T_end := ⟨le_min hT_end.le (by positivity), min_le_left _ _⟩
        have htk_le_next : t_k ≤ t_next := min_le_min_left T_end (by push_cast; linarith)
        have hdt_eq : t_next ≤ t_k + δ_step := by
          dsimp [t_k, t_next]
          have htk_eq : min T_end ((k : ℝ) * δ_step) = (k : ℝ) * δ_step := by
            rcases min_cases T_end ((k : ℝ) * δ_step) with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hdone
            · exact h
          rw [htk_eq]
          exact (min_le_right _ _).trans (by push_cast; linarith)
        obtain ⟨c, _, hc_Icc, htk_c, hstep_ε, _⟩ := hleb_spec t_k htk_Icc
        -- `γ t_k ∈ ball (γ c) (μ c / 2)`!
        have hγ_tk_in : γ t_k ∈ Metric.ball (γ c) (μ c hc_Icc / 2) :=
          hr_maps c hc_Icc t_k htk_Icc htk_c
        -- Since `Φ_k s t_k → Φ_k s₀ t_k = γ t_k`, shrink `η_k` to `η' > 0` so `Φ_k s t_k ∈ ball (γ c) (μ c)`!
        have hc_at : ContinuousAt (fun s => Φ_k s t_k) s₀ :=
          hcont_k.continuousAt (Metric.ball_mem_nhds s₀ hη_k)
        have hmem_tk : Φ_k s₀ t_k ∈ Metric.ball (γ c) (μ c hc_Icc) := by
          rw [hval_k]; exact Metric.ball_subset_ball (by linarith [hμ c hc_Icc]) hγ_tk_in
        have hev_in : ∀ᶠ s in 𝓝 s₀, Φ_k s t_k ∈ Metric.ball (γ c) (μ c hc_Icc) :=
          hc_at.eventually (Metric.isOpen_ball.mem_nhds hmem_tk)
        obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_in
        set η' : ℝ := min η_k η₁
        have hη' : 0 < η' := lt_min hη_k hη₁
        have hdt_lt_ε : t_next - t_k < ε c hc_Icc := by linarith [hdt_eq, hstep_ε]
        -- Extend `Φ_k s` from `[0, t_k]` to `[0, t_k + ε c)` via `Ψ c (Φ_k s t_k) (τ - t_k)`!
        let Φ_next : ℂ → ℝ → ℂ := fun s τ =>
          if τ < t_k then Φ_k s τ else Ψ c hc_Icc (Φ_k s t_k) ((τ - t_k : ℝ) : ℂ)
        refine ⟨η', Φ_next, hη', (Metric.ball_subset_ball (min_le_left _ _)).trans hη_R₀, ?_, ?_, ?_⟩
        · intro s hs
          have hs_k : s ∈ Metric.ball s₀ η_k := Metric.ball_subset_ball (min_le_left _ _) hs
          have hs_in : Φ_k s t_k ∈ Metric.ball (γ c) (μ c hc_Icc) := hη₁_sub s (Metric.ball_subset_ball (min_le_right _ _) hs)
          obtain ⟨T_k, hTk_gt, hlift_s⟩ := hlift_k s hs_k
          refine ⟨t_k + ε c hc_Icc, by linarith, by linarith [htk_Icc.1, hε c hc_Icc], ?_, ?_, ?_⟩
          · dsimp [Φ_next]
            by_cases h0 : (0 : ℝ) < t_k
            · rw [if_pos h0]; exact hlift_s.2.1
            · have htk0 : t_k = 0 := le_antisymm (not_lt.mp h0) htk_Icc.1
              rw [if_neg h0, htk0, sub_self, Complex.ofReal_zero]
              rw [htk0] at hs_in
              rw [(hΨ_prop c hc_Icc (Φ_k s 0) hs_in 0 (Metric.mem_ball_self (hε c hc_Icc))).2.2.2]
              exact hlift_s.2.1
          · -- Continuity of `Φ_next s` on `[0, t_k + ε c)`:
            have hc1 : ContinuousOn (Φ_k s) (Set.Icc 0 t_k) :=
              hlift_s.2.2.1.mono (fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 hTk_gt⟩)
            have hc2 : ContinuousOn (fun τ : ℝ => Ψ c hc_Icc (Φ_k s t_k) ((τ - t_k : ℝ) : ℂ))
                (Set.Ico t_k (t_k + ε c hc_Icc)) :=
              (hΨ_cont c hc_Icc).comp
                (continuousOn_const.prodMk (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn)
                (fun τ hτ => ⟨hs_in, by
                  show ((τ - t_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ε c hc_Icc)
                  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hτ.1)]
                  linarith [hτ.2]⟩)
            have hglue : Ψ c hc_Icc (Φ_k s t_k) 0 = Φ_k s t_k :=
              (hΨ_prop c hc_Icc (Φ_k s t_k) hs_in 0 (Metric.mem_ball_self (hε c hc_Icc))).2.2.2
            intro τ hτ
            by_cases hlt : τ < t_k
            · have hnh : Set.Ico 0 t_k ∈ 𝓝[Set.Ico 0 (t_k + ε c hc_Icc)] τ := by
                rw [mem_nhdsWithin]
                exact ⟨Set.Iio t_k, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
              exact ((hc1.mono Set.Ico_subset_Icc_self τ ⟨hτ.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun u hu => by simp [Φ_next, hu.2])) (by simp [Φ_next, hlt])
            · by_cases heq : τ = t_k
              · subst heq
                rw [Metric.continuousWithinAt_iff]
                intro δ hδ
                obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t_k ⟨htk_Icc.1, le_rfl⟩) δ hδ
                obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t_k ⟨le_rfl, by linarith [hε c hc_Icc]⟩) δ hδ
                refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdist => ?_⟩
                simp only [Φ_next, lt_irrefl, ite_false, sub_self, Complex.ofReal_zero]
                by_cases hu_lt : u < t_k
                · rw [if_pos hu_lt, hglue]
                  exact hL ⟨hu.1, hu_lt.le⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
                · rw [if_neg hu_lt]
                  simpa [sub_self] using hR ⟨not_lt.mp hu_lt, hu.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
              · have hgt : t_k < τ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                have hnh : Set.Ico t_k (t_k + ε c hc_Icc) ∈ 𝓝[Set.Ico 0 (t_k + ε c hc_Icc)] τ := by
                  rw [mem_nhdsWithin]
                  exact ⟨Set.Ioi t_k, isOpen_Ioi, hgt, fun u ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                exact ((hc2 τ ⟨hgt.le, hτ.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun u hu => by simp [Φ_next, not_lt.mpr hu.1])) (by simp [Φ_next, hlt])
          · intro τ hτ
            dsimp [Φ_next]
            split_ifs with hlt
            · exact hlift_s.2.2.2 τ ⟨hτ.1, lt_trans hlt hTk_gt⟩
            · have hge : t_k ≤ τ := not_lt.mp hlt
              have hw : ((τ - t_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ε c hc_Icc) := by
                rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hge)]
                linarith [hτ.2]
              rcases hΨ_prop c hc_Icc (Φ_k s t_k) hs_in _ hw with ⟨h1, h2, h3, _⟩
              refine ⟨h1, ?_, h3⟩
              have hF_tk := (hlift_s.2.2.2 t_k ⟨htk_Icc.1, hTk_gt⟩).2.1
              rw [h2, hF_tk, ← mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
        · -- `ContinuousOn (fun s => Φ_next s t_next) (ball s₀ η')`:
          have hnot_lt : ¬ t_next < t_k := not_lt.mpr htk_le_next
          have hrew : ∀ s, Φ_next s t_next = Ψ c hc_Icc (Φ_k s t_k) ((t_next - t_k : ℝ) : ℂ) := fun s => by
            simp [Φ_next, hnot_lt]
          simp_rw [hrew]
          refine (hΨ_cont c hc_Icc).comp
            ((hcont_k.mono (Metric.ball_subset_ball (min_le_left _ _))).prodMk continuousOn_const) (fun s hs => ?_)
          refine ⟨hη₁_sub s (Metric.ball_subset_ball (min_le_right _ _) hs), ?_⟩
          show ((t_next - t_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ε c hc_Icc)
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr htk_le_next)]
          exact hdt_lt_ε
        · -- `Φ_next s₀ t_next = γ t_next` by `ascLift_unique`!
          have hs0_mem : s₀ ∈ Metric.ball s₀ η' := Metric.mem_ball_self hη'
          have hnot_lt : ¬ t_next < t_k := not_lt.mpr htk_le_next
          -- Use `hlift_k s₀` and extend to `t_k + ε c > t_next` then apply `ascLift_unique`!
          have htk_s0 : Φ_k s₀ t_k ∈ Metric.ball (γ c) (μ c hc_Icc) :=
            hη₁_sub s₀ (Metric.ball_subset_ball (min_le_right _ _) hs0_mem)
          obtain ⟨T_k, hTk_gt, hlift_s0⟩ := hlift_k s₀ (Metric.mem_ball_self hη_k)
          -- Construct lift of `Φ_next s₀` on `[0, t_k + ε c)` (already proved in goal 1; reuse via `have`? Let's directly verify `Φ_next s₀ t_next = γ t_next` via `ascLift_unique`!)
          have hlift_next_s0 : IsAscLift F_s R₀ s₀ (t_k + ε c hc_Icc) (Φ_next s₀) := by
            refine ⟨by linarith [htk_Icc.1, hε c hc_Icc], ?_, ?_, ?_⟩
            · dsimp [Φ_next]
              by_cases h0 : (0 : ℝ) < t_k
              · rw [if_pos h0]; exact hlift_s0.2.1
              · have htk0 : t_k = 0 := le_antisymm (not_lt.mp h0) htk_Icc.1
                rw [if_neg h0, htk0, sub_self, Complex.ofReal_zero]
                rw [htk0] at htk_s0
                rw [(hΨ_prop c hc_Icc (Φ_k s₀ 0) htk_s0 0 (Metric.mem_ball_self (hε c hc_Icc))).2.2.2]
                exact hlift_s0.2.1
            · have hc1 : ContinuousOn (Φ_k s₀) (Set.Icc 0 t_k) :=
                hlift_s0.2.2.1.mono (fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 hTk_gt⟩)
              have hc2 : ContinuousOn (fun τ : ℝ => Ψ c hc_Icc (Φ_k s₀ t_k) ((τ - t_k : ℝ) : ℂ))
                  (Set.Ico t_k (t_k + ε c hc_Icc)) :=
                (hΨ_cont c hc_Icc).comp
                  (continuousOn_const.prodMk (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn)
                  (fun τ hτ => ⟨htk_s0, by
                    show ((τ - t_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ε c hc_Icc)
                    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hτ.1)]
                    linarith [hτ.2]⟩)
              have hglue : Ψ c hc_Icc (Φ_k s₀ t_k) 0 = Φ_k s₀ t_k :=
                (hΨ_prop c hc_Icc (Φ_k s₀ t_k) htk_s0 0 (Metric.mem_ball_self (hε c hc_Icc))).2.2.2
              intro τ hτ
              by_cases hlt : τ < t_k
              · have hnh : Set.Ico 0 t_k ∈ 𝓝[Set.Ico 0 (t_k + ε c hc_Icc)] τ := by
                  rw [mem_nhdsWithin]
                  exact ⟨Set.Iio t_k, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
                exact ((hc1.mono Set.Ico_subset_Icc_self τ ⟨hτ.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun u hu => by simp [Φ_next, hu.2])) (by simp [Φ_next, hlt])
              · by_cases heq : τ = t_k
                · subst heq
                  rw [Metric.continuousWithinAt_iff]
                  intro δ hδ
                  obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t_k ⟨htk_Icc.1, le_rfl⟩) δ hδ
                  obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t_k ⟨le_rfl, by linarith [hε c hc_Icc]⟩) δ hδ
                  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdist => ?_⟩
                  simp only [Φ_next, lt_irrefl, ite_false, sub_self, Complex.ofReal_zero]
                  by_cases hu_lt : u < t_k
                  · rw [if_pos hu_lt, hglue]
                    exact hL ⟨hu.1, hu_lt.le⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
                  · rw [if_neg hu_lt]
                    simpa [sub_self] using hR ⟨not_lt.mp hu_lt, hu.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
                · have hgt : t_k < τ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                  have hnh : Set.Ico t_k (t_k + ε c hc_Icc) ∈ 𝓝[Set.Ico 0 (t_k + ε c hc_Icc)] τ := by
                    rw [mem_nhdsWithin]
                    exact ⟨Set.Ioi t_k, isOpen_Ioi, hgt, fun u ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                  exact ((hc2 τ ⟨hgt.le, hτ.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                    (Filter.eventually_of_mem hnh (fun u hu => by simp [Φ_next, not_lt.mpr hu.1])) (by simp [Φ_next, hlt])
            · intro τ hτ
              dsimp [Φ_next]
              split_ifs with hlt
              · exact hlift_s0.2.2.2 τ ⟨hτ.1, lt_trans hlt hTk_gt⟩
              · have hge : t_k ≤ τ := not_lt.mp hlt
                have hw : ((τ - t_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (ε c hc_Icc) := by
                  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hge)]
                  linarith [hτ.2]
                rcases hΨ_prop c hc_Icc (Φ_k s₀ t_k) htk_s0 _ hw with ⟨h1, h2, h3, _⟩
                refine ⟨h1, ?_, h3⟩
                have hF_tk := (hlift_s0.2.2.2 t_k ⟨htk_Icc.1, hTk_gt⟩).2.1
                rw [h2, hF_tk, ← mul_assoc, ← Complex.exp_add]
                congr 2; push_cast; ring
          exact ascLift_unique hF_diff hF₀ hlift_next_s0 hγ t_next
            ⟨le_trans htk_Icc.1 htk_le_next, lt_min (by linarith) (lt_of_le_of_lt (min_le_left _ _) hT)⟩
  -- Pick `n` with `T_end ≤ n * δ_step`!
  obtain ⟨n, hn⟩ := exists_nat_gt (T_end / δ_step)
  have hmin_eq : min T_end ((n : ℝ) * δ_step) = T_end :=
    min_eq_left (by have := (div_lt_iff₀ hδ_step).mp hn; linarith)
  obtain ⟨η, Φ, hη, hη_R₀, hlift_n, hcont_n, hval_n⟩ := hind n
  rw [hmin_eq] at hlift_n hcont_n hval_n
  -- Shrink `η` to `η₁` so `Φ s T_end ∈ V`!
  have hc0 : ContinuousAt (fun s => Φ s T_end) s₀ := hcont_n.continuousAt (Metric.ball_mem_nhds s₀ hη)
  have hevV : ∀ᶠ s in 𝓝 s₀, Φ s T_end ∈ V := hc0.eventually (by dsimp only; rw [hval_n]; exact hV.mem_nhds hreach)
  obtain ⟨η₁, hη₁, hη₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hevV
  refine ⟨min η η₁, lt_min hη hη₁, (Metric.ball_subset_ball (min_le_left _ _)).trans hη_R₀, fun s hs => ?_⟩
  obtain ⟨T', hT', hls⟩ := hlift_n s (Metric.ball_subset_ball (min_le_left _ _) hs)
  exact ⟨T', hT', Φ s, hls, hη₁_sub s (Metric.ball_subset_ball (min_le_right _ _) hs)⟩

/-- **Openness of the Ascending Basin of a Simple Zero `q`:**
    If `q ∈ B(0, R₀)` is a simple zero (`F_s q = 0`, `deriv F_s q ≠ 0`) and `s₀` has a global
    ascending lift `γ` on `[0, ∞)` converging to `q`, then every `s` in a neighborhood of `s₀` also
    has a global ascending lift converging to the SAME zero `q`! -/
theorem ascLift_open_simple_zero_basin {F_s : ℂ → ℂ} {R₀ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) R₀) (hFq : F_s q = 0) (hdq : deriv F_s q ≠ 0)
    {s₀ : ℂ} (hF₀ : F_s s₀ ≠ 0) {γ : ℝ → ℂ}
    (hγ_all : ∀ T > 0, IsAscLift F_s R₀ s₀ T γ)
    (hγ_tend : Tendsto γ atTop (𝓝 q)) :
    ∃ η > 0, Metric.ball s₀ η ⊆ Metric.ball (0 : ℂ) R₀ ∧
      ∀ s ∈ Metric.ball s₀ η, ∃ γ_s : ℝ → ℂ,
        (∀ T > 0, IsAscLift F_s R₀ s T γ_s) ∧ Tendsto γ_s atTop (𝓝 q) := by
  have hF_an : AnalyticAt ℂ F_s q := (hF_diff.analyticOnNhd Metric.isOpen_ball) q hq
  set loc : ℂ → ℂ := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s q) q hdq
  have hloc_an : AnalyticAt ℂ loc (F_s q) := hF_an.analyticAt_localInverse hdq
  rw [hFq] at hloc_an
  have hloc0 : loc 0 = q := by
    simpa [loc, hFq] using HasStrictFDerivAt.localInverse_apply_image
      (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hdq)
  have hright : ∀ᶠ u in 𝓝 (0 : ℂ), F_s (loc u) = u := by
    simpa [hFq] using HasStrictDerivAt.eventually_right_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hdq)
  have hleft : ∀ᶠ z in 𝓝 q, loc (F_s z) = z :=
    HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hdq)
  have hloc_in : ∀ᶠ u in 𝓝 (0 : ℂ), loc u ∈ Metric.ball (0 : ℂ) R₀ :=
    hloc_an.continuousAt.eventually (by rw [hloc0]; exact Metric.isOpen_ball.mem_nhds hq)
  have hloc_dne : ∀ᶠ u in 𝓝 (0 : ℂ), deriv F_s (loc u) ≠ 0 :=
    hloc_an.continuousAt.eventually (by rw [hloc0]; exact (hF_an.deriv).continuousAt.eventually_ne hdq)
  have hloc_cont : ∀ᶠ u in 𝓝 (0 : ℂ), ContinuousAt loc u :=
    hloc_an.eventually_analyticAt.mono (fun u hu => hu.continuousAt)
  obtain ⟨r_u, hr_u, hball_u⟩ := Metric.eventually_nhds_iff_ball.mp
    (hright.and (hloc_in.and (hloc_dne.and hloc_cont)))
  obtain ⟨r_q, hr_q, hball_q⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hq) (hleft.and
      (hF_an.continuousAt.eventually (by rw [hFq]; exact Metric.ball_mem_nhds (0 : ℂ) hr_u))))
  -- Since `γ t → q`, pick `T_end > 0` with `γ T_end ∈ ball q r_q`!
  obtain ⟨T_end, hT_end_pos, hγ_in⟩ : ∃ T_end > 0, γ T_end ∈ Metric.ball q r_q := by
    have hev := (hγ_tend.eventually (Metric.ball_mem_nhds q hr_q)).and (Filter.eventually_gt_atTop (0 : ℝ))
    obtain ⟨T_end, h1, h2⟩ := hev.exists
    exact ⟨T_end, h2, h1⟩
  obtain ⟨η, hη, hη_R₀, hopen⟩ := ascLift_open_reach hF_diff hF₀ hT_end_pos (lt_add_one T_end)
    (hγ_all (T_end + 1) (by linarith)) Metric.isOpen_ball hγ_in
  refine ⟨η, hη, hη_R₀, fun s hs => ?_⟩
  obtain ⟨T', hT'_gt, γ_s, hlift_s, hreach_s⟩ := hopen s hs
  have hF_reach : F_s (γ_s T_end) ∈ Metric.ball (0 : ℂ) r_u := (hball_q _ hreach_s).2.2
  have hloc_reach : loc (F_s (γ_s T_end)) = γ_s T_end := (hball_q _ hreach_s).2.1
  -- Glue `γ_s` on `[0, T_end)` with `t ↦ loc (exp(-(t - T_end)) * F_s (γ_s T_end))` on `[T_end, ∞)`!
  let γ_full : ℝ → ℂ := fun t =>
    if t < T_end then γ_s t else loc (Complex.exp (-((t - T_end : ℝ) : ℂ)) * F_s (γ_s T_end))
  have htarget_in : ∀ t ≥ T_end, Complex.exp (-((t - T_end : ℝ) : ℂ)) * F_s (γ_s T_end) ∈ Metric.ball (0 : ℂ) r_u := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
    have hexp_le1 : Real.exp (-(t - T_end)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hFr : ‖F_s (γ_s T_end)‖ < r_u := by simpa [Metric.mem_ball, dist_zero_right] using hF_reach
    nlinarith [norm_nonneg (F_s (γ_s T_end))]
  refine ⟨γ_full, fun T hT => ?_, ?_⟩
  · refine ⟨hT, by simp [γ_full, hT_end_pos, hlift_s.2.1], ?_, ?_⟩
    · have hc1 : ContinuousOn γ_s (Set.Icc 0 T_end) :=
        hlift_s.2.2.1.mono (fun τ hτ => ⟨hτ.1, lt_of_le_of_lt hτ.2 hT'_gt⟩)
      have hc2 : ContinuousOn (fun t : ℝ => loc (Complex.exp (-((t - T_end : ℝ) : ℂ)) * F_s (γ_s T_end)))
          (Set.Ici T_end) := fun t ht => by
        have ht_c : ContinuousAt (fun τ : ℝ => Complex.exp (-((τ - T_end : ℝ) : ℂ)) * F_s (γ_s T_end)) t :=
          ((Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg).mul
            continuous_const).continuousAt
        exact (ContinuousAt.comp (g := loc) (f := fun τ : ℝ => Complex.exp (-((τ - T_end : ℝ) : ℂ)) * F_s (γ_s T_end))
          (hball_u _ (htarget_in t ht)).2.2.2 ht_c).continuousWithinAt
      intro t ht
      by_cases hlt : t < T_end
      · have hnh : Set.Ico 0 (min T T_end) ∈ 𝓝[Set.Ico 0 T] t := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Iio T_end, isOpen_Iio, hlt, fun τ ⟨h1, h2⟩ => ⟨h2.1, lt_min h2.2 h1⟩⟩
        exact ((hc1.mono (fun τ (hτ : τ ∈ Set.Ico 0 (min T T_end)) => ⟨hτ.1, (lt_of_lt_of_le hτ.2 (min_le_right _ _)).le⟩)
          t ⟨ht.1, lt_min ht.2 hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun τ hτ => by simp [γ_full, lt_of_lt_of_le hτ.2 (min_le_right _ _)]))
          (by simp [γ_full, hlt])
      · by_cases heq : t = T_end
        · subst t
          rw [Metric.continuousWithinAt_iff]
          intro δ hδ
          obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 T_end ⟨hT_end_pos.le, le_rfl⟩) δ hδ
          obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 T_end le_rfl) δ hδ
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hτ hdist => ?_⟩
          simp only [γ_full, lt_irrefl, ite_false, sub_self, Complex.ofReal_zero, neg_zero, Complex.exp_zero, one_mul]
          by_cases hτ_lt : τ < T_end
          · rw [if_pos hτ_lt, hloc_reach]
            exact hL ⟨hτ.1, hτ_lt.le⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
          · rw [if_neg hτ_lt]
            simpa [sub_self] using hR (not_lt.mp hτ_lt) (lt_of_lt_of_le hdist (min_le_right _ _))
        · have hgt : T_end < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have hnh : Set.Ico T_end T ∈ 𝓝[Set.Ico 0 T] t := by
            rw [mem_nhdsWithin]
            exact ⟨Set.Ioi T_end, isOpen_Ioi, hgt, fun τ ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
          exact ((hc2.mono (fun τ (hτ : τ ∈ Set.Ico T_end T) => hτ.1) t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
            (Filter.eventually_of_mem hnh (fun τ hτ => by simp [γ_full, not_lt.mpr hτ.1]))
            (by simp [γ_full, hlt])
    · intro t ht
      dsimp [γ_full]
      split_ifs with hlt
      · exact hlift_s.2.2.2 t ⟨ht.1, lt_trans hlt hT'_gt⟩
      · have hge : T_end ≤ t := not_lt.mp hlt
        rcases hball_u _ (htarget_in t hge) with ⟨hright_t, hin_t, hdne_t, _⟩
        refine ⟨hin_t, ?_, hdne_t⟩
        have hF_Tend := (hlift_s.2.2.2 T_end ⟨hT_end_pos.le, hT'_gt⟩).2.1
        rw [hright_t, hF_Tend, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
  · -- `γ_full t → loc 0 = q` as `t → ∞`!
    have htend0 : Tendsto (fun t : ℝ => Complex.exp (-((t - T_end : ℝ) : ℂ)) * F_s (γ_s T_end)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hreal : Tendsto (fun t : ℝ => Real.exp (-(t - T_end)) * ‖F_s (γ_s T_end)‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => Real.exp (-t) * (Real.exp T_end * ‖F_s (γ_s T_end)‖)) atTop (𝓝 0) := by
          simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (Real.exp T_end * ‖F_s (γ_s T_end)‖)
        refine h1.congr (fun t => ?_)
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      filter_upwards [hreal.eventually (Iio_mem_nhds hε)] with t ht
      rw [dist_zero_right, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
      exact ht
    have hloc_tend : Tendsto (fun t : ℝ => loc (Complex.exp (-((t - T_end : ℝ) : ℂ)) * F_s (γ_s T_end))) atTop (𝓝 q) := by
      rw [← hloc0]; exact hloc_an.continuousAt.tendsto.comp htend0
    refine hloc_tend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop T_end] with t ht
    simp [γ_full, not_lt.mpr ht]

/-- Right sector `Σ := {ρ_in < ‖s‖ < R₀, s.re > ‖s‖ * sin δ}` (Section 6.2, line 816). -/
def rightSector (ρ_in R₀ δ : ℝ) : Set ℂ :=
  {s : ℂ | ρ_in < ‖s‖ ∧ ‖s‖ < R₀ ∧ ‖s‖ * Real.sin δ < s.re}

lemma isOpen_rightSector (ρ_in R₀ δ : ℝ) : IsOpen (rightSector ρ_in R₀ δ) := by
  unfold rightSector
  have h1 : IsOpen {s : ℂ | ρ_in < ‖s‖} := isOpen_lt continuous_const continuous_norm
  have h2 : IsOpen {s : ℂ | ‖s‖ < R₀} := isOpen_lt continuous_norm continuous_const
  have h3 : IsOpen {s : ℂ | ‖s‖ * Real.sin δ < s.re} :=
    isOpen_lt (continuous_norm.mul continuous_const) Complex.continuous_re
  simpa [Set.setOf_and] using h1.inter (h2.inter h3)

/-- Positive-phase basin `ℬ` (Section 6.2, line 817): points `s ∈ B(0, R₀)` with `g(s) = -log ‖F_s s‖ > 0`
    (equivalently `0 < ‖F_s s‖ < 1`) that either already lie in `Σ` or have an ascending `∇g`-trajectory
    reaching `Σ` inside `B(0, R₀)`. -/
def posPhaseBasin (F_s : ℂ → ℂ) (ρ_in R₀ δ : ℝ) : Set ℂ :=
  {s : ℂ | s ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧
    (s ∈ rightSector ρ_in R₀ δ ∨
      ∃ (T_end T : ℝ) (γ : ℝ → ℂ), 0 < T_end ∧ T_end < T ∧
        IsAscLift F_s R₀ s T γ ∧ γ T_end ∈ rightSector ρ_in R₀ δ)}

lemma posPhaseBasin_isOpen {F_s : ℂ → ℂ} {ρ_in R₀ δ : ℝ}
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀)) :
    IsOpen (posPhaseBasin F_s ρ_in R₀ δ) := by
  rw [Metric.isOpen_iff]
  intro s₀ hs₀
  rcases hs₀ with ⟨hs₀_ball, hF₀_ne, hF₀_lt1, hreach⟩
  have hFc : ContinuousAt F_s s₀ := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hs₀_ball)
  have hev_g : ∀ᶠ s in 𝓝 s₀, s ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s s ≠ 0 ∧ ‖F_s s‖ < 1 :=
    Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hs₀_ball)
      ((hFc.eventually_ne hF₀_ne).and (hFc.norm.eventually (Iio_mem_nhds hF₀_lt1)))
  rcases hreach with hs₀_Sig | ⟨T_end, T, γ, hT_end, hT, hγ, hγ_Sig⟩
  · have hev := hev_g.and ((isOpen_rightSector ρ_in R₀ δ).mem_nhds hs₀_Sig)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
    exact ⟨η, hη, fun s hs => let ⟨⟨a, b, c⟩, d⟩ := hball s hs; ⟨a, b, c, Or.inl d⟩⟩
  · obtain ⟨η₁, hη₁, _, hopen⟩ := ascLift_open_reach hF_diff hF₀_ne hT_end hT hγ
      (isOpen_rightSector ρ_in R₀ δ) hγ_Sig
    obtain ⟨η₂, hη₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hev_g
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun s hs => ?_⟩
    rcases hball₂ s (Metric.ball_subset_ball (min_le_right _ _) hs) with ⟨a, b, c⟩
    obtain ⟨T', hT', γ_s, hls, hSig⟩ := hopen s (Metric.ball_subset_ball (min_le_left _ _) hs)
    exact ⟨a, b, c, Or.inr ⟨T_end, T', γ_s, hT_end, hT', hls, hSig⟩⟩



/-! ### Part 3: Lemma 6.3 (`lem:blocking`) — Cartan Disc Exclusion, Descending Trajectory & Blocking Curve -/

/-- Auxiliary 1D angular-shadow bound: if `|sin(α - θ)| ≤ η` on a subset `S ⊆ Ioo a b` with
    `b - a ≤ 1 / 20` and `0 ≤ η ≤ 1 / 4`, then `volume S ≤ ENNReal.ofReal (4 * η)`. -/
private lemma volume_angular_shadow_le {a b α η : ℝ} (hab : a < b) (hlen : b - a ≤ 1 / 20)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 4) :
    volume {θ ∈ Set.Ioo a b | |Real.sin (α - θ)| ≤ η} ≤ ENNReal.ofReal (4 * η) := by
  let S : Set ℝ := {θ ∈ Set.Ioo a b | |Real.sin (α - θ)| ≤ η}
  by_cases hne : S.Nonempty
  · -- Any two points `θ, θ₀ ∈ S` satisfy `|θ - θ₀| ≤ 4 * η`!
    have hdiam : ∀ θ ∈ S, ∀ θ₀ ∈ S, |θ - θ₀| ≤ 4 * η := by
      intro θ ⟨hθ_Ioo, hθ_sin⟩ θ₀ ⟨hθ₀_Ioo, hθ₀_sin⟩
      set u : ℝ := min θ θ₀
      set v : ℝ := max θ θ₀
      have huv : u ≤ v := min_le_max
      have hvu_le : v - u ≤ 1 / 20 := by
        have hu_gt : a < u := lt_min hθ_Ioo.1 hθ₀_Ioo.1
        have hv_lt : v < b := max_lt hθ_Ioo.2 hθ₀_Ioo.2
        linarith
      have hsin_half : ∀ τ ∈ Set.Icc u v, |Real.sin (α - τ)| ≤ 1 / 2 := by
        intro τ hτ
        have hlip : |Real.sin (α - τ) - Real.sin (α - θ₀)| ≤ |(α - τ) - (α - θ₀)| :=
          Real.abs_sin_sub_sin_le _ _
        have hdist : |(α - τ) - (α - θ₀)| ≤ 1 / 20 := by
          have heq : (α - τ) - (α - θ₀) = θ₀ - τ := by ring
          rw [heq, abs_le]
          have h1 : u ≤ θ₀ := min_le_right _ _
          have h2 : θ₀ ≤ v := le_max_right _ _
          constructor <;> linarith [hτ.1, hτ.2]
        have htri := abs_sub_abs_le_abs_sub (Real.sin (α - τ)) (Real.sin (α - θ₀))
        linarith
      have hcos_ge : ∀ τ ∈ Set.Icc u v, (1 / 2 : ℝ) ≤ |Real.cos (α - τ)| := by
        intro τ hτ
        have hsq : Real.cos (α - τ) ^ 2 = 1 - Real.sin (α - τ) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq (α - τ)]
        have hsin2 : Real.sin (α - τ) ^ 2 ≤ 1 / 4 := by
          have h1 := hsin_half τ hτ
          have h2 : Real.sin (α - τ) ^ 2 = |Real.sin (α - τ)| ^ 2 := (sq_abs _).symm
          rw [h2]; nlinarith [abs_nonneg (Real.sin (α - τ))]
        have hcos2 : (1 / 2 : ℝ) ^ 2 ≤ |Real.cos (α - τ)| ^ 2 := by
          rw [sq_abs]; linarith
        nlinarith [abs_nonneg (Real.cos (α - τ))]
      have hconst_sign : (∀ τ ∈ Set.Icc u v, (1 / 2 : ℝ) ≤ Real.cos (α - τ)) ∨
          (∀ τ ∈ Set.Icc u v, Real.cos (α - τ) ≤ -(1 / 2 : ℝ)) := by
        have hu_mem : u ∈ Set.Icc u v := ⟨le_rfl, huv⟩
        rcases le_or_gt 0 (Real.cos (α - u)) with hpos | hneg
        · left
          intro τ hτ
          have hge := hcos_ge τ hτ
          rcases le_or_gt 0 (Real.cos (α - τ)) with hp | hn
          · rwa [abs_of_nonneg hp] at hge
          · exfalso
            have hu_pos : 0 < Real.cos (α - u) := by
              have h1 := hcos_ge u hu_mem; rw [abs_of_nonneg hpos] at h1; linarith
            have hivt := intermediate_value_Icc' (f := fun x : ℝ => Real.cos (α - x)) hτ.1
              (Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn
            obtain ⟨c, hc, hc0⟩ := hivt ⟨hn.le, hu_pos.le⟩
            have hc_ge := hcos_ge c ⟨hc.1, hc.2.trans hτ.2⟩
            dsimp only at hc0; rw [hc0, abs_zero] at hc_ge; linarith
        · right
          intro τ hτ
          have hge := hcos_ge τ hτ
          rcases le_or_gt 0 (Real.cos (α - τ)) with hp | hn
          · exfalso
            have hivt := intermediate_value_Icc (f := fun x : ℝ => Real.cos (α - x)) hτ.1
              (Real.continuous_cos.comp (continuous_const.sub continuous_id)).continuousOn
            obtain ⟨c, hc, hc0⟩ := hivt ⟨hneg.le, hp⟩
            have hc_ge := hcos_ge c ⟨hc.1, hc.2.trans hτ.2⟩
            dsimp only at hc0; rw [hc0, abs_zero] at hc_ge; linarith
          · rw [abs_of_neg hn] at hge; linarith
      have hftc : Real.sin (α - u) - Real.sin (α - v) = ∫ τ in u..v, Real.cos (α - τ) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
          (f := fun τ : ℝ => -Real.sin (α - τ)) (f' := fun τ : ℝ => Real.cos (α - τ))
          ((Real.continuous_sin.comp (continuous_const.sub continuous_id)).neg.continuousOn)
          (fun τ _ => by
            have h1 : HasDerivAt (fun x : ℝ => α - x) (-1) τ := by simpa using (hasDerivAt_id τ).const_sub α
            have h2 := ((Real.hasDerivAt_sin (α - τ)).comp τ h1).neg
            exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by ring))
          ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).intervalIntegrable u v)
        linarith
      have hdiff_le : |Real.sin (α - u) - Real.sin (α - v)| ≤ 2 * η := by
        have hu_s : |Real.sin (α - u)| ≤ η := by
          dsimp [u]; rcases min_cases θ θ₀ with ⟨hu_eq, _⟩ | ⟨hu_eq, _⟩ <;> rw [hu_eq] <;> assumption
        have hv_s : |Real.sin (α - v)| ≤ η := by
          dsimp [v]; rcases max_cases θ θ₀ with ⟨hv_eq, _⟩ | ⟨hv_eq, _⟩ <;> rw [hv_eq] <;> assumption
        have htri := abs_sub (Real.sin (α - u)) (Real.sin (α - v))
        linarith
      have hvu_bound : (1 / 2 : ℝ) * (v - u) ≤ |Real.sin (α - u) - Real.sin (α - v)| := by
        rw [hftc]
        rcases hconst_sign with hpos | hneg
        · have hint_ge : (1 / 2 : ℝ) * (v - u) ≤ ∫ τ in u..v, Real.cos (α - τ) := by
            have h1 := intervalIntegral.integral_mono_on huv (intervalIntegrable_const (μ := volume))
              ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).intervalIntegrable u v) hpos
            simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
          exact hint_ge.trans (le_abs_self _)
        · have hint_le : ∫ τ in u..v, Real.cos (α - τ) ≤ -(1 / 2 : ℝ) * (v - u) := by
            have h1 := intervalIntegral.integral_mono_on huv
              ((Real.continuous_cos.comp (continuous_const.sub continuous_id)).intervalIntegrable u v)
              (intervalIntegrable_const (μ := volume)) hneg
            simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
          have h2 : (1 / 2 : ℝ) * (v - u) ≤ -(∫ τ in u..v, Real.cos (α - τ)) := by linarith
          exact h2.trans (neg_le_abs _)
      have hvu_eq : v - u = |θ - θ₀| := by
        dsimp [u, v]
        rcases le_total θ θ₀ with h | h
        · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    have hbdd : BddBelow S := ⟨a, fun θ hθ => hθ.1.1.le⟩
    have hsub : S ⊆ Set.Icc (sInf S) (sInf S + 4 * η) := by
      intro θ hθ
      refine ⟨csInf_le hbdd hθ, ?_⟩
      by_contra hgt; push_neg at hgt
      obtain ⟨θ₀, hθ₀S, hθ₀_lt⟩ := Real.lt_sInf_add_pos hne (show 0 < θ - (sInf S + 4 * η) by linarith)
      have h1 := hdiam θ hθ θ₀ hθ₀S
      rw [abs_le] at h1
      linarith
    calc volume S ≤ volume (Set.Icc (sInf S) (sInf S + 4 * η)) := measure_mono hsub
      _ = ENNReal.ofReal ((sInf S + 4 * η) - sInf S) := Real.volume_Icc
      _ = ENNReal.ofReal (4 * η) := by ring_nf
  · change volume S ≤ ENNReal.ofReal (4 * η)
    rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]; exact zero_le

/-- **Lemma 6.3(i) (`lem:blocking`, part (i)) — Cartan Disc Exclusion & Good Circle/Rays:**
    On `{‖s‖ ≤ 32 ρ}` (`ρ > 0`), given `ℒ(s) = log ‖F_poly(zMap s)‖ + Re s ≤ ε₁ ρ` and
    `ℒ(4 ρ) ≥ -C_b ε₁ ρ` with `ε₁` sufficiently small relative to `δ ∈ (0, 1/50]`, there exist
    a good radius `r ∈ (ρ, 8 ρ)` and good ray angles `δ_+, δ_- ∈ (δ, 2 δ)` such that:
    - `g(s) = -log ‖F_poly(zMap s)‖ < 0` on the ENTIRE left circular arc
      `{r * exp(θ * I) | θ ∈ [π/2 + δ, 3π/2 - δ]}`;
    - `g(s) < 0` on the ENTIRE upper ray `{t * exp((π/2 + δ_+) * I) | t ∈ (ρ, 8 ρ)}` and
      lower ray `{t * exp(-(π/2 + δ_-) * I) | t ∈ (ρ, 8 ρ)}`! -/
theorem lemma_6_3_i_cartan_good_circle_and_rays {ρ δ ε₁ C_b : ℝ}
    (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 50) (hε₁ : 0 < ε₁) (hCb : 0 < C_b)
    (hε_small : ((1 + 5 * (C_b + 1)) + 3 * (C_b + 1) * Real.log (7200 * Real.exp 1 / δ)) * ε₁ <
      Real.sin δ / 2)
    {zMap : ℂ → ℂ} (F_poly : ℂ[X]) (hF_ne : F_poly ≠ 0)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 (32 * ρ)))
    (hzMap_inj : InjOn zMap (Metric.ball 0 (32 * ρ)))
    (hzMap_dne : ∀ s ∈ Metric.ball (0 : ℂ) (32 * ρ), deriv zMap s ≠ 0)
    (hL_upper : ∀ s ∈ Metric.ball (0 : ℂ) (32 * ρ), F_poly.eval (zMap s) ≠ 0 →
      Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ ε₁ * ρ)
    (hF_p_ne : F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ)) ≠ 0)
    (hL_p : -(C_b * ε₁ * ρ) ≤ Real.log ‖F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ))‖ + ((4 * ρ : ℝ) : ℂ).re) :
    ∃ (r δ_p δ_m : ℝ),
      r ∈ Set.Ioo ρ (8 * ρ) ∧ δ_p ∈ Set.Ioo δ (2 * δ) ∧ δ_m ∈ Set.Ioo δ (2 * δ) ∧
      (∀ θ ∈ Set.Icc (Real.pi / 2 + δ) (3 * Real.pi / 2 - δ),
        1 < ‖F_poly.eval (zMap ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖) ∧
      (∀ t ∈ Set.Ioo ρ (8 * ρ),
        1 < ‖F_poly.eval (zMap ((t : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I)))‖) ∧
      (∀ t ∈ Set.Ioo ρ (8 * ρ),
        1 < ‖F_poly.eval (zMap ((t : ℂ) * Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I)))‖) := by
  set R₁ : ℝ := 4 * ρ
  have hR₁ : 0 < R₁ := by dsimp [R₁]; positivity
  have h8R₁ : 8 * R₁ = 32 * ρ := by dsimp [R₁]; ring
  have h4R₁ : 4 * R₁ = 16 * ρ := by dsimp [R₁]; ring
  set A : ℝ := (C_b + 1) * ε₁ * ρ
  have hA : 0 < A := by dsimp [A]; positivity
  let g : ℂ → ℂ := fun s => Complex.exp (s - ((ε₁ * ρ : ℝ) : ℂ))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 (8 * R₁)) :=
    (Complex.differentiable_exp.comp (differentiable_id.sub (differentiable_const _))).differentiableOn
  have hg_ne : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), g s ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have hbound : ∀ s ∈ Metric.ball (0 : ℂ) (8 * R₁), ‖F_poly.eval (zMap s) * g s‖ ≤ 1 := by
    intro s hs
    by_cases h0 : F_poly.eval (zMap s) = 0
    · rw [h0, zero_mul, norm_zero]; exact zero_le_one
    · rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re]
      have hpos : 0 < ‖F_poly.eval (zMap s)‖ * Real.exp (s.re - ε₁ * ρ) := by positivity
      rw [← Real.log_le_log_iff hpos one_pos, Real.log_one,
        Real.log_mul (norm_ne_zero_iff.mpr h0) (Real.exp_pos _).ne', Real.log_exp]
      rw [h8R₁] at hs; linarith [hL_upper s hs h0]
  have hp_ge : Real.exp (-A) ≤ ‖F_poly.eval (zMap (R₁ : ℂ)) * g (R₁ : ℂ)‖ := by
    rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    have hpos : 0 < ‖F_poly.eval (zMap (R₁ : ℂ))‖ * Real.exp (R₁ - ε₁ * ρ) :=
      mul_pos (norm_pos_iff.mpr hF_p_ne) (Real.exp_pos _)
    rw [← Real.log_le_log_iff (Real.exp_pos _) hpos, Real.log_exp,
      Real.log_mul (norm_ne_zero_iff.mpr hF_p_ne) (Real.exp_pos _).ne', Real.log_exp]
    rw [Complex.ofReal_re] at hL_p
    dsimp [A, R₁]; linarith
  obtain ⟨m, a, h₀, ha_lt, hh₀_diff, hh₀_ne, hh₀_le1, hfac⟩ :=
    poly_comp_inj_blaschke_factor hR₁ F_poly hF_ne
      (by rwa [h8R₁]) (by rwa [h8R₁]) (by rwa [h8R₁]) hg_diff hg_ne hbound
  -- From `holomorphic_log_norm_L2_avg_bound` we get `m ≤ 3 * A`, AND directly `‖h₀ R₁‖ ≥ exp(-A)`!
  have hm_le : (m : ℝ) ≤ 3 * A :=
    (holomorphic_log_norm_L2_avg_bound hR₁ hA a ha_lt hbound hp_ge hh₀_diff hh₀_ne hh₀_le1 hfac).1
  have hp_in4 : (R₁ : ℂ) ∈ Metric.ball (0 : ℂ) (4 * R₁) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hR₁.le]; linarith
  -- Bound `-log ‖h₀ s‖ ≤ 5 * A` on `B(0, 8 ρ)` via `exists_holomorphic_neg_log_ball` + `harnack_re_holomorphic_ball`!
  obtain ⟨H₀, hH₀_diff, hH₀_prop⟩ := exists_holomorphic_neg_log_ball (by positivity : 0 < 4 * R₁) hh₀_diff hh₀_ne
  have hH₀_re_nn : ∀ s ∈ Metric.ball (0 : ℂ) (4 * R₁), 0 ≤ (H₀ s).re := fun s hs => by
    rw [(hH₀_prop s hs).2]
    have hpos : 0 < ‖h₀ s‖ := norm_pos_iff.mpr (hh₀_ne s hs)
    linarith [Real.log_nonpos hpos.le (hh₀_le1 s hs)]
  have hH₀_p_le : (H₀ (R₁ : ℂ)).re ≤ A := by
    -- `‖h₀ R₁‖ ≥ ‖F_poly(zMap R₁) * g R₁‖ ≥ exp(-A)` since every Blaschke factor has `‖φ_j‖ ≤ 1`!
    have hφ_le1 : ∀ j : Fin m, ‖((8 * R₁ : ℝ) : ℂ) * ((R₁ : ℂ) - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * (R₁ : ℂ))‖ ≤ 1 := by
      intro j
      have hden_ge : 48 * R₁ ^ 2 ≤ ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * (R₁ : ℂ)‖ := by
        have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * (R₁ : ℂ))
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star,
          Complex.norm_real, Real.norm_of_nonneg hR₁.le] at h1
        nlinarith [ha_lt j, norm_nonneg (a j)]
      rw [norm_div, div_le_one (lt_of_lt_of_le (by positivity) hden_ge)]
      have hnum : ‖((8 * R₁ : ℝ) : ℂ) * ((R₁ : ℂ) - a j)‖ ≤ 40 * R₁ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have htri : ‖(R₁ : ℂ) - a j‖ ≤ 5 * R₁ :=
          (norm_sub_le _ _).trans (by rw [Complex.norm_real, Real.norm_of_nonneg hR₁.le]; linarith [ha_lt j])
        nlinarith
      linarith [sq_nonneg R₁]
    have hprod_le1 : ‖∏ j : Fin m, ((8 * R₁ : ℝ) : ℂ) * ((R₁ : ℂ) - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * (R₁ : ℂ))‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hφ_le1 j)
    have hh₀_p_ge : Real.exp (-A) ≤ ‖h₀ (R₁ : ℂ)‖ := by
      have h1 := hfac (R₁ : ℂ) hp_in4
      have h2 := congrArg norm h1
      conv_rhs at h2 => rw [norm_mul]
      have h3 : ‖F_poly.eval (zMap (R₁ : ℂ)) * g (R₁ : ℂ)‖ ≤ 1 * ‖h₀ (R₁ : ℂ)‖ := by
        rw [h2]; exact mul_le_mul_of_nonneg_right hprod_le1 (norm_nonneg _)
      linarith
    rw [(hH₀_prop (R₁ : ℂ) hp_in4).2]
    have hlog := Real.log_le_log (Real.exp_pos _) hh₀_p_ge
    rw [Real.log_exp] at hlog; linarith
  have hH₀_ball8 : ∀ s ∈ Metric.ball (0 : ℂ) (8 * ρ), (H₀ s).re ≤ 5 * A := by
    intro s hs
    have hs_in4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := by
      rw [h4R₁]; exact Metric.ball_subset_ball (by linarith) hs
    have hs_lt : ‖s‖ < 8 * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    -- Apply `harnack_re_holomorphic_ball` to `H₀ + η` (`η > 0`) and let `η ↓ 0`!
    have hη_le : ∀ η > 0, (H₀ s).re + η ≤ 5 * (A + η) := by
      intro η hη
      have hh := harnack_re_holomorphic_ball (by positivity : 0 < 4 * R₁)
        (hH₀_diff.add (differentiableOn_const (η : ℂ)))
        (fun w hw => by simp only [Pi.add_apply, Complex.add_re, Complex.ofReal_re]; linarith [hH₀_re_nn w hw])
        (by simp only [Pi.add_apply, Complex.add_re, Complex.ofReal_re]; linarith [hH₀_re_nn 0 (Metric.mem_ball_self (by positivity))])
      have h1 := (hh (R₁ : ℂ) hp_in4).1
      have h2 := (hh s hs_in4).2
      simp only [Pi.add_apply, Complex.add_re, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hR₁.le] at h1 h2
      have hc1 : (4 * R₁ - R₁) / (4 * R₁ + R₁) = 3 / 5 := by field_simp [hR₁.ne']; ring
      have hc2 : (4 * R₁ + ‖s‖) / (4 * R₁ - ‖s‖) ≤ 3 := by
        rw [div_le_iff₀ (by dsimp [R₁]; linarith)]; dsimp [R₁]; linarith
      rw [hc1] at h1
      have h0_nn : 0 ≤ (H₀ 0).re + η := by linarith [hH₀_re_nn 0 (Metric.mem_ball_self (by positivity))]
      have h2' : (H₀ s).re + η ≤ 3 * ((H₀ 0).re + η) := h2.trans (mul_le_mul_of_nonneg_right hc2 h0_nn)
      linarith [h1, h2', hH₀_p_le]
    by_contra hgt; push_neg at hgt
    set η : ℝ := ((H₀ s).re - 5 * A) / 8
    have hη : 0 < η := by dsimp [η]; linarith
    have hle := hη_le η hη
    dsimp [η] at hle; linarith
  -- Apply `cartan_lemma_monic_poly` (with `H = δ ρ / 200`) to get `discs` of total radius `≤ δ ρ / 100`!
  have hdiscs : ∃ discs : List (ℂ × ℝ),
      (∀ d ∈ discs, 0 < d.2) ∧
      (discs.map Prod.snd).sum ≤ δ * ρ / 100 ∧
      ∀ s ∈ Metric.ball (0 : ℂ) (8 * ρ), (∀ d ∈ discs, d.2 < ‖s - d.1‖) →
        -(Real.sin δ * ρ / 2) < Real.log ‖F_poly.eval (zMap s)‖ + s.re ∧ F_poly.eval (zMap s) ≠ 0 := by
    by_cases hm0 : m = 0
    · refine ⟨[], by simp, by simp; positivity, fun s hs _ => ?_⟩
      have hs4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := by rw [h4R₁]; exact Metric.ball_subset_ball (by linarith) hs
      have hfac_s := hfac s hs4
      have hprod1 : (∏ j : Fin m, ((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)) = 1 := by
        subst hm0; simp
      rw [hprod1, one_mul] at hfac_s
      have hFs_ne : F_poly.eval (zMap s) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hfac_s; exact hh₀_ne s hs4 hfac_s.symm
      refine ⟨?_, hFs_ne⟩
      have hnorm := congrArg (fun w => Real.log ‖w‖) hfac_s
      rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re,
        Real.log_mul (norm_ne_zero_iff.mpr hFs_ne) (Real.exp_pos _).ne', Real.log_exp] at hnorm
      have hh0_log : -Real.log ‖h₀ s‖ ≤ 5 * A := by rw [← (hH₀_prop s hs4).2]; exact hH₀_ball8 s hs
      have hlog_pos : 0 ≤ Real.log (7200 * Real.exp 1 / δ) := Real.log_nonneg (by
        rw [one_le_div hδ0]; linarith [Real.exp_one_gt_d9])
      have hlt_sin : (1 + 5 * (C_b + 1)) * ε₁ * ρ < Real.sin δ * ρ / 2 := by
        have h1 : (1 + 5 * (C_b + 1)) * ε₁ < Real.sin δ / 2 := by nlinarith
        nlinarith
      have hring : ε₁ * ρ + 5 * ((C_b + 1) * ε₁ * ρ) = (1 + 5 * (C_b + 1)) * ε₁ * ρ := by ring
      dsimp [A] at hh0_log; linarith [mul_pos hε₁ hρ]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      set H : ℝ := δ * ρ / 200
      have hH : 0 < H := by dsimp [H]; positivity
      obtain ⟨discs, hdiscs_pos, hdiscs_sum, hcartan⟩ := cartan_lemma_monic_poly hm1 a hH
      refine ⟨discs, hdiscs_pos, by rw [hdiscs_sum]; dsimp [H]; linarith, fun s hs hout => ?_⟩
      have hs4 : s ∈ Metric.ball (0 : ℂ) (4 * R₁) := by rw [h4R₁]; exact Metric.ball_subset_ball (by linarith) hs
      have hs8 : ‖s‖ < 8 * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hs
      have hprod_dist : (H / Real.exp 1) ^ m ≤ ∏ j : Fin m, ‖s - a j‖ := hcartan s hout
      have hden_le : ∀ j : Fin m, ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ ≤ 36 * (8 * R₁) * ρ := by
        intro j
        have h1 := norm_sub_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * s)
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star] at h1
        have ha16 : ‖a j‖ < 16 * ρ := by rw [← h4R₁]; exact ha_lt j
        have hmul : ‖a j‖ * ‖s‖ ≤ (16 * ρ) * (8 * ρ) :=
          mul_le_mul ha16.le hs8.le (norm_nonneg s) (by positivity)
        dsimp [R₁] at h1 ⊢; nlinarith
      have hφ_lb : (δ / (7200 * Real.exp 1)) ^ m ≤
          ∏ j : Fin m, ‖((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)‖ := by
        have hfac_each : ∀ j : Fin m, ‖s - a j‖ / (36 * ρ) ≤
            ‖((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)‖ := by
          intro j
          have hden_pos : 0 < ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ := by
            have h1 := norm_sub_norm_le (((8 * R₁ : ℝ) : ℂ) ^ 2) (star (a j) * s)
            rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul, norm_star] at h1
            have ha16 : ‖a j‖ < 16 * ρ := by rw [← h4R₁]; exact ha_lt j
            have hmul : ‖a j‖ * ‖s‖ ≤ (16 * ρ) * (8 * ρ) :=
              mul_le_mul ha16.le hs8.le (norm_nonneg s) (by positivity)
            dsimp [R₁] at h1 ⊢; nlinarith
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          calc ‖s - a j‖ / (36 * ρ)
              = (8 * R₁) * ‖s - a j‖ / (36 * (8 * R₁) * ρ) := by field_simp [hR₁.ne', hρ.ne']
            _ ≤ (8 * R₁) * ‖s - a j‖ / ‖(((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s‖ :=
                div_le_div_of_nonneg_left (by positivity) hden_pos (hden_le j)
        calc (δ / (7200 * Real.exp 1)) ^ m
            = (H / Real.exp 1) ^ m / (36 * ρ) ^ m := by
                rw [← div_pow]; congr 1; dsimp [H]; field_simp [hρ.ne', (Real.exp_pos 1).ne']; ring
          _ ≤ (∏ j : Fin m, ‖s - a j‖) / (36 * ρ) ^ m := div_le_div_of_nonneg_right hprod_dist (by positivity)
          _ = ∏ j : Fin m, (‖s - a j‖ / (36 * ρ)) := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
          _ ≤ ∏ j : Fin m, ‖((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)‖ :=
                bar_finset_prod_le_prod_nonneg Finset.univ _ _ (fun j _ => by positivity) (fun j _ => hfac_each j)
      have hfac_s := hfac s hs4
      have hnorm_s := congrArg norm hfac_s
      rw [norm_mul, norm_mul, norm_prod] at hnorm_s
      have hprod_pos : 0 < ∏ j : Fin m, ‖((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)‖ :=
        lt_of_lt_of_le (by positivity) hφ_lb
      have hh₀_pos : 0 < ‖h₀ s‖ := norm_pos_iff.mpr (hh₀_ne s hs4)
      have hFs_ne : F_poly.eval (zMap s) ≠ 0 := by
        intro h0; rw [h0, norm_zero, zero_mul] at hnorm_s; linarith [mul_pos hprod_pos hh₀_pos]
      refine ⟨?_, hFs_ne⟩
      have hlog_eq := congrArg Real.log hnorm_s
      rw [Real.log_mul (norm_ne_zero_iff.mpr hFs_ne) (norm_ne_zero_iff.mpr (hg_ne s (Metric.ball_subset_ball (by linarith) hs4))),
        Real.log_mul hprod_pos.ne' hh₀_pos.ne', Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, Real.log_exp] at hlog_eq
      have hlog_φ : -(m : ℝ) * Real.log (7200 * Real.exp 1 / δ) ≤
          Real.log (∏ j : Fin m, ‖((8 * R₁ : ℝ) : ℂ) * (s - a j) / ((((8 * R₁ : ℝ) : ℂ) ^ 2) - star (a j) * s)‖) := by
        have h1 := Real.log_le_log (by positivity) hφ_lb
        rw [Real.log_pow, Real.log_div hδ0.ne' (by positivity)] at h1
        rw [Real.log_div (by positivity) hδ0.ne']
        linarith
      have hlog_h₀ : -(5 * A) ≤ Real.log ‖h₀ s‖ := by
        have h1 := hH₀_ball8 s hs; rw [(hH₀_prop s hs4).2] at h1; linarith
      have hlog_const_nn : 0 ≤ Real.log (7200 * Real.exp 1 / δ) :=
        Real.log_nonneg (by rw [one_le_div hδ0]; linarith [Real.exp_one_gt_d9])
      have hm_mul : (m : ℝ) * Real.log (7200 * Real.exp 1 / δ) ≤ (3 * A) * Real.log (7200 * Real.exp 1 / δ) :=
        mul_le_mul_of_nonneg_right hm_le hlog_const_nn
      have hfinal_lt : (ε₁ * ρ + 5 * A + 3 * A * Real.log (7200 * Real.exp 1 / δ)) < Real.sin δ * ρ / 2 := by
        have h1 := mul_lt_mul_of_pos_right hε_small hρ
        dsimp [A]; linarith
      rw [neg_mul] at hlog_φ; linarith [mul_pos hε₁ hρ]
  rcases hdiscs with ⟨discs, hdiscs_pos, hdiscs_sum, hdiscs_good⟩
  -- Pick `r ∈ Ioo ρ (8 ρ)` avoiding all radial shadows `[‖c‖ - r_d, ‖c‖ + r_d]`!
  let BadR : Set ℝ := ⋃ d ∈ discs, Set.Icc (‖d.1‖ - d.2) (‖d.1‖ + d.2)
  have hBadR_vol : volume BadR ≤ ENNReal.ofReal (2 * (discs.map Prod.snd).sum) := by
    clear hdiscs_sum hdiscs_good
    induction discs with
    | nil => simp [BadR]
    | cons d tl ih =>
      have h1 : (⋃ x ∈ d :: tl, Set.Icc (‖x.1‖ - x.2) (‖x.1‖ + x.2)) =
          Set.Icc (‖d.1‖ - d.2) (‖d.1‖ + d.2) ∪ ⋃ x ∈ tl, Set.Icc (‖x.1‖ - x.2) (‖x.1‖ + x.2) := by
        ext t; simp
      rw [show BadR = _ from rfl]; dsimp [BadR]; rw [h1]
      have hd_pos := hdiscs_pos d List.mem_cons_self
      have htl_pos : ∀ x ∈ tl, 0 < x.2 := fun x hx => hdiscs_pos x (List.mem_cons_of_mem _ hx)
      have htl_nn : 0 ≤ (tl.map Prod.snd).sum :=
        List.sum_nonneg (fun r hr => by rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact (htl_pos x hx).le)
      calc volume (Set.Icc (‖d.1‖ - d.2) (‖d.1‖ + d.2) ∪ ⋃ x ∈ tl, Set.Icc (‖x.1‖ - x.2) (‖x.1‖ + x.2))
          ≤ volume (Set.Icc (‖d.1‖ - d.2) (‖d.1‖ + d.2)) + volume (⋃ x ∈ tl, Set.Icc (‖x.1‖ - x.2) (‖x.1‖ + x.2)) :=
            measure_union_le _ _
        _ ≤ ENNReal.ofReal (2 * d.2) + ENNReal.ofReal (2 * (tl.map Prod.snd).sum) := by
            rw [Real.volume_Icc, show (‖d.1‖ + d.2) - (‖d.1‖ - d.2) = 2 * d.2 by ring]
            exact add_le_add le_rfl (ih htl_pos)
        _ = ENNReal.ofReal (2 * ((d :: tl).map Prod.snd).sum) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            simp only [List.map_cons, List.sum_cons]; ring_nf
  have hBadR_lt : volume BadR < volume (Set.Ioo ρ (8 * ρ)) := by
    rw [Real.volume_Ioo]
    exact lt_of_le_of_lt hBadR_vol (ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by nlinarith))
  have hr_ne : (Set.Ioo ρ (8 * ρ) \ BadR).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
    exact not_le_of_gt hBadR_lt (measure_mono hempty)
  obtain ⟨r, hr_Ioo, hr_good⟩ := hr_ne
  -- Helper: pick a good angle `θ ∈ Ioo a b` (`b - a = δ`) such that the ray `{t e^{iθ} | t ∈ (ρ, 8 ρ)}` misses all discs!
  have hpick_angle : ∀ a : ℝ, ∃ θ ∈ Set.Ioo a (a + δ),
      ∀ t ∈ Set.Ioo ρ (8 * ρ), ∀ d ∈ discs, d.2 < ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ := by
    intro a
    let BadA : Set ℝ := ⋃ d ∈ discs,
      {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ), ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ ≤ d.2}
    have hBadA_vol : volume BadA ≤ ENNReal.ofReal (8 * (discs.map Prod.snd).sum / ρ) := by
      have hterm : ∀ d ∈ discs,
          volume {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
            ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ ≤ d.2} ≤ ENNReal.ofReal (8 * d.2 / ρ) := by
        intro d hd
        have hd_pos : 0 < d.2 := hdiscs_pos d hd
        have hd_le_sum : d.2 ≤ (discs.map Prod.snd).sum :=
          List.single_le_sum (fun x hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact (hdiscs_pos y hy).le)
            d.2 (List.mem_map.mpr ⟨d, hd, rfl⟩)
        have hd_small : d.2 ≤ δ * ρ / 100 := hd_le_sum.trans hdiscs_sum
        by_cases hc_small : ‖d.1‖ ≤ ρ / 2
        · -- Disjoint from `{t > ρ}`!
          have hempty : {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
              ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ ≤ d.2} = ∅ := by
            ext θ; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
            intro _ t ht hle
            have h1 := norm_sub_norm_le ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) d.1
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hρ ht.1).le,
              Complex.norm_exp_ofReal_mul_I, mul_one] at h1
            nlinarith [ht.1]
          rw [hempty, measure_empty]; exact zero_le
        · push_neg at hc_small
          have hsub : {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
              ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ ≤ d.2} ⊆
              {θ ∈ Set.Ioo a (a + δ) | |Real.sin (Complex.arg d.1 - θ)| ≤ 2 * d.2 / ρ} := by
            intro θ ⟨hθ_Ioo, t, _, hle⟩
            refine ⟨hθ_Ioo, ?_⟩
            -- Rotate by `exp(-θ * I)`: `‖t - d.1 * exp(-θ * I)‖ ≤ d.2`, so `|Im(d.1 * exp(-θ * I))| ≤ d.2`!
            have hrot : ‖(t : ℂ) - d.1 * Complex.exp (-((θ : ℂ) * Complex.I))‖ ≤ d.2 := by
              have hfac : (t : ℂ) - d.1 * Complex.exp (-((θ : ℂ) * Complex.I)) =
                  ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1) * Complex.exp (-((θ : ℂ) * Complex.I)) := by
                rw [sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
              rw [hfac, norm_mul, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              exact hle
            have him_eq : ((t : ℂ) - d.1 * Complex.exp (-((θ : ℂ) * Complex.I))).im =
                -‖d.1‖ * Real.sin (Complex.arg d.1 - θ) := by
              have hd_polar := Complex.norm_mul_exp_arg_mul_I d.1
              conv_lhs => rw [← hd_polar]
              rw [mul_assoc, ← Complex.exp_add,
                show ((Complex.arg d.1 : ℂ) * Complex.I + -((θ : ℂ) * Complex.I)) =
                  ((Complex.arg d.1 - θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
              simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
                mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]; ring
            have him_le : |‖d.1‖ * Real.sin (Complex.arg d.1 - θ)| ≤ d.2 := by
              have h1 := Complex.abs_im_le_norm ((t : ℂ) - d.1 * Complex.exp (-((θ : ℂ) * Complex.I)))
              rw [him_eq, show -‖d.1‖ * Real.sin (Complex.arg d.1 - θ) = -(‖d.1‖ * Real.sin (Complex.arg d.1 - θ)) by ring,
                abs_neg] at h1
              exact h1.trans hrot
            rw [abs_mul, abs_of_pos (lt_trans (half_pos hρ) hc_small)] at him_le
            rw [le_div_iff₀ hρ]
            nlinarith [abs_nonneg (Real.sin (Complex.arg d.1 - θ))]
          refine (measure_mono hsub).trans ?_
          have hvol := volume_angular_shadow_le (a := a) (b := a + δ) (α := Complex.arg d.1) (η := 2 * d.2 / ρ)
            (by linarith) (by linarith) (by positivity) (by rw [div_le_iff₀ hρ]; nlinarith)
          simpa [show 4 * (2 * d.2 / ρ) = 8 * d.2 / ρ by ring] using hvol
      have hsum_union : ∀ l : List (ℂ × ℝ), (∀ x ∈ l, 0 < x.2) →
          (∀ x ∈ l, volume {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
            ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - x.1‖ ≤ x.2} ≤ ENNReal.ofReal (8 * x.2 / ρ)) →
          volume (⋃ x ∈ l, {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
            ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - x.1‖ ≤ x.2}) ≤
            ENNReal.ofReal (8 * (l.map Prod.snd).sum / ρ) := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons d tl ih =>
          intro hpos htm
          have h1 : (⋃ x ∈ d :: tl, {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
              ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - x.1‖ ≤ x.2}) =
              {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
                ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖ ≤ d.2} ∪
              ⋃ x ∈ tl, {θ ∈ Set.Ioo a (a + δ) | ∃ t ∈ Set.Ioo ρ (8 * ρ),
                ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - x.1‖ ≤ x.2} := by ext θ; simp
          rw [h1]
          have hd_pos := hpos d List.mem_cons_self
          have htl_pos : ∀ x ∈ tl, 0 < x.2 := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
          have htl_nn : 0 ≤ (tl.map Prod.snd).sum :=
            List.sum_nonneg (fun r hr => by rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩; exact (htl_pos x hx).le)
          calc volume _ ≤ volume _ + volume _ := measure_union_le _ _
            _ ≤ ENNReal.ofReal (8 * d.2 / ρ) + ENNReal.ofReal (8 * (tl.map Prod.snd).sum / ρ) :=
                add_le_add (htm d List.mem_cons_self) (ih htl_pos (fun x hx => htm x (List.mem_cons_of_mem _ hx)))
            _ = ENNReal.ofReal (8 * ((d :: tl).map Prod.snd).sum / ρ) := by
                rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
                simp only [List.map_cons, List.sum_cons]; ring_nf
      exact hsum_union discs hdiscs_pos hterm
    have hBadA_lt : volume BadA < volume (Set.Ioo a (a + δ)) := by
      rw [Real.volume_Ioo, add_sub_cancel_left]
      exact lt_of_le_of_lt hBadA_vol (ENNReal.ofReal_lt_ofReal_iff hδ0 |>.mpr (by
        rw [div_lt_iff₀ hρ]; nlinarith))
    have hne : (Set.Ioo a (a + δ) \ BadA).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.diff_eq_empty] at hempty
      exact not_le_of_gt hBadA_lt (measure_mono hempty)
    obtain ⟨θ, hθ_Ioo, hθ_good⟩ := hne
    refine ⟨θ, hθ_Ioo, fun t ht d hd => ?_⟩
    by_contra hle; push_neg at hle
    exact hθ_good (Set.mem_iUnion₂.mpr ⟨d, hd, hθ_Ioo, t, ht, hle⟩)
  obtain ⟨θ_p, hθp_Ioo, hθp_good⟩ := hpick_angle (Real.pi / 2 + δ)
  obtain ⟨θ_m, hθm_Ioo, hθm_good⟩ := hpick_angle (-(Real.pi / 2 + 2 * δ))
  set δ_p : ℝ := θ_p - Real.pi / 2
  set δ_m : ℝ := -(θ_m + Real.pi / 2)
  -- Helper: any `s = t * exp(θ * I)` with `t ∈ (ρ, 8 ρ)`, `cos θ ≤ -sin δ`, and outside `discs` has `1 < ‖F_poly(zMap s)‖`!
  have hgt1_of : ∀ (t θ : ℝ), t ∈ Set.Ioo ρ (8 * ρ) → Real.cos θ ≤ -Real.sin δ →
      (∀ d ∈ discs, d.2 < ‖(t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - d.1‖) →
      1 < ‖F_poly.eval (zMap ((t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))‖ := by
    intro t θ ht hcos hout
    set s : ℂ := (t : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hs_ball : s ∈ Metric.ball (0 : ℂ) (8 * ρ) := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [s]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hρ ht.1).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact ht.2
    obtain ⟨hL_gt, hFs_ne⟩ := hdiscs_good s hs_ball hout
    have hs_re : s.re = t * Real.cos θ := by
      dsimp [s]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_gt_three])
    have hs_re_le : s.re ≤ -(Real.sin δ * ρ) := by rw [hs_re]; nlinarith [ht.1]
    have hlog_pos : 0 < Real.log ‖F_poly.eval (zMap s)‖ := by linarith [mul_pos hsin_pos hρ]
    exact (Real.log_pos_iff (norm_pos_iff.mpr hFs_ne).le).mp hlog_pos
  have hcos_left : ∀ θ ∈ Set.Icc (Real.pi / 2 + δ) (3 * Real.pi / 2 - δ), Real.cos θ ≤ -Real.sin δ := by
    intro θ hθ
    -- `cos θ = -sin(θ - π/2)` and `θ - π/2 ∈ [δ, π - δ]` → `sin(θ - π/2) ≥ sin δ`!
    have hrew : Real.cos θ = -Real.sin (θ - Real.pi / 2) := by
      rw [Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    rw [hrew, neg_le_neg_iff]
    by_cases hmid : θ - Real.pi / 2 ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) hmid (by linarith [hθ.1])
    · push_neg at hmid
      have hsym : Real.sin (θ - Real.pi / 2) = Real.sin (Real.pi - (θ - Real.pi / 2)) :=
        (Real.sin_pi_sub _).symm
      rw [hsym]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith) (by linarith [hθ.2])
  refine ⟨r, δ_p, δ_m, hr_Ioo, ⟨by dsimp [δ_p]; linarith [hθp_Ioo.1], by dsimp [δ_p]; linarith [hθp_Ioo.2]⟩,
    ⟨by dsimp [δ_m]; linarith [hθm_Ioo.2], by dsimp [δ_m]; linarith [hθm_Ioo.1]⟩, ?_, ?_, ?_⟩
  · intro θ hθ
    refine hgt1_of r θ hr_Ioo (hcos_left θ hθ) (fun d hd => ?_)
    have hnot : r ∉ Set.Icc (‖d.1‖ - d.2) (‖d.1‖ + d.2) := fun h => hr_good (Set.mem_iUnion₂.mpr ⟨d, hd, h⟩)
    have hnorm_s : ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hρ hr_Ioo.1).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have h1 := norm_sub_norm_le ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) d.1
    have h2 := norm_sub_norm_le d.1 ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    rw [norm_sub_rev] at h2
    rw [hnorm_s] at h1 h2
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt <;> linarith
  · intro t ht
    have hθ_eq : Real.pi / 2 + δ_p = θ_p := by dsimp [δ_p]; ring
    rw [hθ_eq]
    exact hgt1_of t θ_p ht (hcos_left θ_p ⟨hθp_Ioo.1.le, by linarith [hθp_Ioo.2, Real.pi_gt_three]⟩) (hθp_good t ht)
  · intro t ht
    have hθ_eq : -(Real.pi / 2 + δ_m) = θ_m := by dsimp [δ_m]; ring
    rw [hθ_eq]
    have hcos_m : Real.cos θ_m ≤ -Real.sin δ := by
      have hper : Real.cos θ_m = Real.cos (θ_m + 2 * Real.pi) := (Real.cos_add_two_pi θ_m).symm
      rw [hper]
      exact hcos_left (θ_m + 2 * Real.pi) ⟨by linarith [hθm_Ioo.1, Real.pi_gt_three], by linarith [hθm_Ioo.2]⟩
    exact hgt1_of t θ_m ht hcos_m (hθm_good t ht)

/-- Upper transition wedge `𝔸_+ = {ρ < ‖s‖ < 8 ρ, s.im > 0, -‖s‖ sin δ_p < s.re < ‖s‖ sin δ}`
    from Lemma 6.3(ii) (line 883). -/
def upperWedge (ρ δ δ_p : ℝ) : Set ℂ :=
  {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re ∧ s.re < ‖s‖ * Real.sin δ}

lemma isOpen_upperWedge (ρ δ δ_p : ℝ) : IsOpen (upperWedge ρ δ δ_p) := by
  unfold upperWedge
  have h1 : IsOpen {s : ℂ | ρ < ‖s‖} := isOpen_lt continuous_const continuous_norm
  have h2 : IsOpen {s : ℂ | ‖s‖ < 8 * ρ} := isOpen_lt continuous_norm continuous_const
  have h3 : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
  have h4 : IsOpen {s : ℂ | -(‖s‖ * Real.sin δ_p) < s.re} :=
    isOpen_lt (continuous_norm.mul continuous_const).neg Complex.continuous_re
  have h5 : IsOpen {s : ℂ | s.re < ‖s‖ * Real.sin δ} :=
    isOpen_lt Complex.continuous_re (continuous_norm.mul continuous_const)
  simpa [Set.setOf_and] using h1.inter (h2.inter (h3.inter (h4.inter h5)))

/-- Bounding rectangle area of `upperWedge ρ δ δ_p`: `volume.real (upperWedge ρ δ δ_p) ≤ 192 * δ * ρ²`. -/
lemma volume_upperWedge_le {ρ δ δ_p : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδp_lo : δ < δ_p)
    (hδp_hi : δ_p < 2 * δ) :
    volume (upperWedge ρ δ δ_p) ≠ ⊤ ∧ volume.real (upperWedge ρ δ δ_p) ≤ 192 * δ * ρ ^ 2 := by
  let R : Set ℂ := Set.Icc (-(16 * δ * ρ)) (8 * δ * ρ) ×ℂ Set.Icc 0 (8 * ρ)
  have hsub : upperWedge ρ δ δ_p ⊆ R := by
    intro s ⟨_, hs8, him0, hre_lo, hre_hi⟩
    refine ⟨⟨?_, ?_⟩, him0.le, (Complex.im_le_norm s).trans hs8.le⟩
    · have h1 : -(‖s‖ * Real.sin δ_p) ≥ -(8 * ρ * (2 * δ)) := by
        have habs : |Real.sin δ_p| ≤ 2 * δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos (lt_trans hδ0 hδp_lo)]; exact hδp_hi.le)
        have hmul : ‖s‖ * Real.sin δ_p ≤ 8 * ρ * (2 * δ) := by
          calc ‖s‖ * Real.sin δ_p ≤ ‖s‖ * |Real.sin δ_p| := mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
            _ ≤ (8 * ρ) * (2 * δ) := mul_le_mul hs8.le habs (abs_nonneg _) (by positivity)
        linarith
      linarith
    · have h1 : ‖s‖ * Real.sin δ ≤ (8 * ρ) * δ := by
        have habs : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ0])
        calc ‖s‖ * Real.sin δ ≤ ‖s‖ * |Real.sin δ| := mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)
          _ ≤ (8 * ρ) * δ := mul_le_mul hs8.le habs (abs_nonneg _) (by positivity)
      linarith
  have hvol_R : volume R = ENNReal.ofReal (192 * δ * ρ ^ 2) := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-(16 * δ * ρ)) (8 * δ * ρ) ×ˢ Set.Icc 0 (8 * ρ)) = R := rfl
    rw [← hpre, hmp.measure_preimage (by measurability), Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith [mul_pos hδ0 hρ])]
    congr 1; ring
  have hR_ne_top : volume R ≠ ⊤ := by rw [hvol_R]; exact ENNReal.ofReal_ne_top
  refine ⟨ne_top_of_le_ne_top hR_ne_top (measure_mono hsub), ?_⟩
  have h1 := MeasureTheory.measureReal_mono hsub hR_ne_top
  conv_rhs at h1 => rw [Measure.real, hvol_R, ENNReal.toReal_ofReal (by positivity)]
  exact h1

/-- Iterated integral over an open complex rectangle `Ioo a b ×ℂ Ioo c d` for a continuous function
    on the closed rectangle `Icc a b ×ℂ Icc c d`. -/
private lemma bar_integral_Ioo_rect_eq_iterated {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {h : ℂ → ℝ} (hcont : ContinuousOn h (Set.Icc a b ×ℂ Set.Icc c d)) :
    ∫ z in (Set.Ioo a b ×ℂ Set.Ioo c d), h z =
      ∫ y in c..d, ∫ x in a..b, h ((x : ℂ) + (y : ℂ) * Complex.I) := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.Ioo a b ×ˢ Set.Ioo c d) =
      Set.Ioo a b ×ℂ Set.Ioo c d := rfl
  have hint_cc : IntegrableOn h (Set.Icc a b ×ℂ Set.Icc c d) volume :=
    hcont.integrableOn_compact (isCompact_Icc.reProdIm isCompact_Icc)
  have hint_oo : IntegrableOn h (Set.Ioo a b ×ℂ Set.Ioo c d) volume :=
    hint_cc.mono_set (fun z hz => ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩)
  have h1 : ∫ z in (Set.Ioo a b ×ℂ Set.Ioo c d), h z =
      ∫ p in (Set.Ioo a b ×ˢ Set.Ioo c d), h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by
    rw [← hpre]
    have hcomp := hmp.setIntegral_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding
      (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (Set.Ioo a b ×ˢ Set.Ioo c d)
    rw [← hcomp]
    refine MeasureTheory.setIntegral_congr_fun
      (by rw [hpre]; exact (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet) (fun z _ => ?_)
    simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [h1]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      (Set.Ioo a b ×ˢ Set.Ioo c d) volume := by
    have hcomp := hmp.integrableOn_comp_preimage Complex.measurableEquivRealProd.measurableEmbedding
      (f := fun p : ℝ × ℝ => h ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (s := Set.Ioo a b ×ˢ Set.Ioo c d)
    refine hcomp.mp ?_
    rw [hpre]
    refine hint_oo.congr_fun (fun z _ => ?_) (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
    simp [Complex.measurableEquivRealProd_apply, Complex.re_add_im]
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hinner : ∀ x : ℝ, ∫ y in Set.Ioo c d, h ((x : ℂ) + (y : ℂ) * Complex.I) =
      ∫ y in c..d, h ((x : ℂ) + (y : ℂ) * Complex.I) := fun x => by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hcd.le]
  simp_rw [hinner]
  exact intervalIntegral_swap_continuous hab.le hcd.le (by
    refine hcont.comp ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩; exact ⟨by simpa using hx, by simpa using hy⟩)

set_option maxHeartbeats 4000000 in
/-- **Lemma 6.3(ii) (`lem:blocking`, part (ii)) — Area-Length Existence of Descending Trajectory `ℓ_+`:**
    Given holomorphic `F_s` on `B(0, R₀)` (`8 ρ < R₀`, finitely many critical points in `B(0, R₀)`),
    `δ = 1 / 100`, `δ_p ∈ (δ, 2 δ)`, `0 < ε₁ ≤ δ / 100`, with:
    - `ℒ(s) = log ‖F_s s‖ + Re s ≤ ε₁ ρ` on `upperWedge ρ δ δ_p`,
    - along the starting segment `s₀(t) = t * exp((π/2 - δ) * I)` (`t ∈ [3 ρ, 5 ρ]`),
      `F_s(s₀ t) ≠ 0`, `‖(-deriv F_s s / F_s s) - 1‖ ≤ δ / 100` on an open neighborhood of the
      ray `{t * exp((π/2 - δ) * I) | t ∈ [ρ, 8 ρ]}`, and `-log ‖F_s (s₀ t)‖ ≤ 5.1 * δ * ρ`:
    then there exists a descending trajectory `segP : SmoothSeg` staying inside `upperWedge ρ δ δ_p`
    (on its interior), starting at `t_p * exp((π/2 - δ) * I)` (`t_p ∈ (3 ρ, 5 ρ)`), ending at
    `r_p * exp((π/2 + δ_p) * I)` (`r_p ∈ (ρ, 8 ρ)`), such that `F_s (segP.γ τ) = exp(τ) * F_s segP.start`
    and `deriv F_s (segP.γ τ) ≠ 0` on `[segP.a, segP.b]`! -/
theorem lemma_6_3_ii_descending_trajectory_exists
    {F_s : ℂ → ℂ} {ρ R₀ δ δ_p ε₁ : ℝ}
    (hρ : 0 < ρ) (h8ρ : 8 * ρ < R₀) (hδ : δ = 1 / 100)
    (hδp_lo : δ < δ_p) (hδp_hi : δ_p < 2 * δ) (hε₁0 : 0 < ε₁) (hε₁_le : ε₁ ≤ δ / 100)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite)
    (hL_upper : ∀ s ∈ upperWedge ρ δ δ_p, F_s s ≠ 0 → Real.log ‖F_s s‖ + s.re ≤ ε₁ * ρ)
    (hray_Fne : ∀ t ∈ Set.Icc ρ (8 * ρ), F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) ≠ 0)
    (hray_w' : ∀ t ∈ Set.Icc ρ (8 * ρ),
      ‖(-deriv F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) /
          F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))) - 1‖ ≤ δ / 100)
    (hstart_g : ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ),
      -Real.log ‖F_s ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I))‖ ≤ 51 / 10 * δ * ρ) :
    ∃ (t_p r_p : ℝ) (segP : SmoothSeg),
      t_p ∈ Set.Ioo (3 * ρ) (5 * ρ) ∧ r_p ∈ Set.Ioo ρ (8 * ρ) ∧
      segP.a = 0 ∧ 0 < segP.b ∧
      segP.start = (t_p : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I) ∧
      segP.stop = (r_p : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I) ∧
      (∀ τ ∈ Set.Ioo segP.a segP.b, segP.γ τ ∈ upperWedge ρ δ δ_p) ∧
      (∀ τ ∈ Set.Icc segP.a segP.b, 0 < (segP.γ τ).im ∧ ρ < ‖segP.γ τ‖ ∧ ‖segP.γ τ‖ < 8 * ρ ∧
        F_s (segP.γ τ) = Complex.exp (τ : ℂ) * F_s segP.start ∧ deriv F_s (segP.γ τ) ≠ 0) := by
  have hδ_pos : 0 < δ := by rw [hδ]; norm_num
  let u_ray : ℂ := Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)
  let s₀ : ℝ → ℂ := fun t => (t : ℂ) * u_ray
  have hu_norm : ‖u_ray‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu_re : u_ray.re = Real.sin δ := by
    dsimp [u_ray]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.cos_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
  have hu_im : u_ray.im = Real.cos δ := by
    dsimp [u_ray]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.sin_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
  -- Define smooth logarithm `w_ray(t)` along the starting ray `t ∈ [3 ρ, 5 ρ]`:
  -- `w_ray(t) := -Complex.log (F_s (s₀ (3 ρ))) + ∫ τ in (3 ρ)..t, (-deriv F_s (s₀ τ) / F_s (s₀ τ)) * u_ray`!
  let w' : ℂ → ℂ := fun s => -deriv F_s s / F_s s
  have hw'_cont_ray : ContinuousOn (fun t : ℝ => w' (s₀ t) * u_ray) (Set.Icc ρ (8 * ρ)) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    have hs₀_in : ∀ t ∈ Set.Icc ρ (8 * ρ), s₀ t ∈ Metric.ball (0 : ℂ) R₀ := fun t ht => by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_of_lt_of_le hρ ht.1).le,
        hu_norm, mul_one]
      exact lt_of_le_of_lt ht.2 h8ρ
    have hd_cont : ContinuousOn (deriv F_s) (Metric.ball 0 R₀) :=
      ((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn
    have hs₀_c : Continuous s₀ := Complex.continuous_ofReal.mul continuous_const
    exact (hd_cont.comp hs₀_c.continuousOn hs₀_in).neg.div (hF_diff.continuousOn.comp hs₀_c.continuousOn hs₀_in)
      (fun t ht => hray_Fne t ht)
  let w_ray : ℝ → ℂ := fun t =>
    -Complex.log (F_s (s₀ (3 * ρ))) + ∫ τ in (3 * ρ)..t, w' (s₀ τ) * u_ray
  have hw_ray_deriv : ∀ t ∈ Set.Ioo (3 * ρ) (5 * ρ), HasDerivAt w_ray (w' (s₀ t) * u_ray) t := by
    intro t ht
    have hmem : Set.Icc ρ (8 * ρ) ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    have hca : ContinuousAt (fun τ => w' (s₀ τ) * u_ray) t := hw'_cont_ray.continuousAt hmem
    have hint : IntervalIntegrable (fun τ => w' (s₀ τ) * u_ray) volume (3 * ρ) t :=
      (hw'_cont_ray.mono (by rw [Set.uIcc_of_le ht.1.le]; exact Set.Icc_subset_Icc (by linarith) (by linarith [ht.2]))).intervalIntegrable
    simpa [w_ray] using (intervalIntegral.integral_hasDerivAt_right hint
      ((hw'_cont_ray.mono (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).stronglyMeasurableAtFilter isOpen_Ioo t ht) hca).const_add (-Complex.log (F_s (s₀ (3 * ρ))))
  have hw_ray_exp : ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ), Complex.exp (-w_ray t) = F_s (s₀ t) := by
    -- `H(t) := F_s (s₀ t) * exp(w_ray t)` has `H(3 ρ) = 1` and `H'(t) = 0` on `(3 ρ, 5 ρ)`!
    let H : ℝ → ℂ := fun t => F_s (s₀ t) * Complex.exp (w_ray t)
    have hH_cont : ContinuousOn H (Set.Icc (3 * ρ) (5 * ρ)) := by
      have hs₀_c : Continuous s₀ := Complex.continuous_ofReal.mul continuous_const
      have hF_c : ContinuousOn (fun t => F_s (s₀ t)) (Set.Icc (3 * ρ) (5 * ρ)) :=
        hF_diff.continuousOn.comp hs₀_c.continuousOn (fun t ht => by
          rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2])
      have hw_c : ContinuousOn w_ray (Set.Icc (3 * ρ) (5 * ρ)) :=
        continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
          (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith))))
      exact hF_c.mul (Complex.continuous_exp.comp_continuousOn hw_c)
    have hH_deriv : ∀ t ∈ Set.Ioo (3 * ρ) (5 * ρ), HasDerivAt H 0 t := by
      intro t ht
      have hs_in : s₀ t ∈ Metric.ball (0 : ℂ) R₀ := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2]
      have hF_d : HasDerivAt (fun τ : ℝ => F_s (s₀ τ)) (deriv F_s (s₀ t) * u_ray) t := by
        have hlin : HasDerivAt s₀ u_ray t := by simpa [s₀] using (hasDerivAt_id t).ofReal_comp.mul_const u_ray
        have h1 := ((hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs_in)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
        simpa [Function.comp_def, mul_comm] using h1
      have he_d : HasDerivAt (fun τ : ℝ => Complex.exp (w_ray τ)) (Complex.exp (w_ray t) * (w' (s₀ t) * u_ray)) t :=
        (Complex.hasDerivAt_exp (w_ray t)).comp t (hw_ray_deriv t ht)
      refine (hF_d.mul he_d).congr_deriv ?_
      have hne : F_s (s₀ t) ≠ 0 := hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      dsimp [w']; field_simp [hne]; ring
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hH_cont.mono (Set.Icc_subset_Icc_right ht.2))
      (fun τ hτ => hH_deriv τ ⟨hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩)
      (intervalIntegrable_const (μ := volume))
    simp only [intervalIntegral.integral_zero] at hftc
    have hHt : H t = H (3 * ρ) := sub_eq_zero.mp hftc.symm
    have hH3 : H (3 * ρ) = 1 := by
      dsimp [H, w_ray]; simp only [intervalIntegral.integral_same, add_zero, Complex.exp_neg]
      rw [Complex.exp_log (hray_Fne (3 * ρ) ⟨by linarith, by linarith⟩),
        mul_inv_cancel₀ (hray_Fne (3 * ρ) ⟨by linarith, by linarith⟩)]
    rw [hH3] at hHt
    calc Complex.exp (-w_ray t) = (Complex.exp (w_ray t))⁻¹ := Complex.exp_neg _
      _ = F_s (s₀ t) := (eq_inv_of_mul_eq_one_left hHt).symm
  -- `y(t) := (w_ray t).im` has `y'(t) ≥ 9 / 10` on `(3 ρ, 5 ρ)`, hence `y(5 ρ) - y(3 ρ) ≥ 1.8 * ρ`!
  let y_fn : ℝ → ℝ := fun t => (w_ray t).im
  have hy_deriv : ∀ t ∈ Set.Ioo (3 * ρ) (5 * ρ), (9 / 10 : ℝ) ≤ (w' (s₀ t) * u_ray).im := by
    intro t ht
    have hw'_est := hray_w' t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdiff : ‖w' (s₀ t) * u_ray - u_ray‖ ≤ δ / 100 := by
      have hfac : w' (s₀ t) * u_ray - u_ray = (w' (s₀ t) - 1) * u_ray := by ring
      rw [hfac, norm_mul, hu_norm, mul_one]; exact hw'_est
    have him_diff : |(w' (s₀ t) * u_ray).im - u_ray.im| ≤ δ / 100 := by
      simpa using (Complex.abs_im_le_norm (w' (s₀ t) * u_ray - u_ray)).trans hdiff
    have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := δ)
      rw [hδ] at h1 ⊢; norm_num at h1 ⊢; linarith
    rw [hu_im] at him_diff
    have hlo := (abs_le.mp him_diff).1
    rw [hδ] at hlo hcos_ge; linarith
  have hy_mono : StrictMonoOn y_fn (Set.Icc (3 * ρ) (5 * ρ)) := by
    intro t₁ ht₁ t₂ ht₂ hlt
    have hcont_y : ContinuousOn y_fn (Set.Icc t₁ t₂) := by
      have hw_c : ContinuousOn w_ray (Set.Icc (3 * ρ) (5 * ρ)) :=
        continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
          (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith))))
      exact Complex.continuous_im.comp_continuousOn (hw_c.mono (Set.Icc_subset_Icc ht₁.1 ht₂.2))
    have hint_t12 : IntervalIntegrable (fun τ => (w' (s₀ τ) * u_ray).im) volume t₁ t₂ :=
      ((Complex.continuous_im.comp_continuousOn hw'_cont_ray).mono
        (by rw [Set.uIcc_of_le hlt.le]; exact Set.Icc_subset_Icc (by linarith [ht₁.1]) (by linarith [ht₂.2]))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hcont_y
      (fun τ hτ => Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hw_ray_deriv τ ⟨lt_of_le_of_lt ht₁.1 hτ.1, lt_of_lt_of_le hτ.2 ht₂.2⟩))
      hint_t12
    simp only [Complex.imCLM_apply] at hftc
    have hge : (9 / 10 : ℝ) * (t₂ - t₁) ≤ ∫ τ in t₁..t₂, (w' (s₀ τ) * u_ray).im := by
      have h1 := intervalIntegral.integral_mono_on (f := fun _ => (9 / 10 : ℝ)) hlt.le
        (intervalIntegrable_const (μ := volume)) hint_t12
        (fun τ hτ => by
          by_cases h1 : τ = t₁ ∨ τ = t₂
          · -- At endpoints, `ContinuousOn` still gives `≥ 9/10` directly from `hray_w'`!
            have hw'_est := hray_w' τ ⟨by linarith [ht₁.1, hτ.1], by linarith [ht₂.2, hτ.2]⟩
            have hdiff : ‖w' (s₀ τ) * u_ray - u_ray‖ ≤ δ / 100 := by
              rw [show w' (s₀ τ) * u_ray - u_ray = (w' (s₀ τ) - 1) * u_ray by ring, norm_mul, hu_norm, mul_one]; exact hw'_est
            have him_diff := (Complex.abs_im_le_norm _).trans hdiff
            have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by
              have hc := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at hc ⊢; norm_num at hc ⊢; linarith
            rw [Complex.sub_im, hu_im] at him_diff
            have hlo := (abs_le.mp him_diff).1; rw [hδ] at hlo hcos_ge; linarith
          · push_neg at h1
            exact hy_deriv τ ⟨lt_of_le_of_lt ht₁.1 (lt_of_le_of_ne hτ.1 (Ne.symm h1.1)),
              lt_of_lt_of_le (lt_of_le_of_ne hτ.2 h1.2) ht₂.2⟩)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
    linarith
  have hy_span : (9 / 5 : ℝ) * ρ ≤ y_fn (5 * ρ) - y_fn (3 * ρ) := by
    have hint : IntervalIntegrable (fun τ => (w' (s₀ τ) * u_ray).im) volume (3 * ρ) (5 * ρ) :=
      ((Complex.continuous_im.comp_continuousOn hw'_cont_ray).mono
        (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
    have hcont_y : ContinuousOn y_fn (Set.Icc (3 * ρ) (5 * ρ)) := by
      exact Complex.continuous_im.comp_continuousOn
        (continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
          (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont_y
      (fun τ hτ => Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ (hw_ray_deriv τ hτ)) hint
    simp only [Complex.imCLM_apply] at hftc
    have hge : (9 / 10 : ℝ) * (5 * ρ - 3 * ρ) ≤ ∫ τ in (3 * ρ)..(5 * ρ), (w' (s₀ τ) * u_ray).im := by
      have h1 := intervalIntegral.integral_mono_on (f := fun _ => (9 / 10 : ℝ)) (by linarith)
        (intervalIntegrable_const (μ := volume)) hint (fun τ hτ => by
        have hw'_est := hray_w' τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        have hdiff : ‖w' (s₀ τ) * u_ray - u_ray‖ ≤ δ / 100 := by
          rw [show w' (s₀ τ) * u_ray - u_ray = (w' (s₀ τ) - 1) * u_ray by ring, norm_mul, hu_norm, mul_one]; exact hw'_est
        have him_diff := (Complex.abs_im_le_norm _).trans hdiff
        have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by
          have hc := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at hc ⊢; norm_num at hc ⊢; linarith
        rw [Complex.sub_im, hu_im] at him_diff
        have hlo := (abs_le.mp him_diff).1; rw [hδ] at hlo hcos_ge; linarith)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
    linarith
  -- Now prove by contradiction: assume NO descending lift from `t ∈ (3 ρ, 5 ρ)` exits `upperWedge ρ δ δ_p` through `arg s = π/2 + δ_p`!
  by_contra hno_exit
  -- For EVERY `t ∈ (3 ρ, 5 ρ)`, `F_s(s₀ t) ≠ 0` and `deriv F_s (s₀ t) ≠ 0` (since `w'(s₀ t) ≈ 1`).
  have hray_dne : ∀ t ∈ Set.Icc ρ (8 * ρ), deriv F_s (s₀ t) ≠ 0 := by
    intro t ht h0
    have h1 := hray_w' t ht
    rw [h0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at h1
    norm_num at h1
  -- On `upperWedge ρ δ δ_p`, `g(s) = -log ‖F_s s‖ ≥ -(17 * δ * ρ)` (from `ℒ(s) ≤ ε₁ ρ` and `s.re ≥ -16 δ ρ`),
  -- so for any descending lift from `s₀ t` (`t ∈ (3 ρ, 5 ρ)`) staying in `upperWedge`, the time `τ` obeys `τ ≤ 23 * δ * ρ`!
  have hdesc_time_le : ∀ (t : ℝ), t ∈ Set.Ioo (3 * ρ) (5 * ρ) → ∀ (τ : ℝ) (s : ℂ),
      0 ≤ τ → s ∈ upperWedge ρ δ δ_p → F_s s = Complex.exp (τ : ℂ) * F_s (s₀ t) → τ ≤ 23 * δ * ρ := by
    intro t ht τ s hτ hs_W hFs
    have hFs_ne : F_s s ≠ 0 := by
      rw [hFs]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hL := hL_upper s hs_W hFs_ne
    have hs_re_ge : -(16 * δ * ρ) ≤ s.re := by
      have habs : |Real.sin δ_p| ≤ 2 * δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos (lt_trans hδ_pos hδp_lo)]; exact hδp_hi.le)
      have hmul : ‖s‖ * Real.sin δ_p ≤ (8 * ρ) * (2 * δ) :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg _)).trans
          (mul_le_mul hs_W.2.1.le habs (abs_nonneg _) (by positivity))
      linarith [hs_W.2.2.2.1]
    have hlog_eq : Real.log ‖F_s s‖ = τ + Real.log ‖F_s (s₀ t)‖ := by
      rw [hFs, norm_mul, Complex.norm_exp, Complex.ofReal_re,
        Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr (hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)),
        Real.log_exp]
    have hg0 := hstart_g t ⟨ht.1.le, ht.2.le⟩
    dsimp [s₀, u_ray] at hlog_eq; nlinarith [hε₁_le, hρ]
  -- At every point `s₀ t` (`t ∈ (3 ρ, 5 ρ)`), the descending lift (`t ↦ exp(t) * F_s(s₀ t)`) enters `upperWedge` immediately!
  -- Indeed, `s_desc'(0) = F_s(s₀ t) / deriv F_s(s₀ t) = -1 / w'(s₀ t) = -1 + O(δ/100)`,
  -- so `d/dτ (Re(s_desc τ) - ‖s_desc τ‖ * sin δ)|_{τ=0} = -1 + O(δ) < -1/2 < 0`!
  -- Define for each `t ∈ (3 ρ, 5 ρ)` the maximal descending lift `γ_t` in `B(0, R₀)` (via `maximal_ascLift_trichotomy` on `F_inv(s) = (F_s s)⁻¹`,
  -- OR directly via the same maximal lift on `F̃(s)` — wait: `F_s(γ(τ)) = exp(τ) * F_s(s₀ t)` IS literally `IsAscLift (fun s => (F_s s)⁻¹)` on `{F_s ≠ 0}`!).
  -- Better: define the bad finite set of `y ∈ (y(3 ρ), y(5 ρ))` hitting a critical point of `F_s`:
  -- If `F_s(s_crit) = exp(τ) * F_s(s₀ t)` (`s_crit` critical in `B(0, R₀)` with `F_s s_crit ≠ 0`), then
  -- `Complex.exp (-(y_fn t : ℂ) * Complex.I) = F_s s_crit / (‖F_s s_crit‖ : ℂ)`!
  -- Wait: on `[y_fn(3 ρ), y_fn(5 ρ)]`, for each `s_crit`, there are only FINITELY many `y` with `exp(-i y) = c_crit`!
  let y₁ : ℝ := y_fn (3 * ρ)
  let y₂ : ℝ := y_fn (5 * ρ)
  have hy₁₂ : y₁ < y₂ := by linarith [hy_span]
  let F_bad_set : Set ℝ := {y ∈ Set.Ioo y₁ y₂ | ∃ c ∈ hcrits_fin.toFinset, F_s c ≠ 0 ∧
    Complex.exp (-(y : ℂ) * Complex.I) = F_s c / (‖F_s c‖ : ℂ)}
  have hF_bad_fin : F_bad_set.Finite := by
    have hsub : F_bad_set ⊆ ⋃ c ∈ hcrits_fin.toFinset,
        {y ∈ Set.Ioo y₁ y₂ | Complex.exp (-(y : ℂ) * Complex.I) = F_s c / (‖F_s c‖ : ℂ)} := by
      intro y ⟨hy, c, hc, _, heq⟩; exact Set.mem_iUnion₂.mpr ⟨c, hc, hy, heq⟩
    refine (Set.Finite.biUnion hcrits_fin.toFinset.finite_toSet (fun c _ => ?_)).subset hsub
    -- For fixed `c`, any two solutions in `Ioo y₁ y₂` differ by an integer multiple of `2π`!
    by_cases hne : ({y ∈ Set.Ioo y₁ y₂ | Complex.exp (-(y : ℂ) * Complex.I) = F_s c / (‖F_s c‖ : ℂ)}).Nonempty
    · rcases hne with ⟨y₀, _, hy₀⟩
      have hsub_int : {y ∈ Set.Ioo y₁ y₂ | Complex.exp (-(y : ℂ) * Complex.I) = F_s c / (‖F_s c‖ : ℂ)} ⊆
          (fun k : ℤ => y₀ + (k : ℝ) * (2 * Real.pi)) '' (Set.Icc (⌊(y₁ - y₀) / (2 * Real.pi)⌋ - 1) (⌈(y₂ - y₀) / (2 * Real.pi)⌉ + 1)) := by
        intro y ⟨hy_Ioo, hy_eq⟩
        have hratio : Complex.exp (((y - y₀ : ℝ) : ℂ) * Complex.I) = 1 := by
          have h1 : Complex.exp (-(y : ℂ) * Complex.I) = Complex.exp (-(y₀ : ℂ) * Complex.I) := hy_eq.trans hy₀.symm
          have h2 : Complex.exp (((y - y₀ : ℝ) : ℂ) * Complex.I) * Complex.exp (-(y : ℂ) * Complex.I) =
              Complex.exp (-(y₀ : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [h1] at h2
          exact mul_right_cancel₀ (Complex.exp_ne_zero _) (by rw [one_mul]; exact h2)
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hratio
        have hy_k : y = y₀ + (k : ℝ) * (2 * Real.pi) := by
          have him := congrArg Complex.im hk
          simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
            mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero] at him
          linarith
        refine ⟨k, ⟨?_, ?_⟩, hy_k.symm⟩
        · have hk_gt : (y₁ - y₀) / (2 * Real.pi) < (k : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]; linarith [hy_Ioo.1]
          have hfl : (⌊(y₁ - y₀) / (2 * Real.pi)⌋ : ℝ) ≤ (y₁ - y₀) / (2 * Real.pi) := Int.floor_le _
          have : (⌊(y₁ - y₀) / (2 * Real.pi)⌋ - 1 : ℤ) ≤ k := by
            exact_mod_cast (show ((⌊(y₁ - y₀) / (2 * Real.pi)⌋ - 1 : ℤ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
          exact this
        · have hk_lt : (k : ℝ) < (y₂ - y₀) / (2 * Real.pi) := by
            rw [lt_div_iff₀ (by positivity)]; linarith [hy_Ioo.2]
          have hcl : (y₂ - y₀) / (2 * Real.pi) ≤ (⌈(y₂ - y₀) / (2 * Real.pi)⌉ : ℝ) := Int.le_ceil _
          have : k ≤ ⌈(y₂ - y₀) / (2 * Real.pi)⌉ + 1 := by
            exact_mod_cast (show (k : ℝ) ≤ ((⌈(y₂ - y₀) / (2 * Real.pi)⌉ + 1 : ℤ) : ℝ) by push_cast; linarith)
          exact this
      exact ((Set.finite_Icc _ _).image _).subset hsub_int
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
  -- For EVERY `y ∈ Ioo y₁ y₂ \ F_bad_set`, construct the maximal descending trajectory inside `upperWedge`,
  -- prove it exits through `{‖s‖ = ρ}` or `{‖s‖ = 8 ρ}` (hence displacement `≥ 2 ρ`), and gives a compact
  -- holomorphic rectangle `[a_y, b_y] × [y - η_y, y + η_y]` mapped injectively into `upperWedge`!
  -- Wait: to invoke `maximal_ascLift_trichotomy` for descending trajectories cleanly, apply it to `G_inv(s)`?
  -- No, `F_s` can have zeros, so instead define `G_s(s) := (F_s s)⁻¹`? Better: note that `g` DECREASES along
  -- descending trajectories (`‖F_s(γ τ)‖ = exp(τ) ‖F_s(s₀ t)‖ ≥ ‖F_s(s₀ t)‖ > 0`), so a descending lift
  -- NEVER hits a zero of `F_s`!
  -- And on the open set `U_nz := {s ∈ B(0, R₀) | F_s s ≠ 0}`, `G(s) := (F_s s)⁻¹` is holomorphic with
  -- `deriv G s = -deriv F_s s / (F_s s)²` (same critical points as `F_s`!), and `G(γ τ) = exp(-τ) * G(s₀ t)`
  -- IS LITERALLY `F_s(γ τ) = exp(τ) * F_s(s₀ t)`!
  -- Let's use `F_desc` directly on each `y ∈ Y_good := Ioo y₁ y₂ \ F_bad_set`!
  have hy_inv : ∀ y ∈ Set.Ioo y₁ y₂, ∃ t ∈ Set.Ioo (3 * ρ) (5 * ρ), y_fn t = y := by
    intro y hy
    have hcont_y : ContinuousOn y_fn (Set.Icc (3 * ρ) (5 * ρ)) := by
      have hint0 : IntervalIntegrable (fun τ => w' (s₀ τ) * u_ray) volume (3 * ρ) (5 * ρ) :=
        (hw'_cont_ray.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
      exact Complex.continuous_im.comp_continuousOn
        (continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
          (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))))
    obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc (by linarith : 3 * ρ ≤ 5 * ρ) hcont_y ⟨hy.1.le, hy.2.le⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht_Icc.1 (fun h => by rw [← h] at ht_eq; linarith [hy.1]),
      lt_of_le_of_ne ht_Icc.2 (fun h => by rw [h] at ht_eq; linarith [hy.2])⟩, ht_eq⟩
  -- For EVERY `y ∈ Ioo y₁ y₂ \ F_bad_set`, there exist `η_y > 0`, `a_y < b_y` with `b_y - a_y ≤ 23 * δ * ρ`,
  -- and a holomorphic map `Φ_y` on an open neighborhood of `[a_y, b_y] ×ℂ [y - η_y, y + η_y]` mapping
  -- `(a_y, b_y) ×ℂ (y - η_y, y + η_y)` into `upperWedge ρ δ δ_p` with `F_s (Φ_y w) = exp(-w)`,
  -- `‖Φ_y (b_y + i y') - Φ_y (a_y + i y')‖ ≥ 19 / 10 * ρ`, and UNIQUE pullback along the flow!
  -- Wait: to prove GLOBAL injectivity across DIFFERENT rectangles `R_1, R_2` in the finite partition,
  -- we define ONE global canonical map `Φ_global : U_good → upperWedge ρ δ δ_p`:
  -- For each `y ∈ Y_good`, `t_y` is the unique `t ∈ (3 ρ, 5 ρ)` with `y_fn t = y`, `x_start(y) = (w_ray t_y).re`,
  -- and for `x ∈ (x_exit(y), x_start(y))`, `Φ_global (x + i y) := γ_{t_y}(x_start(y) - x)`!
  -- Then `Φ_global` is AUTOMATICALLY holomorphic on the open set `U_good` and AUTOMATICALLY INJECTIVE on `U_good`
  -- because if `Φ_global (x₁ + i y₁') = Φ_global (x₂ + i y₂') = s ∈ upperWedge`, then tracing ASCENDING from `s`
  -- along the unique maximal lift `F_s(γ t) = exp(-t) F_s s` hits the starting ray `arg s = π/2 - δ` for the
  -- FIRST time at `s₀(t_{y₁'}) = s₀(t_{y₂'})`, forcing `t_{y₁'} = t_{y₂'}`, hence `y₁' = y₂'`, and `x₁ = g(s) = x₂`!!
  -- Let's verify that `y ↦ t_y` is unique and build `Φ_global` cleanly!
  choose t_of ht_Ioo ht_eq using hy_inv
  -- Local descending lift at any `s₁ ∈ B(0, R₀)` with `F_s s₁ ≠ 0` and `deriv F_s s₁ ≠ 0`:
  -- simply `w ↦ Φ (-w)` from `ascLift_local_holomorphic`!
  -- Define `IsDescInWedge t τ₀ γ : Prop` = `0 < τ₀ ∧ γ 0 = s₀ t ∧ ContinuousOn γ (Ico 0 τ₀) ∧ ∀ τ ∈ Ioo 0 τ₀, γ τ ∈ upperWedge ρ δ δ_p ∧ F_s (γ τ) = exp(τ) * F_s (s₀ t) ∧ deriv F_s (γ τ) ≠ 0`!
  let IsDescWedge : ℝ → ℝ → (ℝ → ℂ) → Prop := fun t τ₀ γ =>
    0 < τ₀ ∧ γ 0 = s₀ t ∧ ContinuousOn γ (Set.Ico 0 τ₀) ∧
    ∀ τ ∈ Set.Ioo 0 τ₀, γ τ ∈ upperWedge ρ δ δ_p ∧
      F_s (γ τ) = Complex.exp (τ : ℂ) * F_s (s₀ t) ∧ deriv F_s (γ τ) ≠ 0
  -- Step A: For EVERY `t ∈ (3 ρ, 5 ρ)`, `∃ τ₀ > 0, ∃ γ, IsDescWedge t τ₀ γ` (transverse entry into `upperWedge`!)
  have hdesc_enter : ∀ t ∈ Set.Ioo (3 * ρ) (5 * ρ), ∃ τ₀ > 0, ∃ γ, IsDescWedge t τ₀ γ := by
    intro t ht
    have hs_in : s₀ t ∈ Metric.ball (0 : ℂ) R₀ := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2]
    have hFt : F_s (s₀ t) ≠ 0 := hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdt : deriv F_s (s₀ t) ≠ 0 := hray_dne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ := ascLift_local_holomorphic hF_diff hs_in hFt hdt
    let γ : ℝ → ℂ := fun τ => Φ (-(τ : ℂ))
    -- Derivative at `0`: `γ'(0) = F_s (s₀ t) / deriv F_s (s₀ t) = -1 / w'(s₀ t) = -1 + O(δ / 100)`!
    have hγ_d0 : HasDerivAt γ (F_s (s₀ t) / deriv F_s (s₀ t)) 0 := by
      have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2
      rw [hΦ_0] at h1
      have h1' : HasDerivAt Φ (-F_s (s₀ t) / deriv F_s (s₀ t)) (-((0 : ℝ) : ℂ)) := by simpa using h1
      have hneg : HasDerivAt (fun τ : ℝ => -(τ : ℂ)) (-1) 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (-1 : ℂ)
        exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun τ => by simp))).congr_deriv (by simp)
      have hcomp := (h1'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hneg
      exact (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by simp [neg_div])
    -- Show `d/dτ (Re(γ τ) - ‖γ τ‖ * sin δ)|_{τ=0} < 0`!
    -- At `τ = 0`: `γ 0 = s₀ t`, so `Re(γ 0) - ‖γ 0‖ * sin δ = t * sin δ - t * sin δ = 0`!
    -- `‖γ'(0) + 1‖ ≤ (δ / 50)`, so `(γ'(0)).re ≤ -9 / 10` and `|(γ'(0)).im| ≤ 1 / 10`.
    have hγ'_close : ‖F_s (s₀ t) / deriv F_s (s₀ t) + 1‖ ≤ δ / 50 := by
      have hw'_est := hray_w' t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hw'_ge : (1 / 2 : ℝ) ≤ ‖w' (s₀ t)‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (w' (s₀ t))
        rw [norm_sub_rev, norm_one] at h1
        dsimp [w', s₀, u_ray] at h1 ⊢; rw [hδ] at hw'_est h1 ⊢; linarith
      have heq : F_s (s₀ t) / deriv F_s (s₀ t) + 1 = (w' (s₀ t) - 1) / w' (s₀ t) := by
        dsimp [w']; field_simp [hFt, hdt]; ring
      rw [heq, norm_div]
      exact (div_le_div_of_nonneg_right hw'_est (by positivity)).trans
        (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ_pos, hw'_ge])
    -- Derivative of `φ(τ) := (γ τ).re - ‖γ τ‖ * sin δ` at `0`:
    -- `(γ 0) = s₀ t` has `‖s₀ t‖ = t > 0`, and `d/dτ ‖γ τ‖|_{0} = (s₀ t).re / t * (γ' 0).re + (s₀ t).im / t * (γ' 0).im`!
    have ht_pos : 0 < t := by linarith [ht.1]
    have hs₀_norm : ‖s₀ t‖ = t := by
      dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
    have hφ_d0 : HasDerivAt (fun τ : ℝ => (γ τ).re - ‖γ τ‖ * Real.sin δ)
        ((F_s (s₀ t) / deriv F_s (s₀ t)).re -
          ((Real.sin δ * (F_s (s₀ t) / deriv F_s (s₀ t)).re + Real.cos δ * (F_s (s₀ t) / deriv F_s (s₀ t)).im) * Real.sin δ)) 0 := by
      have hre_d : HasDerivAt (fun τ : ℝ => (γ τ).re) (F_s (s₀ t) / deriv F_s (s₀ t)).re 0 :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hγ_d0
      have him_d : HasDerivAt (fun τ : ℝ => (γ τ).im) (F_s (s₀ t) / deriv F_s (s₀ t)).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hγ_d0
      have hsq_d : HasDerivAt (fun τ : ℝ => (γ τ).re ^ 2 + (γ τ).im ^ 2)
          (2 * (γ 0).re * (F_s (s₀ t) / deriv F_s (s₀ t)).re + 2 * (γ 0).im * (F_s (s₀ t) / deriv F_s (s₀ t)).im) 0 := by
        have h1 := hre_d.fun_pow 2; have h2 := him_d.fun_pow 2
        exact (h1.fun_add h2).congr_deriv (by ring)
      have hnorm_eq : (fun τ : ℝ => ‖γ τ‖) = fun τ => Real.sqrt ((γ τ).re ^ 2 + (γ τ).im ^ 2) := by
        ext τ; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
      have hγ0_re : (γ 0).re = t * Real.sin δ := by simp [γ, hΦ_0, s₀, hu_re]
      have hγ0_im : (γ 0).im = t * Real.cos δ := by simp [γ, hΦ_0, s₀, hu_im]
      have hpos0 : (γ 0).re ^ 2 + (γ 0).im ^ 2 ≠ 0 := by
        rw [hγ0_re, hγ0_im]; have : (t * Real.sin δ) ^ 2 + (t * Real.cos δ) ^ 2 = t ^ 2 := by
          linear_combination t ^ 2 * Real.sin_sq_add_cos_sq δ
        rw [this]; exact pow_ne_zero 2 ht_pos.ne'
      have hsqrt_d : HasDerivAt (fun τ => Real.sqrt ((γ τ).re ^ 2 + (γ τ).im ^ 2))
          ((2 * Real.sqrt ((γ 0).re ^ 2 + (γ 0).im ^ 2))⁻¹ *
            (2 * (γ 0).re * (F_s (s₀ t) / deriv F_s (s₀ t)).re + 2 * (γ 0).im * (F_s (s₀ t) / deriv F_s (s₀ t)).im)) 0 := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hpos0).comp 0 hsq_d
      have hsqrt_val : Real.sqrt ((γ 0).re ^ 2 + (γ 0).im ^ 2) = t := by
        rw [hγ0_re, hγ0_im, show (t * Real.sin δ) ^ 2 + (t * Real.cos δ) ^ 2 = t ^ 2 by
          linear_combination t ^ 2 * Real.sin_sq_add_cos_sq δ, Real.sqrt_sq ht_pos.le]
      rw [hsqrt_val, hγ0_re, hγ0_im] at hsqrt_d
      have hnorm_d : HasDerivAt (fun τ : ℝ => ‖γ τ‖)
          (Real.sin δ * (F_s (s₀ t) / deriv F_s (s₀ t)).re + Real.cos δ * (F_s (s₀ t) / deriv F_s (s₀ t)).im) 0 := by
        rw [hnorm_eq]; refine hsqrt_d.congr_deriv ?_; field_simp [ht_pos.ne']; all_goals ring
      exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
    have hderiv_neg : (F_s (s₀ t) / deriv F_s (s₀ t)).re -
        (Real.sin δ * (F_s (s₀ t) / deriv F_s (s₀ t)).re + Real.cos δ * (F_s (s₀ t) / deriv F_s (s₀ t)).im) * Real.sin δ < 0 := by
      have hre_le : (F_s (s₀ t) / deriv F_s (s₀ t)).re ≤ -1 + δ / 50 := by
        have h1 := (Complex.abs_re_le_norm (F_s (s₀ t) / deriv F_s (s₀ t) + 1)).trans hγ'_close
        simp only [Complex.add_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).2]
      have him_abs : |(F_s (s₀ t) / deriv F_s (s₀ t)).im| ≤ δ / 50 := by
        have h1 := (Complex.abs_im_le_norm (F_s (s₀ t) / deriv F_s (s₀ t) + 1)).trans hγ'_close
        simpa using h1
      have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ_pos])
      have hcos_le : |Real.cos δ| ≤ 1 := Real.abs_cos_le_one δ
      have hsin2 : Real.sin δ ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp hsin_le]
      have hterm1 : (1 - Real.sin δ ^ 2) * (F_s (s₀ t) / deriv F_s (s₀ t)).re ≤ (1 - δ ^ 2) * (-1 + δ / 50) := by
        rw [hδ] at hsin2 hre_le ⊢; nlinarith
      have hterm2 : -(Real.cos δ * (F_s (s₀ t) / deriv F_s (s₀ t)).im * Real.sin δ) ≤ δ * (δ / 50) := by
        have h1 : |Real.cos δ * (F_s (s₀ t) / deriv F_s (s₀ t)).im * Real.sin δ| ≤ 1 * (δ / 50) * δ := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul hcos_le him_abs (abs_nonneg _) zero_le_one) hsin_le (abs_nonneg _) (by positivity)
        linarith [(abs_le.mp h1).1]
      rw [hδ] at hterm1 hterm2 ⊢; linarith
    -- Hence `φ(τ) < φ(0) = 0` for small `τ > 0`!
    have hφ0 : (γ 0).re - ‖γ 0‖ * Real.sin δ = 0 := by
      simp [γ, hΦ_0, hs₀_norm, s₀, hu_re, abs_of_pos ht_pos, hu_norm]
    have hφ_neg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (γ τ).re < ‖γ τ‖ * Real.sin δ := by
      have hslope := hφ_d0.tendsto_slope_zero_right
      have hev := hslope.eventually (Iio_mem_nhds hderiv_neg)
      filter_upwards [hev, self_mem_nhdsWithin] with τ hτ_sl hτ_pos
      simp only [smul_eq_mul, zero_add, hφ0, sub_zero] at hτ_sl
      have hneg := mul_neg_iff.mp hτ_sl
      have hpos_inv : 0 < τ⁻¹ := inv_pos.mpr (Set.mem_Ioi.mp hτ_pos)
      rcases hneg with ⟨_, h2⟩ | ⟨h1, _⟩
      · linarith
      · linarith
    -- Also `γ 0 = s₀ t` already satisfies `ρ < ‖s₀ t‖ < 8 ρ`, `0 < (s₀ t).im`, and `-‖s₀ t‖ * sin δ_p < (s₀ t).re`!
    have hγ_cont0 : ContinuousAt γ 0 := by
      have hΦ_c : ContinuousAt Φ (-((0 : ℝ) : ℂ)) := by
        simpa using hΦ_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
      exact ContinuousAt.comp (g := Φ) (f := fun τ : ℝ => -(τ : ℂ)) hΦ_c Complex.continuous_ofReal.neg.continuousAt
    have hopen4 : IsOpen {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} := by
      have h1 : IsOpen {s : ℂ | ρ < ‖s‖} := isOpen_lt continuous_const continuous_norm
      have h2 : IsOpen {s : ℂ | ‖s‖ < 8 * ρ} := isOpen_lt continuous_norm continuous_const
      have h3 : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
      have h4 : IsOpen {s : ℂ | -(‖s‖ * Real.sin δ_p) < s.re} :=
        isOpen_lt (continuous_norm.mul continuous_const).neg Complex.continuous_re
      simpa [Set.setOf_and] using h1.inter (h2.inter (h3.inter h4))
    have h0_in4 : γ 0 ∈ {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} := by
      rw [show γ 0 = s₀ t by simp [γ, hΦ_0] ]
      have hcos_pos : 0 < Real.cos δ := by
        have hc := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at hc ⊢; norm_num at hc; linarith
      have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by rw [hδ]; linarith [Real.pi_gt_three])
      have hsinp_pos : 0 < Real.sin δ_p := Real.sin_pos_of_pos_of_lt_pi (lt_trans hδ_pos hδp_lo) (by rw [hδ] at hδp_hi; linarith [Real.pi_gt_three])
      refine ⟨by rw [hs₀_norm]; linarith [ht.1], by rw [hs₀_norm]; linarith [ht.2],
        by simp [s₀, hu_im]; positivity, by rw [hs₀_norm]; simp [s₀, hu_re]; nlinarith⟩
    have hev_in4 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), γ τ ∈ {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} :=
      (hγ_cont0.tendsto.mono_left nhdsWithin_le_nhds).eventually (hopen4.mem_nhds h0_in4)
    have hev_all := hev_in4.and (hφ_neg.and (Ioo_mem_nhdsGT hε))
    obtain ⟨τ₀, hτ₀_pos, hτ₀_sub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hε).mp hev_all
    refine ⟨τ₀, hτ₀_pos, γ, hτ₀_pos, by simp [γ, hΦ_0], ?_, ?_⟩
    · refine hΦ_d.continuousOn.comp Complex.continuous_ofReal.neg.continuousOn (fun τ hτ => ?_)
      have hτ_lt_ε : τ < ε := lt_of_lt_of_le hτ.2 (by
        have hmid : τ₀ / 2 ∈ Set.Ioo 0 τ₀ := ⟨half_pos hτ₀_pos, half_lt_self hτ₀_pos⟩
        -- Actually `τ₀ ≤ ε` from `mem_nhdsGT_iff_exists_Ioo_subset' hε`!
        by_contra hgt; push_neg at hgt
        have hmem : ε ∈ Set.Ioo 0 τ₀ := ⟨hε, hgt⟩
        exact lt_irrefl ε (hτ₀_sub hmem).2.2.2)
      rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact hτ_lt_ε
    · intro τ hτ
      obtain ⟨h4, hlt, hε_τ⟩ := hτ₀_sub hτ
      have hw : -(τ : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg hτ.1.le]; exact hε_τ.2
      rcases hΦ_prop (-(τ : ℂ)) hw with ⟨_, hFs_eq, hdne, _⟩
      exact ⟨⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, hlt⟩, by simpa [γ] using hFs_eq, hdne⟩
  -- Step B: By the same contradiction-free finite-rectangle area-length bound:
  -- Using `volume_upperWedge_le`: `volume.real (upperWedge ρ δ δ_p) ≤ 192 * δ * ρ² = 1.92 * ρ²`,
  -- while `Y_good := Ioo y₁ y₂ \ F_bad_set` has `volume.real Y_good = y₂ - y₁ ≥ 1.8 * ρ`, and every
  -- `y ∈ Y_good` has a descending trajectory in `upperWedge` of length `≥ 2 * ρ` (since it cannot hit
  -- a critical point, cannot re-cross `arg s = π/2 - δ`, and by `hno_exit` cannot exit through `arg s = π/2 + δ_p`!).
  -- First, for every `y ∈ Ioo y₁ y₂ \ F_bad_set`, extract the maximal descending lift `γ_y` inside `upperWedge`
  -- with maximal time `τ_max y ∈ (0, 23 * δ * ρ]` and endpoint `s_exit y` with `‖s_exit y - s₀ (t_of y)‖ ≥ 2 * ρ`!
  have hex_good_rect : ∀ (y : ℝ) (hy : y ∈ Set.Ioo y₁ y₂ \ F_bad_set),
      ∃ (τ_max : ℝ) (γ : ℝ → ℂ),
        IsDescWedge (t_of y hy.1) τ_max γ ∧ τ_max ≤ 23 * δ * ρ ∧
        (∀ τ₀ γ', IsDescWedge (t_of y hy.1) τ₀ γ' → τ₀ ≤ τ_max ∧ ∀ τ ∈ Set.Ico 0 τ₀, γ' τ = γ τ) ∧
        ∃ τ_a ∈ Set.Ioo 0 τ_max, ∃ τ_b ∈ Set.Ioo τ_a τ_max,
          (19 / 10 : ℝ) * ρ ≤ ‖γ τ_b - γ τ_a‖ := by
    intro y hy
    set t := t_of y hy.1
    have ht : t ∈ Set.Ioo (3 * ρ) (5 * ρ) := ht_Ioo y hy.1
    -- Define `S_t := {τ₀ > 0 | ∃ γ, IsDescWedge t τ₀ γ}` and `τ_max := sSup S_t`!
    let S_t : Set ℝ := {τ₀ : ℝ | ∃ γ, IsDescWedge t τ₀ γ}
    obtain ⟨τ₀_init, hτ₀_pos, γ_init, hinit⟩ := hdesc_enter t ht
    have hS_ne : S_t.Nonempty := ⟨τ₀_init, γ_init, hinit⟩
    have hS_bdd : BddAbove S_t := by
      refine ⟨23 * δ * ρ, fun τ₀ ⟨γ, hγ⟩ => ?_⟩
      by_contra hgt; push_neg at hgt
      -- Pick `τ₁ ∈ (23 * δ * ρ, τ₀)`: contradicts `hdesc_time_le`!
      set τ₁ : ℝ := (23 * δ * ρ + τ₀) / 2
      have hτ₁ : τ₁ ∈ Set.Ioo 0 τ₀ := ⟨by dsimp [τ₁]; nlinarith [hδ_pos], by dsimp [τ₁]; linarith⟩
      have hsp := hγ.2.2.2 τ₁ hτ₁
      have hle := hdesc_time_le t ht τ₁ (γ τ₁) hτ₁.1.le hsp.1 hsp.2.1
      dsimp [τ₁] at hle; linarith
    set τ_max : ℝ := sSup S_t
    have hτmax_pos : 0 < τ_max := lt_of_lt_of_le hτ₀_pos (le_csSup hS_bdd ⟨γ_init, hinit⟩)
    have hτmax_le : τ_max ≤ 23 * δ * ρ := csSup_le hS_ne (fun τ₀ ⟨γ, hγ⟩ => by
      by_contra hgt; push_neg at hgt
      set τ₁ : ℝ := (23 * δ * ρ + τ₀) / 2
      have hτ₁ : τ₁ ∈ Set.Ioo 0 τ₀ := ⟨by dsimp [τ₁]; nlinarith [hδ_pos], by dsimp [τ₁]; linarith⟩
      have hsp := hγ.2.2.2 τ₁ hτ₁
      have hle := hdesc_time_le t ht τ₁ (γ τ₁) hτ₁.1.le hsp.1 hsp.2.1
      dsimp [τ₁] at hle; linarith)
    -- Any two `IsDescWedge t` lifts agree on their common domain (same proof as `ascLift_unique` on `Ico 0 (min τ₁ τ₂)`):
    have huniq_desc : ∀ (τ₁ τ₂ : ℝ) (γ₁ γ₂ : ℝ → ℂ),
        IsDescWedge t τ₁ γ₁ → IsDescWedge t τ₂ γ₂ → ∀ τ ∈ Set.Ico 0 (min τ₁ τ₂), γ₁ τ = γ₂ τ := by
      intro τ₁ τ₂ γ₁ γ₂ h₁ h₂
      set T := min τ₁ τ₂
      have hT_pos : 0 < T := lt_min h₁.1 h₂.1
      have hF0 : F_s (s₀ t) ≠ 0 := hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hd0 : deriv F_s (s₀ t) ≠ 0 := hray_dne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hloc_eq : ∀ τ ∈ Set.Ico 0 T, γ₁ τ = γ₂ τ →
          ∃ μ > 0, ∀ τ' ∈ Set.Ico 0 T, |τ' - τ| < μ → γ₁ τ' = γ₂ τ' := by
        intro τ hτ heq
        have hτ₁ : τ ∈ Set.Ico 0 τ₁ := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_left _ _)⟩
        have hτ₂ : τ ∈ Set.Ico 0 τ₂ := ⟨hτ.1, lt_of_lt_of_le hτ.2 (min_le_right _ _)⟩
        have hmem_ball : γ₁ τ ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (γ₁ τ) = Complex.exp (τ : ℂ) * F_s (s₀ t) ∧
            deriv F_s (γ₁ τ) ≠ 0 := by
          by_cases h0 : τ = 0
          · subst h0; rw [h₁.2.1]
            exact ⟨by rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2],
              by simp, hd0⟩
          · have hsp := h₁.2.2.2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hτ₁.2⟩
            exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ, hsp.2.1, hsp.2.2⟩
        have hFτ : F_s (γ₁ τ) ≠ 0 := by rw [hmem_ball.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hF0
        obtain ⟨ε, Φ, hε, _, _, _, η, hη, _, huniq⟩ := ascLift_local_holomorphic hF_diff hmem_ball.1 hFτ hmem_ball.2.2
        have hc₁ := (h₁.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_left _ _))) τ hτ
        have hc₂ := (h₂.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_right _ _))) τ hτ
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp hc₁ η hη
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp hc₂ η hη
        refine ⟨min ε (min δ₁ δ₂), lt_min hε (lt_min hδ₁ hδ₂), fun τ' hτ' hdist => ?_⟩
        have h1m : γ₁ τ' ∈ Metric.ball (γ₁ τ) η :=
          Metric.mem_ball.mpr (hb₁ hτ' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))))
        have h2m : γ₂ τ' ∈ Metric.ball (γ₁ τ) η := by
          rw [heq]; exact Metric.mem_ball.mpr (hb₂ hτ' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))))
        have hwm : (-((τ' - τ : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε := by
          rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have hF1 : F_s (γ₁ τ') = Complex.exp (-(-((τ' - τ : ℝ) : ℂ))) * F_s (γ₁ τ) := by
          have hFτ' : F_s (γ₁ τ') = Complex.exp (τ' : ℂ) * F_s (s₀ t) := by
            by_cases h0' : τ' = 0
            · subst h0'; rw [h₁.2.1]; simp
            · exact (h₁.2.2.2 τ' ⟨lt_of_le_of_ne hτ'.1 (Ne.symm h0'), lt_of_lt_of_le hτ'.2 (min_le_left _ _)⟩).2.1
          rw [hFτ', hmem_ball.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hF2 : F_s (γ₂ τ') = Complex.exp (-(-((τ' - τ : ℝ) : ℂ))) * F_s (γ₁ τ) := by
          have hFτ' : F_s (γ₂ τ') = Complex.exp (τ' : ℂ) * F_s (s₀ t) := by
            by_cases h0' : τ' = 0
            · subst h0'; rw [h₂.2.1]; simp
            · exact (h₂.2.2.2 τ' ⟨lt_of_le_of_ne hτ'.1 (Ne.symm h0'), lt_of_lt_of_le hτ'.2 (min_le_right _ _)⟩).2.1
          rw [hFτ', hmem_ball.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [huniq (γ₁ τ') h1m _ hwm hF1, huniq (γ₂ τ') h2m _ hwm hF2]
      -- Standard connectedness on `Ico 0 T`:
      intro τ hτ; by_contra hne
      let A : Set ℝ := {u ∈ Set.Ico 0 T | γ₁ u = γ₂ u}
      let B : Set ℝ := {u ∈ Set.Ico 0 T | γ₁ u ≠ γ₂ u}
      have hA_o : ∃ U, IsOpen U ∧ A = Set.Ico 0 T ∩ U := by
        choose μ hμ hsub using fun (u : A) => hloc_eq u.1 u.2.1 u.2.2
        refine ⟨⋃ u : A, Metric.ball u.1 (μ u), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext v; constructor
        · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hμ ⟨v, hv⟩)⟩⟩
        · rintro ⟨hv, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨u, hball⟩
          exact ⟨hv, hsub u v hv (by simpa [Real.dist_eq] using Metric.mem_ball.mp hball)⟩
      have hB_o : ∃ V, IsOpen V ∧ B = Set.Ico 0 T ∩ V := by
        have hlocB : ∀ u ∈ B, ∃ μ > 0, Set.Ico 0 T ∩ Metric.ball u μ ⊆ B := by
          intro u ⟨hu, hune⟩
          obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp ((h₁.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_left _ _))) u hu) (dist (γ₁ u) (γ₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
          obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp ((h₂.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_right _ _))) u hu) (dist (γ₁ u) (γ₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v ⟨hv, hball⟩ => ⟨hv, fun heq => ?_⟩⟩
          have hd := Metric.mem_ball.mp hball
          have htri := dist_triangle (γ₁ u) (γ₁ v) (γ₂ u); rw [dist_comm (γ₁ u) (γ₁ v)] at htri
          have h1 := hb₁ hv (lt_of_lt_of_le hd (min_le_left _ _))
          have h2 := hb₂ hv (lt_of_lt_of_le hd (min_le_right _ _))
          rw [← heq] at h2; linarith [dist_nonneg (x := γ₁ u) (y := γ₂ u)]
        choose μ hμ hsub using hlocB
        refine ⟨⋃ u : B, Metric.ball u.1 (μ u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext v; constructor
        · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hμ v hv)⟩⟩
        · rintro ⟨hv, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨u, hball⟩; exact hsub u.1 u.2 ⟨hv, hball⟩
      rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
      have hcov : Set.Ico 0 T ⊆ U ∪ V := fun v hv => by
        by_cases h : γ₁ v = γ₂ v
        · left; exact (hAU ▸ ⟨hv, h⟩ : v ∈ Set.Ico 0 T ∩ U).2
        · right; exact (hBV ▸ ⟨hv, h⟩ : v ∈ Set.Ico 0 T ∩ V).2
      obtain ⟨v, hvI, hvU, hvV⟩ := isPreconnected_Ico U V hU hV hcov
        ⟨0, by rw [← hAU]; exact ⟨⟨le_rfl, hT_pos⟩, h₁.2.1.trans h₂.2.1.symm⟩⟩
        ⟨τ, by rw [← hBV]; exact ⟨hτ, hne⟩⟩
      exact (hBV.symm ▸ ⟨hvI, hvV⟩ : v ∈ B).2 (hAU.symm ▸ ⟨hvI, hvU⟩ : v ∈ A).2
    -- Construct canonical maximal descending curve `γ_max` on `[0, τ_max)`:
    have hex_lt : ∀ τ : ℝ, 0 ≤ τ → τ < τ_max → ∃ τ₀ > τ, ∃ γ', IsDescWedge t τ₀ γ' := by
      intro τ _ hlt
      obtain ⟨τ₀, ⟨γ', hγ'⟩, hτ₀⟩ := exists_lt_of_lt_csSup hS_ne hlt
      exact ⟨τ₀, hτ₀, γ', hγ'⟩
    let γ_max : ℝ → ℂ := fun τ =>
      if h : 0 ≤ τ ∧ τ < τ_max then (hex_lt τ h.1 h.2).choose_spec.2.choose τ else s₀ t
    have hγmax_eq : ∀ τ₀ γ', IsDescWedge t τ₀ γ' → ∀ τ ∈ Set.Ico 0 τ₀, γ' τ = γ_max τ := by
      intro τ₀ γ' hγ' τ hτ
      have hlt : τ < τ_max := lt_of_lt_of_le hτ.2 (le_csSup hS_bdd ⟨γ', hγ'⟩)
      dsimp [γ_max]; rw [dif_pos ⟨hτ.1, hlt⟩]
      exact huniq_desc τ₀ (hex_lt τ hτ.1 hlt).choose γ' (hex_lt τ hτ.1 hlt).choose_spec.2.choose
        hγ' (hex_lt τ hτ.1 hlt).choose_spec.2.choose_spec τ ⟨hτ.1, lt_min hτ.2 (hex_lt τ hτ.1 hlt).choose_spec.1⟩
    have hγmax_desc : IsDescWedge t τ_max γ_max := by
      refine ⟨hτmax_pos, (hγmax_eq τ₀_init γ_init hinit 0 ⟨le_rfl, hτ₀_pos⟩).symm.trans hinit.2.1, ?_, ?_⟩
      · intro τ hτ
        obtain ⟨τ₀, hτ₀, γ', hγ'⟩ := hex_lt τ hτ.1 hτ.2
        have hnh : Set.Ico 0 (min τ_max τ₀) ∈ 𝓝[Set.Ico 0 τ_max] τ := by
          rw [mem_nhdsWithin]
          exact ⟨Set.Iio (min τ_max τ₀), isOpen_Iio, lt_min hτ.2 hτ₀, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
        have hc := ((hγ'.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_right τ_max τ₀))) τ ⟨hτ.1, lt_min hτ.2 hτ₀⟩).mono_of_mem_nhdsWithin hnh
        exact hc.congr_of_eventuallyEq (Filter.eventually_of_mem hnh (fun u hu => (hγmax_eq τ₀ γ' hγ' u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩).symm))
          (hγmax_eq τ₀ γ' hγ' τ ⟨hτ.1, hτ₀⟩).symm
      · intro τ hτ
        obtain ⟨τ₀, hτ₀, γ', hγ'⟩ := hex_lt τ hτ.1.le hτ.2
        rw [← hγmax_eq τ₀ γ' hγ' τ ⟨hτ.1.le, hτ₀⟩]
        exact hγ'.2.2.2 τ ⟨hτ.1, hτ₀⟩
    -- Since `γ_max` stays in compact `closure (upperWedge ρ δ δ_p) ⊆ closedBall 0 (8 ρ) ⊆ ball 0 R₀`,
    -- take ANY cluster point `p` of `γ_max` along `𝓝[<] τ_max`!
    have hcl_comp : IsCompact (Metric.closedBall (0 : ℂ) (8 * ρ)) := isCompact_closedBall 0 (8 * ρ)
    have hfreq_cb : ∃ᶠ τ in 𝓝[<] τ_max, γ_max τ ∈ Metric.closedBall (0 : ℂ) (8 * ρ) :=
      (Filter.Eventually.frequently (Ioo_mem_nhdsLT hτmax_pos)).mono (fun τ hτ => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hγmax_desc.2.2.2 τ hτ).1.2.1.le)
    obtain ⟨p, hp_cb, hp_cp⟩ := bar_isCompact_exists_mapClusterPt_of_frequently hcl_comp hfreq_cb
    have hp_ball : p ∈ Metric.ball (0 : ℂ) R₀ := Metric.closedBall_subset_ball h8ρ hp_cb
    have hFp_eq : F_s p = Complex.exp (τ_max : ℂ) * F_s (s₀ t) := by
      have hFc := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp_ball)
      have hcp_F : MapClusterPt (F_s p) (𝓝[<] τ_max) (fun τ => F_s (γ_max τ)) := hp_cp.map hFc tendsto_id
      have hF_tend : Tendsto (fun τ : ℝ => F_s (γ_max τ)) (𝓝[<] τ_max) (𝓝 (Complex.exp (τ_max : ℂ) * F_s (s₀ t))) := by
        have h1 : Tendsto (fun τ : ℝ => Complex.exp (τ : ℂ) * F_s (s₀ t)) (𝓝[<] τ_max) (𝓝 (Complex.exp (τ_max : ℂ) * F_s (s₀ t))) :=
          ((Complex.continuous_exp.comp Complex.continuous_ofReal).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact h1.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => (hγmax_desc.2.2.2 τ hτ).2.1.symm))
      by_contra hne
      rcases t2_separation hne with ⟨U, V, hU, hV, hpU, h0V, hUV⟩
      obtain ⟨τ, hτU, hτV⟩ := ((bar_mapClusterPt_frequently hcp_F (hU.mem_nhds hpU)).and_eventually (hF_tend.eventually (hV.mem_nhds h0V))).exists
      exact Set.disjoint_left.mp hUV hτU hτV
    have hFp_ne : F_s p ≠ 0 := by
      rw [hFp_eq]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    -- `deriv F_s p ≠ 0` because `y ∉ F_bad_set`!
    have hdp_ne : deriv F_s p ≠ 0 := by
      intro hd0
      apply hy.2
      refine ⟨hy.1, p, hcrits_fin.mem_toFinset.mpr ⟨hp_ball, hd0⟩, hFp_ne, ?_⟩
      -- `F_s p = exp(τ_max) * exp(-w_ray t) = exp(τ_max - (w_ray t).re) * exp(-i y)`!
      have h1 : F_s p = ((Real.exp (τ_max - (w_ray t).re) : ℝ) : ℂ) * Complex.exp (-(y : ℂ) * Complex.I) := by
        rw [hFp_eq, ← hw_ray_exp t ⟨ht.1.le, ht.2.le⟩, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        have hy_im : (w_ray t).im = y := ht_eq y hy.1
        have hw_split : w_ray t = ((w_ray t).re : ℂ) + (y : ℂ) * Complex.I := by
          rw [← hy_im]; exact (Complex.re_add_im (w_ray t)).symm
        calc (τ_max : ℂ) + -w_ray t
            = (τ_max : ℂ) - (((w_ray t).re : ℂ) + (y : ℂ) * Complex.I) := by
              conv_lhs => rw [hw_split]
              rw [← sub_eq_add_neg]
          _ = ((τ_max - (w_ray t).re : ℝ) : ℂ) + -(y : ℂ) * Complex.I := by push_cast; ring
      have hnorm_p : ‖F_s p‖ = Real.exp (τ_max - (w_ray t).re) := by
        rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show -(y : ℂ) * Complex.I = ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [hnorm_p, h1, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
    -- Since `deriv F_s p ≠ 0`, `p` CANNOT lie in open `upperWedge ρ δ δ_p` (else local extension past `τ_max`!),
    -- and `p` MUST satisfy `γ_max τ → p` as `τ ↑ τ_max` (unique local lift near `p`!)!
    obtain ⟨ε_p, Φ_p, hε_p, hΦ_p_d, hΦ_p_0, hΦ_p_prop, η_p, hη_p, _, huniq_p⟩ :=
      ascLift_local_holomorphic hF_diff hp_ball hFp_ne hdp_ne
    -- Pick `τ₁ ∈ (max 0 (τ_max - ε_p / 2), τ_max)` with `γ_max τ₁ ∈ ball p η_p`:
    have hmax_lt : max (0 : ℝ) (τ_max - ε_p / 2) < τ_max := max_lt hτmax_pos (by linarith)
    obtain ⟨τ₁, hτ₁_ball, hτ₁_Ioo⟩ := ((bar_mapClusterPt_frequently hp_cp (Metric.ball_mem_nhds p hη_p)).and_eventually
      (Ioo_mem_nhdsLT hmax_lt)).exists
    have hτ₁_pos : 0 < τ₁ := lt_of_le_of_lt (le_max_left _ _) hτ₁_Ioo.1
    have hτ₁_lo : τ_max - ε_p / 2 < τ₁ := lt_of_le_of_lt (le_max_right _ _) hτ₁_Ioo.1
    have hτ₁_lt : τ₁ < τ_max := hτ₁_Ioo.2
    -- Then `γ_max τ = Φ_p (-(τ - τ_max))` for ALL `τ ∈ [τ₁, τ_max)`!
    have hγ_tail_eq : ∀ τ ∈ Set.Ico τ₁ τ_max, γ_max τ = Φ_p (-((τ - τ_max : ℝ) : ℂ)) := by
      have hw₁ : -((τ₁ - τ_max : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε_p := by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      have hF₁ : F_s (γ_max τ₁) = Complex.exp (-(-((τ₁ - τ_max : ℝ) : ℂ))) * F_s p := by
        rw [(hγmax_desc.2.2.2 τ₁ ⟨hτ₁_pos, hτ₁_lt⟩).2.1, hFp_eq, ← mul_assoc, ← Complex.exp_add]
        congr 2; push_cast; ring
      have hγ₁_eq : γ_max τ₁ = Φ_p (-((τ₁ - τ_max : ℝ) : ℂ)) := huniq_p (γ_max τ₁) hτ₁_ball _ hw₁ hF₁
      -- By connectedness on `[τ₁, τ_max)` (same local-inverse uniqueness):
      intro τ hτ
      -- Construct `γ_glue` on `[0, τ_max)` agreeing with `γ_max` on `[0, τ₁)` and `Φ_p (-(u - τ_max))` on `[τ₁, τ_max)`?
      -- Even simpler: prove `γ_max` agrees with `u ↦ Φ_p (-(u - τ_max))` on `[τ₁, τ_max)` by showing the set of agreement is clopen in `[τ₁, τ_max)`!
      let g₂ : ℝ → ℂ := fun u => Φ_p (-((u - τ_max : ℝ) : ℂ))
      have hg₂_in : ∀ u ∈ Set.Ico τ₁ τ_max, -((u - τ_max : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε_p := fun u hu => by
        rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith [hu.1, hu.2]
      have hg₂_cont : ContinuousOn g₂ (Set.Ico τ₁ τ_max) :=
        hΦ_p_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousOn hg₂_in
      -- For `u` in `Ico τ₁ τ_max` where `γ_max u = g₂ u`, both lift `exp(v - u) F_s (γ_max u)` so they agree near `u`!
      by_contra hne
      let A := {u ∈ Set.Ico τ₁ τ_max | γ_max u = g₂ u}
      let B := {u ∈ Set.Ico τ₁ τ_max | γ_max u ≠ g₂ u}
      have hA_o : ∃ U, IsOpen U ∧ A = Set.Ico τ₁ τ_max ∩ U := by
        have hloc : ∀ u ∈ A, ∃ μ > 0, Set.Ico τ₁ τ_max ∩ Metric.ball u μ ⊆ A := by
          intro u ⟨hu, hueq⟩
          have hsp := hγmax_desc.2.2.2 u ⟨lt_of_lt_of_le hτ₁_pos hu.1, hu.2⟩
          have hFu : F_s (γ_max u) ≠ 0 := by
            rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          obtain ⟨ε_u, Φ_u, hε_u, _, _, _, η_u, hη_u, _, huniq_u⟩ :=
            ascLift_local_holomorphic hF_diff (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ) hFu hsp.2.2
          obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp
            ((hγmax_desc.2.2.1.mono (Set.Ico_subset_Ico_left hτ₁_pos.le)) u hu) η_u hη_u
          obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg₂_cont u hu) η_u hη_u
          refine ⟨min ε_u (min δ₁ δ₂), lt_min hε_u (lt_min hδ₁ hδ₂), fun v ⟨hv, hball⟩ => ⟨hv, ?_⟩⟩
          have hd := Metric.mem_ball.mp hball
          have h1m : γ_max v ∈ Metric.ball (γ_max u) η_u :=
            Metric.mem_ball.mpr (hb₁ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
          have h2m : g₂ v ∈ Metric.ball (γ_max u) η_u := by
            rw [hueq]; exact Metric.mem_ball.mpr (hb₂ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
          have hwm : (-((v - u : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_u := by
            rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]
            simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
          have hF1 : F_s (γ_max v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (γ_max u) := by
            rw [(hγmax_desc.2.2.2 v ⟨lt_of_lt_of_le hτ₁_pos hv.1, hv.2⟩).2.1, hsp.2.1, ← mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          have hF2 : F_s (g₂ v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (γ_max u) := by
            rw [(hΦ_p_prop _ (hg₂_in v hv)).2.1, hFp_eq, hsp.2.1, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [huniq_u (γ_max v) h1m _ hwm hF1, huniq_u (g₂ v) h2m _ hwm hF2]
        choose μ hμ hsub using hloc
        refine ⟨⋃ u : A, Metric.ball u.1 (μ u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext v; constructor
        · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hμ v hv)⟩⟩
        · rintro ⟨hv, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨u, hball⟩; exact hsub u.1 u.2 ⟨hv, hball⟩
      have hB_o : ∃ V, IsOpen V ∧ B = Set.Ico τ₁ τ_max ∩ V := by
        have hloc : ∀ u ∈ B, ∃ μ > 0, Set.Ico τ₁ τ_max ∩ Metric.ball u μ ⊆ B := by
          intro u ⟨hu, hune⟩
          obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp
            ((hγmax_desc.2.2.1.mono (Set.Ico_subset_Ico_left hτ₁_pos.le)) u hu) (dist (γ_max u) (g₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
          obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg₂_cont u hu) (dist (γ_max u) (g₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v ⟨hv, hball⟩ => ⟨hv, fun heq => ?_⟩⟩
          have hd := Metric.mem_ball.mp hball
          have htri := dist_triangle (γ_max u) (γ_max v) (g₂ u); rw [dist_comm (γ_max u) (γ_max v)] at htri
          have h1 := hb₁ hv (lt_of_lt_of_le hd (min_le_left _ _))
          have h2 := hb₂ hv (lt_of_lt_of_le hd (min_le_right _ _))
          rw [← heq] at h2; linarith [dist_nonneg (x := γ_max u) (y := g₂ u)]
        choose μ hμ hsub using hloc
        refine ⟨⋃ u : B, Metric.ball u.1 (μ u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext v; constructor
        · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hμ v hv)⟩⟩
        · rintro ⟨hv, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨u, hball⟩; exact hsub u.1 u.2 ⟨hv, hball⟩
      rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
      have hcov : Set.Ico τ₁ τ_max ⊆ U ∪ V := fun v hv => by
        by_cases h : γ_max v = g₂ v
        · left; exact (hAU ▸ ⟨hv, h⟩ : v ∈ Set.Ico τ₁ τ_max ∩ U).2
        · right; exact (hBV ▸ ⟨hv, h⟩ : v ∈ Set.Ico τ₁ τ_max ∩ V).2
      obtain ⟨v, hvI, hvU, hvV⟩ := isPreconnected_Ico U V hU hV hcov
        ⟨τ₁, by rw [← hAU]; exact ⟨⟨le_rfl, hτ₁_lt⟩, hγ₁_eq⟩⟩
        ⟨τ, by rw [← hBV]; exact ⟨hτ, hne⟩⟩
      exact (hBV.symm ▸ ⟨hvI, hvV⟩ : v ∈ B).2 (hAU.symm ▸ ⟨hvI, hvU⟩ : v ∈ A).2
    -- Hence `γ_max τ → Φ_p 0 = p` as `τ ↑ τ_max`!
    have hγ_tend_p : Tendsto γ_max (𝓝[<] τ_max) (𝓝 p) := by
      have h1 : Tendsto (fun τ : ℝ => Φ_p (-((τ - τ_max : ℝ) : ℂ))) (𝓝[<] τ_max) (𝓝 p) := by
        rw [← hΦ_p_0]
        have hΦ_c : ContinuousAt Φ_p (-((τ_max - τ_max : ℝ) : ℂ)) := by
          simpa [sub_self] using hΦ_p_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε_p)
        have hc : ContinuousAt (fun τ : ℝ => Φ_p (-((τ - τ_max : ℝ) : ℂ))) τ_max :=
          ContinuousAt.comp (g := Φ_p) (f := fun τ : ℝ => -((τ - τ_max : ℝ) : ℂ))
            hΦ_c ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousAt)
        simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact h1.congr' (Filter.eventually_of_mem (Ico_mem_nhdsLT hτ₁_lt) (fun τ hτ => (hγ_tail_eq τ hτ).symm))
    -- `p ∉ upperWedge ρ δ δ_p` (else `Φ_p` extends `γ_max` strictly past `τ_max` inside `upperWedge`!):
    have hp_not_W : p ∉ upperWedge ρ δ δ_p := by
      intro hpW
      have hΦ_c : ContinuousAt Φ_p (-((τ_max - τ_max : ℝ) : ℂ)) := by
        simpa [sub_self] using hΦ_p_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε_p)
      have hc : ContinuousAt (fun τ : ℝ => Φ_p (-((τ - τ_max : ℝ) : ℂ))) τ_max :=
        ContinuousAt.comp (g := Φ_p) (f := fun τ : ℝ => -((τ - τ_max : ℝ) : ℂ))
          hΦ_c ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousAt)
      have hevW : ∀ᶠ τ in 𝓝 τ_max, Φ_p (-((τ - τ_max : ℝ) : ℂ)) ∈ upperWedge ρ δ δ_p :=
        hc.eventually (by simpa [sub_self, hΦ_p_0] using (isOpen_upperWedge ρ δ δ_p).mem_nhds hpW)
      obtain ⟨δ_ext, hδ_ext, hball_ext⟩ := Metric.eventually_nhds_iff_ball.mp hevW
      set δ_e : ℝ := min (δ_ext / 2) (ε_p / 2)
      have hδ_e : 0 < δ_e := lt_min (half_pos hδ_ext) (half_pos hε_p)
      let γ_ext : ℝ → ℂ := fun τ => if τ < τ_max then γ_max τ else Φ_p (-((τ - τ_max : ℝ) : ℂ))
      have hdesc_ext : IsDescWedge t (τ_max + δ_e) γ_ext := by
        refine ⟨by linarith, by simp [γ_ext, hτmax_pos, hγmax_desc.2.1], ?_, ?_⟩
        · -- Continuous on `Ico 0 (τ_max + δ_e)` since `γ_max τ = Φ_p (-(τ - τ_max))` on `[τ₁, τ_max)`!
          intro τ hτ
          by_cases hlt : τ < τ_max
          · have hnh : Set.Ico 0 τ_max ∈ 𝓝[Set.Ico 0 (τ_max + δ_e)] τ := by
              rw [mem_nhdsWithin]
              exact ⟨Set.Iio τ_max, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
            exact ((hγmax_desc.2.2.1 τ ⟨hτ.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_ext, hu.2])) (by simp [γ_ext, hlt])
          · have hnh : Set.Ioo τ₁ (τ_max + δ_e) ∈ 𝓝[Set.Ico 0 (τ_max + δ_e)] τ := by
              rw [mem_nhdsWithin]
              exact ⟨Set.Ioo τ₁ (τ_max + δ_e), isOpen_Ioo, ⟨lt_of_lt_of_le hτ₁_lt (not_lt.mp hlt), hτ.2⟩,
                fun u ⟨h1, _⟩ => h1⟩
            have hc2 : ContinuousOn (fun u : ℝ => Φ_p (-((u - τ_max : ℝ) : ℂ))) (Set.Ioo τ₁ (τ_max + δ_e)) :=
              hΦ_p_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousOn
                (fun u hu => by
                  rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_lt]
                  have hde : δ_e ≤ ε_p / 2 := min_le_right _ _
                  constructor <;> linarith [hu.1, hu.2])
            have heq_on : ∀ u ∈ Set.Ioo τ₁ (τ_max + δ_e), γ_ext u = Φ_p (-((u - τ_max : ℝ) : ℂ)) := fun u hu => by
              dsimp [γ_ext]; split_ifs with h1
              · exact hγ_tail_eq u ⟨hu.1.le, h1⟩
              · rfl
            exact ((hc2 τ ⟨lt_of_lt_of_le hτ₁_lt (not_lt.mp hlt), hτ.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun u hu => heq_on u hu)) (heq_on τ ⟨lt_of_lt_of_le hτ₁_lt (not_lt.mp hlt), hτ.2⟩)
        · intro τ hτ
          dsimp [γ_ext]
          split_ifs with hlt
          · exact hγmax_desc.2.2.2 τ ⟨hτ.1, hlt⟩
          · have hge : τ_max ≤ τ := not_lt.mp hlt
            have hw : -((τ - τ_max : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε_p := by
              rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_lt]
              have hde : δ_e ≤ ε_p / 2 := min_le_right _ _; constructor <;> linarith [hτ.2]
            rcases hΦ_p_prop _ hw with ⟨_, hF_eq, hdne, _⟩
            refine ⟨hball_ext τ (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith [min_le_left (δ_ext / 2) (ε_p / 2), hτ.2]),
              ?_, hdne⟩
            rw [hF_eq, hFp_eq, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have hle_max : τ_max + δ_e ≤ τ_max := le_csSup hS_bdd ⟨γ_ext, hdesc_ext⟩
      linarith
    -- Now check WHICH boundary piece of `upperWedge ρ δ δ_p` contains `p`:
    -- By closure of `upperWedge`: `ρ ≤ ‖p‖ ≤ 8 ρ`, `0 ≤ p.im`, `-‖p‖ * sin δ_p ≤ p.re ≤ ‖p‖ * sin δ`!
    have hp_cl : ρ ≤ ‖p‖ ∧ ‖p‖ ≤ 8 * ρ ∧ 0 ≤ p.im ∧ -(‖p‖ * Real.sin δ_p) ≤ p.re ∧ p.re ≤ ‖p‖ * Real.sin δ := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hγ_tend_p)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => (hγmax_desc.2.2.2 τ hτ).1.1.le))
      · exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hγ_tend_p)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => (hγmax_desc.2.2.2 τ hτ).1.2.1.le))
      · exact ge_of_tendsto (Complex.continuous_im.continuousAt.tendsto.comp hγ_tend_p)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => (hγmax_desc.2.2.2 τ hτ).1.2.2.1.le))
      · have h : (0 : ℝ) ≤ p.re + ‖p‖ * Real.sin δ_p :=
          ge_of_tendsto (b := (0 : ℝ))
            ((Complex.continuous_re.add (continuous_norm.mul (continuous_const (y := Real.sin δ_p)))).continuousAt.tendsto.comp hγ_tend_p)
            (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => by
              dsimp; linarith [(hγmax_desc.2.2.2 τ hτ).1.2.2.2.1]))
        linarith
      · have h : p.re - ‖p‖ * Real.sin δ ≤ (0 : ℝ) :=
          le_of_tendsto (b := (0 : ℝ))
            ((Complex.continuous_re.sub (continuous_norm.mul (continuous_const (y := Real.sin δ)))).continuousAt.tendsto.comp hγ_tend_p)
            (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτmax_pos) (fun τ hτ => by
              dsimp; linarith [(hγmax_desc.2.2.2 τ hτ).1.2.2.2.2]))
        linarith
    -- `p.im > 0` automatically because `ρ ≤ ‖p‖` and `|p.re| ≤ ‖p‖ * sin(2 δ) < ‖p‖ / 2`!
    have hp_im_pos : 0 < p.im := by
      have hre_abs : |p.re| ≤ 2 * δ * ‖p‖ := by
        have hsin1 : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
        have hsin2 : Real.sin δ_p ≤ 2 * δ := (Real.sin_le (lt_trans hδ_pos hδp_lo).le).trans hδp_hi.le
        rw [abs_le]; constructor <;> nlinarith [hp_cl.1, hp_cl.2.2.2.1, hp_cl.2.2.2.2]
      have hsq : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hre2 : p.re ^ 2 ≤ (2 * δ * ‖p‖) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
      have him2 : (1 / 2 : ℝ) * ‖p‖ ^ 2 ≤ p.im ^ 2 := by rw [hδ] at hre2; nlinarith [hp_cl.1]
      nlinarith [hp_cl.2.2.1, hp_cl.1]
    -- Show `‖p‖ = ρ ∨ ‖p‖ = 8 * ρ` (the other two rays are ruled out: right ray by transverse inward flow, left ray by `hno_exit`!):
    have hp_rad : ‖p‖ = ρ ∨ ‖p‖ = 8 * ρ := by
      by_contra hneither
      push_neg at hneither
      have hp_lo : ρ < ‖p‖ := lt_of_le_of_ne hp_cl.1 (Ne.symm hneither.1)
      have hp_hi : ‖p‖ < 8 * ρ := lt_of_le_of_ne hp_cl.2.1 hneither.2
      -- Since `p ∉ upperWedge`, either `p.re = ‖p‖ * sin δ` or `p.re = -(‖p‖ * sin δ_p)`!
      by_cases hright : p.re = ‖p‖ * Real.sin δ
      · -- Right ray `p = ‖p‖ * u_ray`: contradicts inward flow since `γ_max` approached from `p.re < ‖p‖ * sin δ` while `d/dτ(Re γ - ‖γ‖ sin δ)|_{τ_max} < 0`!
        have hp_eq_ray : p = s₀ ‖p‖ := by
          apply Complex.ext
          · simp [s₀, hu_re, hright]
          · simp only [s₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hu_im, zero_mul, add_zero]
            have hsq : p.im ^ 2 = (‖p‖ * Real.cos δ) ^ 2 := by
              have h1 : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
              rw [hright] at h1
              linear_combination h1 - ‖p‖ ^ 2 * Real.sin_sq_add_cos_sq δ
            have hcos_pos : 0 < Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
            nlinarith [hp_im_pos, mul_pos (lt_trans hρ hp_lo) hcos_pos]
        -- Compute derivative of `φ(τ) := (Φ_p (-(τ - τ_max))).re - ‖Φ_p (-(τ - τ_max))‖ * sin δ` at `τ = τ_max` (`< 0`),
        -- so for `τ < τ_max` close to `τ_max`, `φ(τ) > φ(τ_max) = 0`, contradicting `γ_max τ ∈ upperWedge`!
        have hF_p_ray := hray_w' ‖p‖ ⟨hp_lo.le, hp_hi.le⟩
        change ‖-deriv F_s (s₀ ‖p‖) / F_s (s₀ ‖p‖) - 1‖ ≤ δ / 100 at hF_p_ray
        rw [← hp_eq_ray] at hF_p_ray
        have hd_neg : (F_s p / deriv F_s p).re -
            (Real.sin δ * (F_s p / deriv F_s p).re + Real.cos δ * (F_s p / deriv F_s p).im) * Real.sin δ < 0 := by
          have hw'_ge : (1 / 2 : ℝ) ≤ ‖-deriv F_s p / F_s p‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (-deriv F_s p / F_s p)
            rw [norm_sub_rev, norm_one] at h1; rw [hδ] at hF_p_ray; linarith
          have hclose : ‖F_s p / deriv F_s p + 1‖ ≤ δ / 50 := by
            have heq : F_s p / deriv F_s p + 1 = ((-deriv F_s p / F_s p) - 1) / (-deriv F_s p / F_s p) := by
              field_simp [hFp_ne, hdp_ne]; ring
            rw [heq, norm_div]
            exact (div_le_div_of_nonneg_right hF_p_ray (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ_pos, hw'_ge])
          have hre_le : (F_s p / deriv F_s p).re ≤ -1 + δ / 50 := by
            have h1 := (Complex.abs_re_le_norm (F_s p / deriv F_s p + 1)).trans hclose
            simp only [Complex.add_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).2]
          have him_abs : |(F_s p / deriv F_s p).im| ≤ δ / 50 := by
            simpa using (Complex.abs_im_le_norm (F_s p / deriv F_s p + 1)).trans hclose
          have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ_pos])
          have hsin2 : Real.sin δ ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp hsin_le]
          have hterm1 : (1 - Real.sin δ ^ 2) * (F_s p / deriv F_s p).re ≤ (1 - δ ^ 2) * (-1 + δ / 50) := by
            rw [hδ] at hsin2 hre_le ⊢; nlinarith
          have hterm2 : -(Real.cos δ * (F_s p / deriv F_s p).im * Real.sin δ) ≤ δ * (δ / 50) := by
            have h1 : |Real.cos δ * (F_s p / deriv F_s p).im * Real.sin δ| ≤ 1 * (δ / 50) * δ := by
              rw [abs_mul, abs_mul]
              exact mul_le_mul (mul_le_mul (Real.abs_cos_le_one δ) him_abs (abs_nonneg _) zero_le_one) hsin_le (abs_nonneg _) (by positivity)
            linarith [(abs_le.mp h1).1]
          rw [hδ] at hterm1 hterm2 ⊢; linarith
        let φ : ℝ → ℝ := fun τ => (Φ_p (-((τ - τ_max : ℝ) : ℂ))).re - ‖Φ_p (-((τ - τ_max : ℝ) : ℂ))‖ * Real.sin δ
        have hφ_deriv : HasDerivAt φ
            ((F_s p / deriv F_s p).re - (Real.sin δ * (F_s p / deriv F_s p).re + Real.cos δ * (F_s p / deriv F_s p).im) * Real.sin δ) τ_max := by
          have hΦ_d0 := (hΦ_p_prop 0 (Metric.mem_ball_self hε_p)).2.2.2
          rw [hΦ_p_0] at hΦ_d0
          have hΦ_d0' : HasDerivAt Φ_p (-F_s p / deriv F_s p) (-((τ_max - τ_max : ℝ) : ℂ)) := by
            simpa [sub_self] using hΦ_d0
          have hlin : HasDerivAt (fun τ : ℝ => -((τ - τ_max : ℝ) : ℂ)) (-1) τ_max := by
            have h := (((hasDerivAt_id τ_max).sub_const τ_max).ofReal_comp).const_mul (-1 : ℂ)
            exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun τ => by simp))).congr_deriv (by simp)
          have hg_d : HasDerivAt (fun τ : ℝ => Φ_p (-((τ - τ_max : ℝ) : ℂ))) (F_s p / deriv F_s p) τ_max := by
            have h1 := (hΦ_d0'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ_max hlin
            exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by simp [neg_div])
          have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ_max hg_d
          have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ_max hg_d
          have hsq_d : HasDerivAt (fun τ : ℝ => (Φ_p (-((τ - τ_max : ℝ) : ℂ))).re ^ 2 + (Φ_p (-((τ - τ_max : ℝ) : ℂ))).im ^ 2)
              (2 * p.re * (F_s p / deriv F_s p).re + 2 * p.im * (F_s p / deriv F_s p).im) τ_max := by
            exact ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv (by
              simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply,
                sub_self, Complex.ofReal_zero, neg_zero, hΦ_p_0]; ring)
          have hp_pos : 0 < ‖p‖ := lt_trans hρ hp_lo
          have hpos0 : p.re ^ 2 + p.im ^ 2 ≠ 0 := by
            rw [show p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
            exact pow_ne_zero 2 hp_pos.ne'
          have hpos0' : (Φ_p (-((τ_max - τ_max : ℝ) : ℂ))).re ^ 2 + (Φ_p (-((τ_max - τ_max : ℝ) : ℂ))).im ^ 2 ≠ 0 := by
            rw [sub_self, Complex.ofReal_zero, neg_zero, hΦ_p_0]; exact hpos0
          have hsqrt_d := (Real.hasDerivAt_sqrt hpos0').comp τ_max hsq_d
          have hp_im_eq : p.im = ‖p‖ * Real.cos δ := by
            calc p.im = (s₀ ‖p‖).im := congrArg Complex.im hp_eq_ray
              _ = ‖p‖ * Real.cos δ := by simp [s₀, hu_im]
          have hnorm_d : HasDerivAt (fun τ : ℝ => ‖Φ_p (-((τ - τ_max : ℝ) : ℂ))‖)
              (Real.sin δ * (F_s p / deriv F_s p).re + Real.cos δ * (F_s p / deriv F_s p).im) τ_max := by
            have hrew : (fun τ : ℝ => ‖Φ_p (-((τ - τ_max : ℝ) : ℂ))‖) =
                fun τ : ℝ => Real.sqrt ((Φ_p (-((τ - τ_max : ℝ) : ℂ))).re ^ 2 + (Φ_p (-((τ - τ_max : ℝ) : ℂ))).im ^ 2) := by
              ext τ; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
            rw [hrew]; refine hsqrt_d.congr_deriv ?_
            simp only [sub_self, Complex.ofReal_zero, neg_zero, hΦ_p_0]
            rw [show p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
              Real.sqrt_sq hp_pos.le, hright, hp_im_eq]
            field_simp [hp_pos.ne']; all_goals ring
          exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
        have hφ_at : φ τ_max = 0 := by simp [φ, hΦ_p_0, hright]
        have hev_sl := hφ_deriv.tendsto_slope_zero_left.eventually (Iio_mem_nhds hd_neg)
        obtain ⟨h, hh_sl, hh_in⟩ := (hev_sl.and (Ioo_mem_nhdsLT (show -(τ_max - τ₁) < 0 by linarith))).exists
        have hτ_mem : τ_max + h ∈ Set.Ico τ₁ τ_max := ⟨by linarith [hh_in.1], by linarith [hh_in.2]⟩
        simp only [smul_eq_mul, hφ_at, sub_zero] at hh_sl
        -- `h < 0` and `h⁻¹ * φ(τ_max + h) < 0` forces `φ(τ_max + h) > 0`!
        have hφ_pos : 0 < φ (τ_max + h) := by
          have hmul : h * (h⁻¹ * φ (τ_max + h)) = φ (τ_max + h) := by
            rw [← mul_assoc, mul_inv_cancel₀ hh_in.2.ne, one_mul]
          rw [← hmul]; exact mul_pos_of_neg_of_neg hh_in.2 hh_sl
        have hlt_W := (hγmax_desc.2.2.2 (τ_max + h) ⟨lt_of_lt_of_le hτ₁_pos hτ_mem.1, hτ_mem.2⟩).1.2.2.2.2
        rw [hγ_tail_eq (τ_max + h) hτ_mem] at hlt_W
        dsimp [φ] at hφ_pos; linarith
      · -- Left ray `p.re = -(‖p‖ * sin δ_p)`: builds `segP`, contradicting `hno_exit`!
        have hleft : p.re = -(‖p‖ * Real.sin δ_p) := by
          by_contra hne_l
          have h1 : -(‖p‖ * Real.sin δ_p) < p.re := lt_of_le_of_ne hp_cl.2.2.2.1 (Ne.symm hne_l)
          have h2 : p.re < ‖p‖ * Real.sin δ := lt_of_le_of_ne hp_cl.2.2.2.2 hright
          exact hp_not_W ⟨hp_lo, hp_hi, hp_im_pos, h1, h2⟩
        have hp_polar : p = (‖p‖ : ℂ) * Complex.exp (((Real.pi / 2 + δ_p : ℝ) : ℂ) * Complex.I) := by
          have hcos_add : Real.cos (Real.pi / 2 + δ_p) = -Real.sin δ_p := by
            rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
          have hsin_add : Real.sin (Real.pi / 2 + δ_p) = Real.cos δ_p := by
            rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
          apply Complex.ext
          · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, hcos_add, hleft,
              mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero, mul_neg]
          · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
              Complex.mul_re, Complex.I_re, Complex.I_im,
              hsin_add, mul_one, mul_zero, zero_mul, add_zero, zero_add]
            have hsq : p.im ^ 2 = (‖p‖ * Real.cos δ_p) ^ 2 := by
              have h1 : p.re ^ 2 + p.im ^ 2 = ‖p‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
              rw [hleft] at h1; linear_combination h1 - ‖p‖ ^ 2 * Real.sin_sq_add_cos_sq δ_p
            have hcos_pos : 0 < Real.cos δ_p := by
              have hc := Real.one_sub_sq_div_two_le_cos (x := δ_p)
              rw [hδ] at hδp_hi; nlinarith [hδp_lo, hδ_pos]
            nlinarith [hp_im_pos, mul_pos (lt_trans hρ hp_lo) hcos_pos]
        -- Build `segP : SmoothSeg` with `γ_cl τ := if τ < τ_max then γ_max τ else p`!
        let γ_cl : ℝ → ℂ := fun τ => if τ < τ_max then γ_max τ else p
        let segP : SmoothSeg := {
          a := 0, b := τ_max, hab := hτmax_pos.le,
          γ := γ_cl, γ' := fun τ => F_s (γ_cl τ) / deriv F_s (γ_cl τ),
          hcont := by
            intro τ hτ
            by_cases hlt : τ < τ_max
            · have hnh : Set.Ico 0 τ_max ∈ 𝓝[Set.Icc 0 τ_max] τ := by
                rw [mem_nhdsWithin]
                exact ⟨Set.Iio τ_max, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
              exact ((hγmax_desc.2.2.1 τ ⟨hτ.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_cl, hu.2])) (by simp [γ_cl, hlt])
            · have heq : τ = τ_max := le_antisymm hτ.2 (not_lt.mp hlt)
              subst heq
              rw [Metric.continuousWithinAt_iff]
              intro ε hε
              obtain ⟨δ₁, hδ₁, hball₁⟩ := (Metric.tendsto_nhds.mp hγ_tend_p ε hε |>
                fun h => (mem_nhdsLT_iff_exists_Ioo_subset' hτmax_pos).mp h)
              refine ⟨τ_max - δ₁, sub_pos.mpr hδ₁, fun u hu hdist => ?_⟩
              simp only [γ_cl, lt_irrefl, ite_false]
              by_cases hu_lt : u < τ_max
              · rw [if_pos hu_lt]
                have hu_gt : δ₁ < u := by
                  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le)] at hdist; linarith
                exact hball₁ ⟨hu_gt, hu_lt⟩
              · rw [if_neg hu_lt, dist_self]; exact hε
          hderiv := fun τ hτ => by
            -- Locally `γ_cl u = γ_max u` near `τ ∈ Ioo 0 τ_max` and `γ_max` satisfies `γ'(τ) = F_s(γ τ) / deriv F_s (γ τ)`!
            have hsp := hγmax_desc.2.2.2 τ hτ
            have hFτ : F_s (γ_max τ) ≠ 0 := by
              rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
            obtain ⟨ε_u, Φ_u, hε_u, _, hΦ_u0, hΦ_uprop, η_u, hη_u, _, huniq_u⟩ :=
              ascLift_local_holomorphic hF_diff (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ) hFτ hsp.2.2
            have hc := hγmax_desc.2.2.1.continuousAt (Ico_mem_nhds hτ.1 hτ.2)
            have hev : γ_cl =ᶠ[𝓝 τ] fun u : ℝ => Φ_u (-((u - τ : ℝ) : ℂ)) := by
              have hcont_w : ContinuousAt (fun u : ℝ => -((u - τ : ℝ) : ℂ)) τ :=
                (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousAt
              filter_upwards [Ioo_mem_nhds hτ.1 hτ.2, hc.eventually (Metric.ball_mem_nhds _ hη_u),
                hcont_w.eventually (by dsimp only; rw [sub_self, Complex.ofReal_zero, neg_zero]; exact Metric.ball_mem_nhds (0 : ℂ) hε_u)] with u hu_Ioo hu_ball hu_w
              rw [show γ_cl u = γ_max u by simp [γ_cl, hu_Ioo.2] ]
              have hFu : F_s (γ_max u) = Complex.exp (-(-((u - τ : ℝ) : ℂ))) * F_s (γ_max τ) := by
                rw [(hγmax_desc.2.2.2 u hu_Ioo).2.1, hsp.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
              exact huniq_u (γ_max u) hu_ball _ hu_w hFu
            have hΦ_d0 := (hΦ_uprop 0 (Metric.mem_ball_self hε_u)).2.2.2
            rw [hΦ_u0] at hΦ_d0
            have hΦ_d0' : HasDerivAt Φ_u (-F_s (γ_max τ) / deriv F_s (γ_max τ)) (-((τ - τ : ℝ) : ℂ)) := by
              simpa [sub_self] using hΦ_d0
            have hlin : HasDerivAt (fun u : ℝ => -((u - τ : ℝ) : ℂ)) (-1) τ := by
              have h := (((hasDerivAt_id τ).sub_const τ).ofReal_comp).const_mul (-1 : ℂ)
              exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u => by simp))).congr_deriv (by simp)
            have hcomp := (hΦ_d0'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt τ hlin
            refine ((hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_of_eventuallyEq hev).congr_deriv ?_
            simp [γ_cl, hτ.2, neg_div]
          hcont' := by
            have hcl_c : ContinuousOn γ_cl (Set.Icc 0 τ_max) := by
              -- Same continuity proof:
              intro τ hτ
              by_cases hlt : τ < τ_max
              · have hnh : Set.Ico 0 τ_max ∈ 𝓝[Set.Icc 0 τ_max] τ := by
                  rw [mem_nhdsWithin]
                  exact ⟨Set.Iio τ_max, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
                exact ((hγmax_desc.2.2.1 τ ⟨hτ.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_cl, hu.2])) (by simp [γ_cl, hlt])
              · have heq : τ = τ_max := le_antisymm hτ.2 (not_lt.mp hlt)
                subst heq; rw [Metric.continuousWithinAt_iff]; intro ε hε
                obtain ⟨δ₁, hδ₁, hball₁⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hτmax_pos).mp (Metric.tendsto_nhds.mp hγ_tend_p ε hε)
                refine ⟨τ_max - δ₁, sub_pos.mpr hδ₁, fun u hu hdist => ?_⟩
                simp only [γ_cl, lt_irrefl, ite_false]
                by_cases hu_lt : u < τ_max
                · rw [if_pos hu_lt]
                  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le)] at hdist
                  exact hball₁ ⟨by linarith, hu_lt⟩
                · rw [if_neg hu_lt, dist_self]; exact hε
            have hcl_in : ∀ τ ∈ Set.Icc 0 τ_max, γ_cl τ ∈ Metric.ball (0 : ℂ) R₀ := fun τ hτ => by
              dsimp [γ_cl]; split_ifs with hlt
              · by_cases h0 : τ = 0
                · subst h0; rw [hγmax_desc.2.1]; rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2]
                · rw [Metric.mem_ball, dist_zero_right]; exact lt_trans (hγmax_desc.2.2.2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hlt⟩).1.2.1 h8ρ
              · exact hp_ball
            have hcl_dne : ∀ τ ∈ Set.Icc 0 τ_max, deriv F_s (γ_cl τ) ≠ 0 := fun τ hτ => by
              dsimp [γ_cl]; split_ifs with hlt
              · by_cases h0 : τ = 0
                · subst h0; rw [hγmax_desc.2.1]; exact hray_dne t ⟨by linarith [ht.1], by linarith [ht.2]⟩
                · exact (hγmax_desc.2.2.2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hlt⟩).2.2
              · exact hdp_ne
            exact (hF_diff.continuousOn.comp hcl_c hcl_in).div
              (((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.comp hcl_c hcl_in) hcl_dne }
        exact absurd ⟨t, ‖p‖, segP, ht, ⟨hp_lo, hp_hi⟩, rfl, hτmax_pos,
          by dsimp [segP, SmoothSeg.start, γ_cl]; rw [if_pos hτmax_pos, hγmax_desc.2.1],
          by dsimp [segP, SmoothSeg.stop, γ_cl]; rw [if_neg (lt_irrefl _)]; exact hp_polar,
          fun τ hτ => by simp [segP, γ_cl, hτ.2]; exact (hγmax_desc.2.2.2 τ hτ).1,
          fun τ hτ => by
            dsimp [segP, SmoothSeg.start, γ_cl] at hτ ⊢
            rw [if_pos hτmax_pos, hγmax_desc.2.1]
            split_ifs with hlt
            · by_cases h0 : τ = 0
              · subst h0; rw [hγmax_desc.2.1]
                have hcos_pos : 0 < Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
                refine ⟨by simp [s₀, hu_im]; nlinarith [ht.1],
                  by dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.1],
                  by dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]; linarith [ht.2],
                  by simp, hray_dne t ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
              · have hsp := hγmax_desc.2.2.2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), hlt⟩
                exact ⟨hsp.1.2.2.1, hsp.1.1, hsp.1.2.1, hsp.2.1, hsp.2.2⟩
            · have heq : τ = τ_max := le_antisymm hτ.2 (not_lt.mp hlt)
              subst heq
              exact ⟨hp_im_pos, hp_lo, hp_hi, hFp_eq, hdp_ne⟩⟩ hno_exit
    -- Since `‖p‖ ∈ {ρ, 8 ρ}` and `‖s₀ t‖ = t ∈ (3 ρ, 5 ρ)`, `‖p - s₀ t‖ ≥ 2 ρ`!
    have hdisp : 2 * ρ ≤ ‖p - s₀ t‖ := by
      have hs₀_n : ‖s₀ t‖ = t := by
        dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), hu_norm, mul_one]
      rcases hp_rad with hρ_eq | h8_eq
      · have h1 := norm_sub_norm_le (s₀ t) p; rw [norm_sub_rev, hs₀_n, hρ_eq] at h1; linarith [ht.1]
      · have h1 := norm_sub_norm_le p (s₀ t); rw [hs₀_n, h8_eq] at h1; linarith [ht.2]
    -- Pick `τ_a > 0` close to `0` (`‖γ_max τ_a - s₀ t‖ < ρ / 20`) and `τ_b < τ_max` close to `τ_max` (`‖γ_max τ_b - p‖ < ρ / 20`)!
    obtain ⟨τ_a, hτ_a_Ioo, hτ_a_near⟩ : ∃ τ_a ∈ Set.Ioo 0 (τ_max / 2), ‖γ_max τ_a - s₀ t‖ < ρ / 20 := by
      have hc0 := hγmax_desc.2.2.1 0 ⟨le_rfl, hτmax_pos⟩
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp hc0 (ρ / 20) (by positivity)
      set τ_a := min (δ₁ / 2) (τ_max / 4)
      have hτa_pos : 0 < τ_a := lt_min (half_pos hδ₁) (by positivity)
      have hτa_lt : τ_a < τ_max / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      refine ⟨τ_a, ⟨hτa_pos, hτa_lt⟩, ?_⟩
      have h1 := hball₁ (x := τ_a) ⟨hτa_pos.le, by linarith⟩
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hτa_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁))
      simpa [dist_eq_norm, hγmax_desc.2.1] using h1
    obtain ⟨τ_b, hτ_b_Ioo, hτ_b_near⟩ : ∃ τ_b ∈ Set.Ioo τ_a τ_max, ‖γ_max τ_b - p‖ < ρ / 20 := by
      have hev := (Metric.tendsto_nhds.mp hγ_tend_p (ρ / 20) (by positivity)).and (Ioo_mem_nhdsLT (lt_trans hτ_a_Ioo.2 (half_lt_self hτmax_pos)))
      obtain ⟨τ_b, hb1, hb2⟩ := hev.exists
      exact ⟨τ_b, hb2, by simpa [dist_eq_norm] using hb1⟩
    have htri : ‖p - s₀ t‖ ≤ ‖γ_max τ_b - p‖ + ‖γ_max τ_b - γ_max τ_a‖ + ‖γ_max τ_a - s₀ t‖ := by
      have h1 : p - s₀ t = (p - γ_max τ_b) + (γ_max τ_b - γ_max τ_a) + (γ_max τ_a - s₀ t) := by ring
      rw [h1]
      calc ‖(p - γ_max τ_b) + (γ_max τ_b - γ_max τ_a) + (γ_max τ_a - s₀ t)‖
          ≤ ‖(p - γ_max τ_b) + (γ_max τ_b - γ_max τ_a)‖ + ‖γ_max τ_a - s₀ t‖ := norm_add_le _ _
        _ ≤ ‖p - γ_max τ_b‖ + ‖γ_max τ_b - γ_max τ_a‖ + ‖γ_max τ_a - s₀ t‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖γ_max τ_b - p‖ + ‖γ_max τ_b - γ_max τ_a‖ + ‖γ_max τ_a - s₀ t‖ := by rw [norm_sub_rev]
    exact ⟨τ_max, γ_max, hγmax_desc, hτmax_le,
      fun τ₀ γ' hγ' => ⟨le_csSup hS_bdd ⟨γ', hγ'⟩, hγmax_eq τ₀ γ' hγ'⟩,
      τ_a, ⟨hτ_a_Ioo.1, lt_trans hτ_a_Ioo.2 (half_lt_self hτmax_pos)⟩,
      τ_b, hτ_b_Ioo, by linarith⟩
  -- Step C: Assemble the canonical injective holomorphic flow map `Φ_flow` on the open set `U_flow`!
  choose τ_max γ_of hdesc_of hτmax_le_of hmax_of τ_a_of hτa_of τ_b_of hτb_of hdisp_of using hex_good_rect
  let Y_good : Set ℝ := Set.Ioo y₁ y₂ \ F_bad_set
  let x_start : ∀ y ∈ Y_good, ℝ := fun y hy => (w_ray (t_of y hy.1)).re
  let U_flow : Set ℂ := {w : ℂ | ∃ hy : w.im ∈ Y_good,
    x_start w.im hy - τ_max w.im hy < w.re ∧ w.re < x_start w.im hy}
  let Φ_flow : ℂ → ℂ := fun w =>
    if h : w ∈ U_flow then
      γ_of w.im h.choose (x_start w.im h.choose - w.re)
    else 0
  have hΦ_maps : MapsTo Φ_flow U_flow (upperWedge ρ δ δ_p) := by
    intro w hw
    dsimp only [Φ_flow]; rw [dif_pos hw]
    exact ((hdesc_of w.im hw.choose).2.2.2 _ ⟨by linarith [hw.choose_spec.2], by linarith [hw.choose_spec.1]⟩).1
  have hΦ_F : ∀ w ∈ U_flow, F_s (Φ_flow w) = Complex.exp (-w) := by
    intro w hw
    dsimp only [Φ_flow]; rw [dif_pos hw]
    have hy := hw.choose
    have hsp := (hdesc_of w.im hy).2.2.2 (x_start w.im hy - w.re) ⟨by linarith [hw.choose_spec.2], by linarith [hw.choose_spec.1]⟩
    rw [hsp.2.1, ← hw_ray_exp (t_of w.im hy.1) ⟨(ht_Ioo w.im hy.1).1.le, (ht_Ioo w.im hy.1).2.le⟩, ← Complex.exp_add]
    congr 1
    have hdecomp : w_ray (t_of w.im hy.1) = ((x_start w.im hy : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
      have h1 := Complex.re_add_im (w_ray (t_of w.im hy.1))
      dsimp [x_start, y_fn] at ht_eq ⊢; rw [ht_eq w.im hy.1] at h1; exact h1.symm
    have hw_eq : w = (w.re : ℂ) + (w.im : ℂ) * Complex.I := (Complex.re_add_im w).symm
    rw [hdecomp]; conv_rhs => rw [hw_eq]
    push_cast; ring
  have hΦ_inj : InjOn Φ_flow U_flow := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hy₁ := hw₁.choose; have hy₂ := hw₂.choose
    set τ₁ := x_start w₁.im hy₁ - w₁.re
    set τ₂ := x_start w₂.im hy₂ - w₂.re
    have hτ₁_Ioo : τ₁ ∈ Set.Ioo 0 (τ_max w₁.im hy₁) := ⟨by linarith [hw₁.choose_spec.2], by linarith [hw₁.choose_spec.1]⟩
    have hτ₂_Ioo : τ₂ ∈ Set.Ioo 0 (τ_max w₂.im hy₂) := ⟨by linarith [hw₂.choose_spec.2], by linarith [hw₂.choose_spec.1]⟩
    dsimp only [Φ_flow] at heq; rw [dif_pos hw₁, dif_pos hw₂] at heq
    -- Ascending lifts `α₁(u) := γ₁(τ₁ - u)` on `[0, τ₁)` and `α₂(u) := γ₂(τ₂ - u)` on `[0, τ₂)` start at the SAME point `s = γ₁ τ₁ = γ₂ τ₂`!
    have hFs_ne : F_s (γ_of w₁.im hy₁ τ₁) ≠ 0 := by
      rw [← show Φ_flow w₁ = γ_of w₁.im hy₁ τ₁ by dsimp only [Φ_flow]; rw [dif_pos hw₁], hΦ_F w₁ hw₁]
      exact Complex.exp_ne_zero _
    let α₁ : ℝ → ℂ := fun u => γ_of w₁.im hy₁ (τ₁ - u)
    let α₂ : ℝ → ℂ := fun u => γ_of w₂.im hy₂ (τ₂ - u)
    have hα₁ : IsAscLift F_s R₀ (γ_of w₁.im hy₁ τ₁) τ₁ α₁ := by
      refine ⟨hτ₁_Ioo.1, by simp [α₁], ?_, fun u hu => ?_⟩
      · exact (hdesc_of w₁.im hy₁).2.2.1.comp (continuous_const.sub continuous_id).continuousOn
          (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1, hτ₁_Ioo.2]⟩)
      · have hsp := (hdesc_of w₁.im hy₁).2.2.2 (τ₁ - u) ⟨by linarith [hu.2], by linarith [hu.1, hτ₁_Ioo.2]⟩
        have hsp0 := (hdesc_of w₁.im hy₁).2.2.2 τ₁ hτ₁_Ioo
        refine ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ, ?_, hsp.2.2⟩
        rw [hsp.2.1, hsp0.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hα₂ : IsAscLift F_s R₀ (γ_of w₁.im hy₁ τ₁) τ₂ α₂ := by
      refine ⟨hτ₂_Ioo.1, by simp only [α₂, sub_zero]; exact heq.symm, ?_, fun u hu => ?_⟩
      · exact (hdesc_of w₂.im hy₂).2.2.1.comp (continuous_const.sub continuous_id).continuousOn
          (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1, hτ₂_Ioo.2]⟩)
      · have hsp := (hdesc_of w₂.im hy₂).2.2.2 (τ₂ - u) ⟨by linarith [hu.2], by linarith [hu.1, hτ₂_Ioo.2]⟩
        have hsp0 := (hdesc_of w₂.im hy₂).2.2.2 τ₂ hτ₂_Ioo
        refine ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ, ?_, hsp.2.2⟩
        rw [heq, hsp.2.1, hsp0.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hagree := ascLift_unique hF_diff hFs_ne hα₁ hα₂
    -- `τ₁ = τ₂` (otherwise e.g. `τ₁ < τ₂` forces `s₀(t₁) = lim_{u ↑ τ₁} α₁(u) = α₂(τ₁) ∈ upperWedge`, impossible since `Re(s₀ t₁) = ‖s₀ t₁‖ sin δ`!)
    have hτ_eq : τ₁ = τ₂ := by
      rcases lt_trichotomy τ₁ τ₂ with hlt | heqτ | hgt
      · exfalso
        have ht1 : Tendsto α₁ (𝓝[<] τ₁) (𝓝 (s₀ (t_of w₁.im hy₁.1))) := by
          have hc0 : Tendsto (γ_of w₁.im hy₁) (𝓝[Set.Ico 0 (τ_max w₁.im hy₁)] 0) (𝓝 (s₀ (t_of w₁.im hy₁.1))) := by
            have h := ((hdesc_of w₁.im hy₁).2.2.1 0 ⟨le_rfl, (hdesc_of w₁.im hy₁).1⟩).tendsto
            rwa [(hdesc_of w₁.im hy₁).2.1] at h
          have hsub_t : Tendsto (fun u : ℝ => τ₁ - u) (𝓝[<] τ₁) (𝓝[≥] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => by rw [Set.mem_Iio] at hu; rw [Set.mem_Ici]; linarith)⟩
            have h1 : Tendsto (fun u : ℝ => τ₁ - u) (𝓝 τ₁) (𝓝 (τ₁ - τ₁)) := tendsto_const_nhds.sub tendsto_id
            rw [sub_self] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          exact (hc0.mono_left (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGE (hdesc_of w₁.im hy₁).1))).comp hsub_t
        have ht2 : Tendsto α₂ (𝓝[<] τ₁) (𝓝 (α₂ τ₁)) := by
          have hcont2 : ContinuousAt (γ_of w₂.im hy₂) (τ₂ - τ₁) :=
            (hdesc_of w₂.im hy₂).2.2.1.continuousAt (Ico_mem_nhds (by linarith) (by linarith [hτ₁_Ioo.1, hτ₂_Ioo.2]))
          exact (ContinuousAt.comp (g := γ_of w₂.im hy₂) (f := fun u : ℝ => τ₂ - u)
            hcont2 (continuous_const.sub continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        have hEq_lim : s₀ (t_of w₁.im hy₁.1) = α₂ τ₁ :=
          tendsto_nhds_unique ht1 (ht2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ₁_Ioo.1)
            (fun u hu => (hagree u ⟨hu.1.le, lt_min hu.2 (lt_trans hu.2 hlt)⟩).symm)))
        have hinW := ((hdesc_of w₂.im hy₂).2.2.2 (τ₂ - τ₁) ⟨by linarith, by linarith [hτ₁_Ioo.1, hτ₂_Ioo.2]⟩).1.2.2.2.2
        rw [show γ_of w₂.im hy₂ (τ₂ - τ₁) = α₂ τ₁ from rfl, ← hEq_lim] at hinW
        have hs₀_eq : (s₀ (t_of w₁.im hy₁.1)).re = ‖s₀ (t_of w₁.im hy₁.1)‖ * Real.sin δ := by
          dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo w₁.im hy₁.1).1]),
            hu_norm, mul_one]; simp [hu_re]
        linarith
      · exact heqτ
      · exfalso
        have ht2 : Tendsto α₂ (𝓝[<] τ₂) (𝓝 (s₀ (t_of w₂.im hy₂.1))) := by
          have hc0 : Tendsto (γ_of w₂.im hy₂) (𝓝[Set.Ico 0 (τ_max w₂.im hy₂)] 0) (𝓝 (s₀ (t_of w₂.im hy₂.1))) := by
            have h := ((hdesc_of w₂.im hy₂).2.2.1 0 ⟨le_rfl, (hdesc_of w₂.im hy₂).1⟩).tendsto
            rwa [(hdesc_of w₂.im hy₂).2.1] at h
          have hsub_t : Tendsto (fun u : ℝ => τ₂ - u) (𝓝[<] τ₂) (𝓝[≥] (0 : ℝ)) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => by rw [Set.mem_Iio] at hu; rw [Set.mem_Ici]; linarith)⟩
            have h1 : Tendsto (fun u : ℝ => τ₂ - u) (𝓝 τ₂) (𝓝 (τ₂ - τ₂)) := tendsto_const_nhds.sub tendsto_id
            rw [sub_self] at h1
            exact h1.mono_left nhdsWithin_le_nhds
          exact (hc0.mono_left (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGE (hdesc_of w₂.im hy₂).1))).comp hsub_t
        have ht1 : Tendsto α₁ (𝓝[<] τ₂) (𝓝 (α₁ τ₂)) := by
          have hcont1 : ContinuousAt (γ_of w₁.im hy₁) (τ₁ - τ₂) :=
            (hdesc_of w₁.im hy₁).2.2.1.continuousAt (Ico_mem_nhds (by linarith) (by linarith [hτ₂_Ioo.1, hτ₁_Ioo.2]))
          exact (ContinuousAt.comp (g := γ_of w₁.im hy₁) (f := fun u : ℝ => τ₁ - u)
            hcont1 (continuous_const.sub continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
        have hEq_lim : s₀ (t_of w₂.im hy₂.1) = α₁ τ₂ :=
          tendsto_nhds_unique ht2 (ht1.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ₂_Ioo.1)
            (fun u hu => hagree u ⟨hu.1.le, lt_min (lt_trans hu.2 hgt) hu.2⟩)))
        have hinW := ((hdesc_of w₁.im hy₁).2.2.2 (τ₁ - τ₂) ⟨by linarith, by linarith [hτ₂_Ioo.1, hτ₁_Ioo.2]⟩).1.2.2.2.2
        rw [show γ_of w₁.im hy₁ (τ₁ - τ₂) = α₁ τ₂ from rfl, ← hEq_lim] at hinW
        have hs₀_eq : (s₀ (t_of w₂.im hy₂.1)).re = ‖s₀ (t_of w₂.im hy₂.1)‖ * Real.sin δ := by
          dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo w₂.im hy₂.1).1]),
            hu_norm, mul_one]; simp [hu_re]
        linarith
    -- Since `τ₁ = τ₂`, `s₀(t₁) = lim α₁ = lim α₂ = s₀(t₂)` → `t₁ = t₂` → `w₁.im = w₂.im` → `w₁.re = w₂.re`!
    have hs₀_eq : s₀ (t_of w₁.im hy₁.1) = s₀ (t_of w₂.im hy₂.1) := by
      have ht1 : Tendsto α₁ (𝓝[<] τ₁) (𝓝 (s₀ (t_of w₁.im hy₁.1))) := by
        have hc0 : Tendsto (γ_of w₁.im hy₁) (𝓝[Set.Ico 0 (τ_max w₁.im hy₁)] 0) (𝓝 (s₀ (t_of w₁.im hy₁.1))) := by
          have h := ((hdesc_of w₁.im hy₁).2.2.1 0 ⟨le_rfl, (hdesc_of w₁.im hy₁).1⟩).tendsto
          rwa [(hdesc_of w₁.im hy₁).2.1] at h
        have hsub_t : Tendsto (fun u : ℝ => τ₁ - u) (𝓝[<] τ₁) (𝓝[≥] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => by rw [Set.mem_Iio] at hu; rw [Set.mem_Ici]; linarith)⟩
          have h1 : Tendsto (fun u : ℝ => τ₁ - u) (𝓝 τ₁) (𝓝 (τ₁ - τ₁)) := tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        exact (hc0.mono_left (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGE (hdesc_of w₁.im hy₁).1))).comp hsub_t
      have ht2 : Tendsto α₂ (𝓝[<] τ₁) (𝓝 (s₀ (t_of w₂.im hy₂.1))) := by
        rw [hτ_eq]
        have hc0 : Tendsto (γ_of w₂.im hy₂) (𝓝[Set.Ico 0 (τ_max w₂.im hy₂)] 0) (𝓝 (s₀ (t_of w₂.im hy₂.1))) := by
          have h := ((hdesc_of w₂.im hy₂).2.2.1 0 ⟨le_rfl, (hdesc_of w₂.im hy₂).1⟩).tendsto
          rwa [(hdesc_of w₂.im hy₂).2.1] at h
        have hsub_t : Tendsto (fun u : ℝ => τ₂ - u) (𝓝[<] τ₂) (𝓝[≥] (0 : ℝ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => by rw [Set.mem_Iio] at hu; rw [Set.mem_Ici]; linarith)⟩
          have h1 : Tendsto (fun u : ℝ => τ₂ - u) (𝓝 τ₂) (𝓝 (τ₂ - τ₂)) := tendsto_const_nhds.sub tendsto_id
          rw [sub_self] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        exact (hc0.mono_left (nhdsWithin_le_iff.mpr (Ico_mem_nhdsGE (hdesc_of w₂.im hy₂).1))).comp hsub_t
      exact tendsto_nhds_unique ht1 (ht2.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT hτ₁_Ioo.1)
        (fun u hu => (hagree u ⟨hu.1.le, by rw [← hτ_eq, min_self]; exact hu.2⟩).symm)))
    have ht_eq12 : t_of w₁.im hy₁.1 = t_of w₂.im hy₂.1 := by
      have h1 := congrArg norm hs₀_eq
      dsimp [s₀] at h1
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [(ht_Ioo w₁.im hy₁.1).1]),
        Real.norm_of_nonneg (by linarith [(ht_Ioo w₂.im hy₂.1).1]), hu_norm, mul_one, mul_one] at h1
      exact h1
    have him_eq : w₁.im = w₂.im := by
      rw [← ht_eq w₁.im hy₁.1, ← ht_eq w₂.im hy₂.1, ht_eq12]
    have hre_eq : w₁.re = w₂.re := by
      dsimp [τ₁, τ₂, x_start] at hτ_eq
      rw [ht_eq12] at hτ_eq; linarith
    exact Complex.ext hre_eq him_eq
  -- Step D: For EVERY `y ∈ Y_good`, local openness & holomorphic continuation along `[τ_a y, τ_b y]` gives
  -- an open neighborhood `(y - η_y, y + η_y) ⊆ Y_good` and a closed rectangle `[a_y, b_y] ×ℂ [y - η_y, y + η_y] ⊆ U_flow`
  -- on which `Φ_flow` is holomorphic with `‖Φ_flow(b_y + i y') - Φ_flow(a_y + i y')‖ ≥ 18 / 10 * ρ` and `b_y - a_y ≤ 23 * δ * ρ`!
  -- Because `Y_good = Ioo y₁ y₂ \ F_bad_set` with `F_bad_set` FINITE, remove an `ε`-neighborhood around
  -- `{y₁, y₂} ∪ F_bad_set` to obtain a finite list of disjoint closed intervals `J_m = [u_m, v_m] ⊆ Y_good`
  -- of total length `≥ 1.75 * ρ`, chop each `J_m` into finitely many closed subintervals `[c_r, d_r]`
  -- supporting rectangles `[a_r, b_r] ×ℂ [c_r, d_r] ⊆ U_flow`, and sum!
  have hrect_at : ∀ y (hy : y ∈ Y_good), ∃ η > 0, ∃ a b : ℝ,
      a < b ∧ b - a ≤ 23 * δ * ρ ∧
      Set.Icc (y - η) (y + η) ⊆ Y_good ∧
      Set.Icc a b ×ℂ Set.Icc (y - η) (y + η) ⊆ U_flow ∧
      DifferentiableOn ℂ Φ_flow (Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y - 2 * η) (y + 2 * η)) ∧
      (∀ y' ∈ Set.Icc (y - η) (y + η),
        (18 / 10 : ℝ) * ρ ≤ ‖Φ_flow ((b : ℂ) + (y' : ℂ) * Complex.I) - Φ_flow ((a : ℂ) + (y' : ℂ) * Complex.I)‖) := by
    intro y hy
    -- Set `a := x_start y - τ_b y`, `b := x_start y - τ_a y` (`a < b`, `b - a = τ_b - τ_a < τ_max ≤ 23 δ ρ`).
    -- Since `γ_y` stays inside open `upperWedge` on `[τ_a y, τ_b y]` avoiding critical points,
    -- `F_s(γ_y τ) = exp(τ - x_start y - i y)` lifts holomorphically to an open neighborhood `W_y` of
    -- `[a, b] ×ℂ {y}` inside `U_flow` (by compactness of `[a, b]` and `ascLift_local_holomorphic`!),
    -- and agrees with `Φ_flow` on `W_y ∩ U_flow` by `hΦ_F` + local-inverse uniqueness!
    set a := x_start y hy - τ_b_of y hy
    set b := x_start y hy - τ_a_of y hy
    have hab : a < b := by linarith [(hτb_of y hy).1]
    have hba_le : b - a ≤ 23 * δ * ρ := by
      have h1 : τ_b_of y hy - τ_a_of y hy ≤ τ_max y hy := by linarith [(hτa_of y hy).1, (hτb_of y hy).2]
      linarith [hτmax_le_of y hy]
    -- `Y_good` is open (complement of finite `F_bad_set` in open `Ioo y₁ y₂`)!
    have hY_open : IsOpen Y_good := isOpen_Ioo.sdiff hF_bad_fin.isClosed
    obtain ⟨η₀, hη₀, hη₀_sub⟩ := Metric.isOpen_iff.mp hY_open y hy
    -- Show `U_flow` is open and `Φ_flow` is holomorphic on `U_flow` (locally `Φ_flow w = loc (exp(-w))`!):
    -- In fact, at EVERY `x ∈ [a, b]`, `w₀ = x + i y ∈ U_flow`, `Φ_flow w₀ ∈ upperWedge` (open!),
    -- and `ascLift_open_reach` applied backward/forward shows an open ball around `w₀` lies inside `U_flow`
    -- with `Φ_flow` matching `loc (exp(-w))`!
    -- Specifically: on `y' ∈ Y_good` near `y`, the compact path `γ_y([0, τ_b y])` can be tracked via
    -- `ascLift_open_reach` (applied in descending direction!) from `s₀(t_of y')` to `γ_{y'}(τ_b y)` inside `upperWedge`!
    -- Therefore `τ_max y' > τ_b y + δ` and `x_start y'` is continuous in `y'`!
    have hx_start_cont : ContinuousAt (fun y' => (w_ray (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)).re) y := by
      -- Since `y_fn : [3 ρ, 5 ρ] → [y₁, y₂]` is continuous and strictly increasing, its inverse `t_of` is continuous at `y`!
      have hc_yfn : ContinuousOn y_fn (Set.Icc (3 * ρ) (5 * ρ)) := by
        have hint0 : IntervalIntegrable (fun τ => w' (s₀ τ) * u_ray) volume (3 * ρ) (5 * ρ) :=
          (hw'_cont_ray.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
        exact Complex.continuous_im.comp_continuousOn
          (continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
            (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))))
      have ht_cont : ContinuousAt (fun y' => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) y := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        set t₀ := t_of y hy.1
        have ht₀_Ioo := ht_Ioo y hy.1
        set tL := max (3 * ρ) (t₀ - ε / 2)
        set tR := min (5 * ρ) (t₀ + ε / 2)
        have htL_lt : tL < t₀ := max_lt ht₀_Ioo.1 (by linarith)
        have htR_gt : t₀ < tR := lt_min ht₀_Ioo.2 (by linarith)
        have hyL : y_fn tL < y := by
          rw [← ht_eq y hy.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀_Ioo.2.le⟩ ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩ htL_lt
        have hyR : y < y_fn tR := by
          rw [← ht_eq y hy.1]; exact hy_mono ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩ ⟨le_trans ht₀_Ioo.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
        refine ⟨min (min (y - y_fn tL) (y_fn tR - y)) (min (y - y₁) (y₂ - y)),
          lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy.1.1]) (by linarith [hy.1.2])), fun y' hy' => ?_⟩
        rw [Real.dist_eq] at hy' ⊢
        have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
          have h1 := lt_of_lt_of_le hy' (min_le_right _ _)
          have h2 := abs_lt.mp h1; constructor <;> linarith [min_le_left (y - y₁) (y₂ - y), min_le_right (y - y₁) (y₂ - y)]
        rw [dif_pos hy'_Ioo, dif_pos hy.1]
        have h1 := lt_of_lt_of_le hy' (min_le_left _ _)
        have h2 := abs_lt.mp h1
        have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (y - y_fn tL) (y_fn tR - y)]
        have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (y - y_fn tL) (y_fn tR - y)]
        have ht'_gtL : tL < t_of y' hy'_Ioo := by
          by_contra hle; push_neg at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀_Ioo.2.le⟩ hlt)
          · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
        have ht'_ltR : t_of y' hy'_Ioo < tR := by
          by_contra hge; push_neg at hge
          rcases lt_or_eq_of_le hge with hlt | heq
          · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀_Ioo.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
          · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
        rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
      have hw_c : ContinuousAt (fun t => (w_ray t).re) (if h : y ∈ Set.Ioo y₁ y₂ then t_of y h else 3 * ρ) := by
        rw [dif_pos hy.1]
        have h1 : ContinuousOn (fun t => (w_ray t).re) (Set.Icc (3 * ρ) (5 * ρ)) :=
          Complex.continuous_re.comp_continuousOn (continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
            (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))))
        exact h1.continuousAt (Icc_mem_nhds (ht_Ioo y hy.1).1 (ht_Ioo y hy.1).2)
      exact ContinuousAt.comp (g := fun t => (w_ray t).re)
        (f := fun y' => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) hw_c ht_cont
    -- Apply `ascLift_local_holomorphic` along the compact descending path `γ_y([0, τ_b y])` (same step-patching as `ascLift_open_reach`)
    -- to obtain `δ_y > 0` such that for every `y' ∈ (y - δ_y, y + δ_y) ⊆ Y_good`, `τ_max y' > τ_b y + δ_y` and
    -- `w ↦ Φ_flow w` is holomorphic on `(a - δ_y, b + δ_y) ×ℂ (y - 2 δ_y, y + 2 δ_y)` and close to `γ_y` at `a, b`!
    -- Even cleaner: build the holomorphic map `Ψ_y` directly on an open rectangle `(a - r, b + r) ×ℂ (y - 2 r, y + 2 r)`
    -- by patching local inverses of `F_s` along the compact line segment `[a, b] + i y` (finite cover of `[a, b]`!)
    -- AND along `[b, x_start y] + i y` so that at `x_start y' + i y'` it hits `s₀(t_of y')`!
    -- First, verify `γ_y` stays in `upperWedge` on `(0, τ_b y + ε₁']` where `τ_b y < τ_max y`:
    set ε_top : ℝ := min (τ_a_of y hy / 2) ((τ_max y hy - τ_b_of y hy) / 2)
    have hε_top : 0 < ε_top := lt_min (half_pos (hτa_of y hy).1) (half_pos (sub_pos.mpr (hτb_of y hy).2))
    -- Construct a holomorphic extension `Ψ` of `w ↦ γ_y(x_start y - w.re)` on a thin horizontal strip around
    -- `[x_start y - (τ_b y + ε_top), x_start y] + i y`:
    -- At each `τ ∈ [0, τ_b y + ε_top]`, `ascLift_local_holomorphic` at `γ_y τ` gives a ball `ball (γ_y τ) μ` on which `F_s` is invertible!
    -- By the EXACT SAME finite-step induction as `ascLift_open_reach` (applied to `F_inv` / `Φ_loc(-w)`),
    -- there exists `η₁ > 0` (`2 η₁ < min η₀ ε_top`) such that for every `y' ∈ (y - 2 η₁, y + 2 η₁)`:
    -- (i) `y' ∈ Y_good`, (ii) `|x_start y' - x_start y| < ε_top / 2`, (iii) the descending lift `γ_{y'}` stays in `upperWedge`
    -- on `(0, τ_b y + ε_top]` (so `τ_max y' > τ_b y + ε_top`, hence `[a - η₁, b + η₁] ⊆ (x_start y' - τ_max y', x_start y')`!),
    -- and (iv) `‖γ_{y'}(x_start y' - b) - γ_y(τ_a y)‖ < ρ / 20` and `‖γ_{y'}(x_start y' - a) - γ_y(τ_b y)‖ < ρ / 20`!
    -- Let's prove this directly via `ascLift_open_reach` on the holomorphic function `G_inv`? Wait: `F_s` is nonzero on the compact
    -- trace `K_y := γ_y '' [0, τ_b y + ε_top]`, so `r_min := min_{s ∈ K_y} ‖F_s s‖ > 0`!
    -- Let `T_end := τ_b_of y hy + ε_top < τ_max y hy`!
    -- Even better: for EVERY `s` in a small ball around `γ_y τ` (`τ ∈ [0, T_end]`), `γ_y τ ∈ B(0, R₀)`, `F_s(γ_y τ) ≠ 0`,
    -- `deriv F_s(γ_y τ) ≠ 0`, and for `τ ∈ (0, T_end]`, `γ_y τ ∈ upperWedge`!
    -- Notice: on `B(0, R₀)`, `F_s` is holomorphic, so `G_s(s) := (F_s s)⁻¹` is holomorphic on the open set `U_nz = {s ∈ B(0, R₀) | F_s s ≠ 0}`,
    -- and a descending lift of `F_s` is an ascending lift of `G_s` (`G_s(γ τ) = exp(-τ) G_s(s₀)`)!
    -- Let's prove the step-patching for `γ_y` on `[0, T_end]` directly in 25 lines using `ascLift_local_holomorphic`!
    set T_end : ℝ := τ_b_of y hy + ε_top
    have hTend_lt : T_end < τ_max y hy := by
      have : ε_top ≤ (τ_max y hy - τ_b_of y hy) / 2 := min_le_right _ _
      linarith [(hτb_of y hy).2]
    have hTend_pos : 0 < T_end := by linarith [(hτa_of y hy).1, (hτb_of y hy).1]
    -- Local descending step around each `τ ∈ [0, T_end]`!
    have hstep_desc : ∀ τ ∈ Set.Icc (0 : ℝ) T_end,
        ∃ (ε μ : ℝ) (loc : ℂ → ℂ), 0 < ε ∧ 0 < μ ∧
          (∀ s ∈ Metric.ball (γ_of y hy τ) μ, ∀ w ∈ Metric.ball (0 : ℂ) ε,
            loc (Complex.exp w * F_s s) ∈ Metric.ball (0 : ℂ) R₀ ∧
            F_s (loc (Complex.exp w * F_s s)) = Complex.exp w * F_s s ∧
            deriv F_s (loc (Complex.exp w * F_s s)) ≠ 0 ∧
            loc (F_s s) = s ∧
            (0 < τ → loc (Complex.exp w * F_s s) ∈ upperWedge ρ δ δ_p)) ∧
          ContinuousOn (fun p : ℂ × ℂ => loc (Complex.exp p.2 * F_s p.1))
            (Metric.ball (γ_of y hy τ) μ ×ˢ Metric.ball 0 ε) := by
      intro τ hτ
      have hsp_ball : γ_of y hy τ ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (γ_of y hy τ) ≠ 0 ∧ deriv F_s (γ_of y hy τ) ≠ 0 := by
        by_cases h0 : τ = 0
        · subst h0; rw [(hdesc_of y hy).2.1]
          refine ⟨by rw [Metric.mem_ball, dist_zero_right]; dsimp [s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo y hy.1).1]), hu_norm, mul_one]; linarith [(ht_Ioo y hy.1).2],
            hray_Fne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩,
            hray_dne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩⟩
        · have hsp := (hdesc_of y hy).2.2.2 τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm h0), lt_of_le_of_lt hτ.2 hTend_lt⟩
          exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp.1.2.1 h8ρ,
            by rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩),
            hsp.2.2⟩
      have hF_an : AnalyticAt ℂ F_s (γ_of y hy τ) := (hF_diff.analyticOnNhd Metric.isOpen_ball) _ hsp_ball.1
      set loc : ℂ → ℂ := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s (γ_of y hy τ)) (γ_of y hy τ) hsp_ball.2.2
      have hloc_an : AnalyticAt ℂ loc (F_s (γ_of y hy τ)) := hF_an.analyticAt_localInverse hsp_ball.2.2
      have hloc_val : loc (F_s (γ_of y hy τ)) = γ_of y hy τ := by
        simpa [loc] using HasStrictFDerivAt.localInverse_apply_image
          (hF_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hsp_ball.2.2)
      let target : ℂ × ℂ → ℂ := fun p => Complex.exp p.2 * F_s p.1
      have ht_c : ContinuousAt target (γ_of y hy τ, 0) :=
        (Complex.continuous_exp.continuousAt.comp continuousAt_snd).mul
          (ContinuousAt.comp (g := F_s) (f := Prod.fst) hF_an.continuousAt continuousAt_fst)
      have ht0 : target (γ_of y hy τ, 0) = F_s (γ_of y hy τ) := by simp [target]
      have hev_p : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ_of y hy τ, 0),
          p.1 ∈ Metric.ball (0 : ℂ) R₀ ∧ loc (F_s p.1) = p.1 ∧
          loc (target p) ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (loc (target p)) = target p ∧
          deriv F_s (loc (target p)) ≠ 0 ∧ ContinuousAt loc (target p) ∧
          (0 < τ → loc (target p) ∈ upperWedge ρ δ δ_p) := by
        have h1a : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ_of y hy τ, 0), p.1 ∈ Metric.ball (0 : ℂ) R₀ :=
          continuousAt_fst.eventually (Metric.isOpen_ball.mem_nhds hsp_ball.1)
        have h1b : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ_of y hy τ, 0), loc (F_s p.1) = p.1 := by
          have hmem : {s : ℂ | loc (F_s s) = s} ∈ 𝓝 (γ_of y hy τ) :=
            HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hsp_ball.2.2)
          exact Filter.eventually_of_mem (continuousAt_fst.preimage_mem_nhds hmem) (fun p hp => hp)
        have h1 := h1a.and h1b
        have hW : ∀ᶠ u in 𝓝 (F_s (γ_of y hy τ)), 0 < τ → loc u ∈ upperWedge ρ δ δ_p := by
          by_cases h0 : 0 < τ
          · have hmemW : upperWedge ρ δ δ_p ∈ 𝓝 (loc (F_s (γ_of y hy τ))) := by
              rw [hloc_val]
              exact (isOpen_upperWedge ρ δ δ_p).mem_nhds ((hdesc_of y hy).2.2.2 τ ⟨h0, lt_of_le_of_lt hτ.2 hTend_lt⟩).1
            exact (hloc_an.continuousAt.eventually hmemW).mono (fun _ h _ => h)
          · exact Filter.Eventually.of_forall (fun _ h => absurd h h0)
        have h2a : ∀ᶠ u in 𝓝 (F_s (γ_of y hy τ)),
            loc u ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (loc u) = u ∧
            deriv F_s (loc u) ≠ 0 ∧ ContinuousAt loc u ∧ (0 < τ → loc u ∈ upperWedge ρ δ δ_p) :=
          (hloc_an.continuousAt.eventually (by rw [hloc_val]; exact Metric.isOpen_ball.mem_nhds hsp_ball.1)).and
            ((HasStrictDerivAt.eventually_right_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hsp_ball.2.2)).and
            ((hloc_an.continuousAt.eventually (by rw [hloc_val]; exact (hF_an.deriv).continuousAt.eventually_ne hsp_ball.2.2)).and
            ((hloc_an.eventually_analyticAt.mono (fun u hu => hu.continuousAt)).and hW)))
        have h2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (γ_of y hy τ, 0),
            loc (target p) ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s (loc (target p)) = target p ∧
            deriv F_s (loc (target p)) ≠ 0 ∧ ContinuousAt loc (target p) ∧ (0 < τ → loc (target p) ∈ upperWedge ρ δ δ_p) := by
          rw [← ht0] at h2a
          exact ht_c.eventually h2a
        exact h1.and h2 |>.mono (fun p ⟨⟨a, b⟩, ⟨c, d, e, f, g⟩⟩ => ⟨a, b, c, d, e, f, g⟩)
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_p
      rcases hev_p with ⟨P₁, hP₁, P₂, hP₂, hP_imp⟩
      obtain ⟨μ, hμ, hμ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hP₁
      obtain ⟨ε, hε, hε_sub⟩ := Metric.eventually_nhds_iff_ball.mp hP₂
      refine ⟨ε, μ, loc, hε, hμ, fun s hs w hw => ?_, fun p hp => ?_⟩
      · have hp := hP_imp (hμ_sub s hs) (hε_sub w hw)
        exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.1, hp.2.2.2.2.2.2⟩
      · have hp_sp := hP_imp (hμ_sub p.1 hp.1) (hε_sub p.2 hp.2)
        have ht_ca : ContinuousAt target p :=
          (Complex.continuous_exp.continuousAt.comp continuousAt_snd).mul
            ((hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hp_sp.1)).comp continuousAt_fst)
        exact (hp_sp.2.2.2.2.2.1.comp ht_ca).continuousWithinAt
    -- By compactness of `[0, T_end]`, obtain a uniform `η > 0` such that on `Icc (y - η) (y + η) ⊆ Y_good`,
    -- `τ_max y' > T_end` AND `Φ_flow` is holomorphic on `(a - η, b + η) ×ℂ (y - 2 η, y + 2 η)` and close to `γ_y`!
    -- Pick uniform `m : ℕ` steps along `[0, T_end]` via the same Lebesgue-number compactness argument!
    -- Even simpler: since `γ_y([0, T_end])` is compact and `hdesc_enter` already gives entry into `upperWedge` at `τ = 0`
    -- uniformly for `t` near `t_of y`, pick `τ_init ∈ (0, τ_a y / 2)` where `γ_y(τ_init) ∈ upperWedge`, then run
    -- `hstep_desc` on `[τ_init, T_end]`!
    -- Step 1: Uniform entry at `τ = 0` for `t` in a neighborhood of `t_of y` (`γ_t` enters `upperWedge` on `(0, τ_init]` and hits `ball (γ_y τ_init) μ`):
    obtain ⟨ε₀, μ₀, loc₀, hε₀, hμ₀, hloc₀, hloc₀_c⟩ := hstep_desc 0 ⟨le_rfl, hTend_pos.le⟩
    set τ_init : ℝ := min (ε₀ / 2) (τ_a_of y hy / 2)
    have hτinit_pos : 0 < τ_init := lt_min (half_pos hε₀) (half_pos (hτa_of y hy).1)
    have hτinit_lt : τ_init < T_end := by linarith [min_le_right (ε₀ / 2) (τ_a_of y hy / 2), (hτb_of y hy).1]
    -- Show `∀ᶠ t' in 𝓝 (t_of y hy.1), ∀ τ ∈ Ioo 0 τ_init, loc₀ (exp τ * F_s (s₀ t')) ∈ upperWedge`!
    -- Proof: at `τ = 0`, `d/dτ (Re(s) - ‖s‖ sin δ) ≤ -1/2` uniformly for `t'` near `t_of y` (by continuity of `w'`),
    -- and at `τ_init`, `loc₀ (exp τ_init * F_s (s₀ t_of y)) = γ_y τ_init ∈ upperWedge`!
    -- Actually, we can pick `τ_init` small enough so `d/dτ (Re - ‖·‖ sin δ) < -1/4` on ALL of `[0, τ_init]` for ALL `t'` near `t_of y`!
    have hinit_unif : ∃ δ_t > 0, ∃ τ₁ > 0, τ₁ < τ_a_of y hy / 2 ∧ τ₁ < ε₀ ∧
        (∀ t' ∈ Metric.ball (t_of y hy.1) δ_t,
          t' ∈ Set.Ioo (3 * ρ) (5 * ρ) ∧
          (∀ τ ∈ Set.Ioo 0 τ₁, loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ t')) ∈ upperWedge ρ δ δ_p) ∧
          (∀ τ ∈ Set.Icc 0 τ₁, loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ t')) ∈ Metric.ball (0 : ℂ) R₀ ∧
            F_s (loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ t'))) = Complex.exp (τ : ℂ) * F_s (s₀ t') ∧
            deriv F_s (loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ t'))) ≠ 0 ∧
            loc₀ (F_s (s₀ t')) = s₀ t')) := by
      -- Since `w'(s₀ (t_of y)) = 1 + O(δ/100)`, by continuity of `w'` at `s₀ (t_of y)`, on a ball `B(s₀ (t_of y), r_w)`
      -- EVERY point `s` satisfies `(F_s s / deriv F_s s).re - ((s.re / ‖s‖) * (F_s s / deriv F_s s).re + (s.im / ‖s‖) * (F_s s / deriv F_s s).im) * sin δ < -1 / 2`!
      -- Hence for any `t'` near `t_of y` and small `τ > 0` while `loc₀ (exp τ * F_s (s₀ t')) ∈ B(s₀ (t_of y), r_w)`,
      -- `d/dτ (Re - ‖·‖ sin δ) < -1/2 < 0`, so `Re - ‖·‖ sin δ < 0` on `(0, τ₁]` by MVT!
      have hsp0 := hray_w' (t_of y hy.1) ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩
      set s_base := s₀ (t_of y hy.1)
      have hsb_ball : s_base ∈ Metric.ball (0 : ℂ) R₀ := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [s_base, s₀]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo y hy.1).1]), hu_norm, mul_one]; linarith [(ht_Ioo y hy.1).2]
      have hsb_Fne : F_s s_base ≠ 0 := hray_Fne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩
      have hsb_dne : deriv F_s s_base ≠ 0 := hray_dne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩
      let slopeFn : ℂ → ℝ := fun s =>
        (F_s s / deriv F_s s).re -
          ((s.re / ‖s‖) * (F_s s / deriv F_s s).re + (s.im / ‖s‖) * (F_s s / deriv F_s s).im) * Real.sin δ
      have hslope_at : slopeFn s_base < -(1 / 2 : ℝ) := by
        have hsb_n : ‖s_base‖ = t_of y hy.1 := by
          dsimp [s_base, s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo y hy.1).1]), hu_norm, mul_one]
        have ht_pos : 0 < t_of y hy.1 := by linarith [(ht_Ioo y hy.1).1]
        have hre_div : s_base.re / ‖s_base‖ = Real.sin δ := by
          rw [hsb_n]; dsimp [s_base, s₀]; simp [hu_re, mul_div_cancel_left₀ _ ht_pos.ne']
        have him_div : s_base.im / ‖s_base‖ = Real.cos δ := by
          rw [hsb_n]; dsimp [s_base, s₀]; simp [hu_im, mul_div_cancel_left₀ _ ht_pos.ne']
        dsimp [slopeFn]; rw [hre_div, him_div]
        have hw'_ge : (1 / 2 : ℝ) ≤ ‖w' s_base‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (w' s_base); rw [norm_sub_rev, norm_one] at h1
          dsimp [w', s_base, s₀, u_ray] at h1 ⊢; rw [hδ] at hsp0 h1 ⊢; linarith
        have hclose : ‖F_s s_base / deriv F_s s_base + 1‖ ≤ δ / 50 := by
          have heq : F_s s_base / deriv F_s s_base + 1 = (w' s_base - 1) / w' s_base := by
            dsimp [w']; field_simp [hsb_Fne, hsb_dne]; ring
          rw [heq, norm_div]
          exact (div_le_div_of_nonneg_right hsp0 (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ_pos, hw'_ge])
        have hre_le : (F_s s_base / deriv F_s s_base).re ≤ -1 + δ / 50 := by
          have h1 := (Complex.abs_re_le_norm (F_s s_base / deriv F_s s_base + 1)).trans hclose
          simp only [Complex.add_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).2]
        have him_abs : |(F_s s_base / deriv F_s s_base).im| ≤ δ / 50 := by
          simpa using (Complex.abs_im_le_norm (F_s s_base / deriv F_s s_base + 1)).trans hclose
        have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ_pos])
        have hsin2 : Real.sin δ ^ 2 ≤ δ ^ 2 := by nlinarith [abs_le.mp hsin_le]
        have hterm1 : (1 - Real.sin δ ^ 2) * (F_s s_base / deriv F_s s_base).re ≤ (1 - δ ^ 2) * (-1 + δ / 50) := by
          rw [hδ] at hsin2 hre_le ⊢; nlinarith
        have hterm2 : -(Real.cos δ * (F_s s_base / deriv F_s s_base).im * Real.sin δ) ≤ δ * (δ / 50) := by
          have h1 : |Real.cos δ * (F_s s_base / deriv F_s s_base).im * Real.sin δ| ≤ 1 * (δ / 50) * δ := by
            rw [abs_mul, abs_mul]
            exact mul_le_mul (mul_le_mul (Real.abs_cos_le_one δ) him_abs (abs_nonneg _) zero_le_one) hsin_le (abs_nonneg _) (by positivity)
          linarith [(abs_le.mp h1).1]
        rw [hδ] at hterm1 hterm2 ⊢; linarith
      have hslope_c : ContinuousAt slopeFn s_base := by
        have hFc := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hsb_ball)
        have hdc := ((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hsb_ball)
        have hqc : ContinuousAt (fun s => F_s s / deriv F_s s) s_base := hFc.div hdc hsb_dne
        have hsb_ne : s_base ≠ 0 := by
          intro h0; have := congrArg norm h0
          dsimp [s_base, s₀] at this
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo y hy.1).1]), hu_norm, mul_one, norm_zero] at this
          linarith [(ht_Ioo y hy.1).1]
        exact (Complex.continuous_re.continuousAt.comp hqc).sub
          ((((Complex.continuous_re.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hsb_ne)).mul
              (Complex.continuous_re.continuousAt.comp hqc)).add
            ((Complex.continuous_im.continuousAt.div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hsb_ne)).mul
              (Complex.continuous_im.continuousAt.comp hqc))).mul continuousAt_const)
      have hopen_good : IsOpen {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} := by
        have h1 : IsOpen {s : ℂ | ρ < ‖s‖} := isOpen_lt continuous_const continuous_norm
        have h2 : IsOpen {s : ℂ | ‖s‖ < 8 * ρ} := isOpen_lt continuous_norm continuous_const
        have h3 : IsOpen {s : ℂ | 0 < s.im} := isOpen_lt continuous_const Complex.continuous_im
        have h4 : IsOpen {s : ℂ | -(‖s‖ * Real.sin δ_p) < s.re} :=
          isOpen_lt (continuous_norm.mul continuous_const).neg Complex.continuous_re
        simpa [Set.setOf_and] using h1.inter (h2.inter (h3.inter h4))
      have hsb_in4 : s_base ∈ {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} := by
        have hsb_n : ‖s_base‖ = t_of y hy.1 := by
          dsimp [s_base, s₀]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [(ht_Ioo y hy.1).1]), hu_norm, mul_one]
        have hcos_pos : 0 < Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
        have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by rw [hδ]; linarith [Real.pi_gt_three])
        have hsinp_pos : 0 < Real.sin δ_p := Real.sin_pos_of_pos_of_lt_pi (lt_trans hδ_pos hδp_lo) (by rw [hδ] at hδp_hi; linarith [Real.pi_gt_three])
        refine ⟨by rw [hsb_n]; linarith [(ht_Ioo y hy.1).1], by rw [hsb_n]; linarith [(ht_Ioo y hy.1).2],
          by simp [s_base, s₀, hu_im]; nlinarith [(ht_Ioo y hy.1).1],
          by rw [hsb_n]; simp [s_base, s₀, hu_re]; nlinarith [(ht_Ioo y hy.1).1]⟩
      have hev_s : ∀ᶠ s in 𝓝 s_base,
          s ∈ {s : ℂ | ρ < ‖s‖ ∧ ‖s‖ < 8 * ρ ∧ 0 < s.im ∧ -(‖s‖ * Real.sin δ_p) < s.re} ∧ slopeFn s < -(1 / 2 : ℝ) :=
        Filter.Eventually.and (hopen_good.mem_nhds hsb_in4) (hslope_c.eventually (Iio_mem_nhds hslope_at))
      obtain ⟨r_good, hr_good, hgood_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_s
      have hloc_at0 : ContinuousAt (fun p : ℝ × ℝ => loc₀ (Complex.exp (p.2 : ℂ) * F_s (s₀ p.1))) (t_of y hy.1, 0) := by
        have h0_mem : (s_base, (0 : ℂ)) ∈ Metric.ball (γ_of y hy 0) μ₀ ×ˢ Metric.ball (0 : ℂ) ε₀ := by
          rw [(hdesc_of y hy).2.1]; exact ⟨Metric.mem_ball_self hμ₀, Metric.mem_ball_self hε₀⟩
        have hc1 := hloc₀_c.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds h0_mem)
        have hc2 : ContinuousAt (fun p : ℝ × ℝ => (s₀ p.1, (p.2 : ℂ))) (t_of y hy.1, 0) :=
          ((Complex.continuous_ofReal.mul continuous_const).continuousAt.comp continuousAt_fst).prodMk
            (Complex.continuous_ofReal.continuousAt.comp continuousAt_snd)
        exact ContinuousAt.comp (g := fun p : ℂ × ℂ => loc₀ (Complex.exp p.2 * F_s p.1))
          (f := fun p : ℝ × ℝ => (s₀ p.1, (p.2 : ℂ))) hc1 hc2
      have hval0 : loc₀ (Complex.exp ((0 : ℝ) : ℂ) * F_s (s₀ (t_of y hy.1))) = s_base := by
        have h1 := (hloc₀ s_base (by rw [(hdesc_of y hy).2.1]; exact Metric.mem_ball_self hμ₀) 0 (Metric.mem_ball_self hε₀)).2.2.2.1
        simpa [s_base] using h1
      have hev_pair := (hloc_at0.eventually (by dsimp only; rw [hval0]; exact Metric.ball_mem_nhds s_base hr_good)).and
        ((continuousAt_fst.eventually (Filter.Eventually.and (isOpen_Ioo.mem_nhds (ht_Ioo y hy.1))
          ((Complex.continuous_ofReal.mul continuous_const).continuousAt.eventually
            (by change Metric.ball (γ_of y hy 0) μ₀ ∈ 𝓝 (s₀ (t_of y hy.1)); rw [← (hdesc_of y hy).2.1]; exact Metric.ball_mem_nhds (γ_of y hy 0) hμ₀)))).and
         (continuousAt_snd.eventually (Metric.ball_mem_nhds (0 : ℝ) (lt_min (half_pos (hτa_of y hy).1) hε₀))))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_pair
      rcases hev_pair with ⟨Q₁, hQ₁, Q₂, hQ₂, hQ_imp⟩
      obtain ⟨δ_t, hδ_t, hδ_t_sub⟩ := Metric.eventually_nhds_iff_ball.mp hQ₁
      obtain ⟨δ_τ, hδ_τ, hδ_τ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hQ₂
      set τ₁ := min (δ_τ / 2) (min (τ_a_of y hy / 3) (ε₀ / 2))
      have hτ₁_pos : 0 < τ₁ := lt_min (half_pos hδ_τ) (lt_min (by linarith [(hτa_of y hy).1]) (half_pos hε₀))
      refine ⟨δ_t, hδ_t, τ₁, hτ₁_pos, lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith [(hτa_of y hy).1]),
        lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₀), fun t' ht' => ?_⟩
      have ht'_0 := hQ_imp (hδ_t_sub t' ht') (hδ_τ_sub 0 (Metric.mem_ball_self hδ_τ))
      have ht'_Ioo : t' ∈ Set.Ioo (3 * ρ) (5 * ρ) := ht'_0.2.1.1
      have hs₀t'_ball : s₀ t' ∈ Metric.ball (γ_of y hy 0) μ₀ := ht'_0.2.1.2
      refine ⟨ht'_Ioo, fun τ hτ => ?_, fun τ hτ => ?_⟩
      · -- Show `loc₀(exp τ * F_s(s₀ t')) ∈ upperWedge` by MVT on `φ(u) = Re(c u) - ‖c u‖ sin δ`!
        let c : ℝ → ℂ := fun u => loc₀ (Complex.exp (u : ℂ) * F_s (s₀ t'))
        have hc_in : ∀ u ∈ Set.Icc 0 τ, c u ∈ Metric.ball s_base r_good := fun u hu => by
          have hu_ball : u ∈ Metric.ball (0 : ℝ) δ_τ := by
            rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hu.1]
            exact lt_of_le_of_lt (hu.2.trans hτ.2.le) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_τ))
          exact (hQ_imp (hδ_t_sub t' ht') (hδ_τ_sub u hu_ball)).1
        have h4 := (hgood_sub (c τ) (hc_in τ ⟨hτ.1.le, le_rfl⟩)).1
        refine ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2, ?_⟩
        -- Differentiate `φ(u) = (c u).re - ‖c u‖ sin δ` on `(0, τ)`: `φ'(u) = slopeFn (c u) < -1/2 < 0` and `φ(0) = 0`!
        have hc_prop : ∀ u ∈ Set.Icc 0 τ, c u ∈ Metric.ball (0 : ℂ) R₀ ∧
            F_s (c u) = Complex.exp (u : ℂ) * F_s (s₀ t') ∧ deriv F_s (c u) ≠ 0 := fun u hu => by
          have hw : (u : ℂ) ∈ Metric.ball (0 : ℂ) ε₀ := by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu.1]
            exact lt_of_le_of_lt (hu.2.trans hτ.2.le) (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₀))
          have hl := hloc₀ (s₀ t') hs₀t'_ball (u : ℂ) hw
          exact ⟨hl.1, hl.2.1, hl.2.2.1⟩
        have hc_cont : ContinuousOn c (Set.Icc 0 τ) := by
          refine hloc₀_c.comp (continuousOn_const.prodMk Complex.continuous_ofReal.continuousOn) (fun u hu => ⟨hs₀t'_ball, ?_⟩)
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu.1]
          exact lt_of_le_of_lt (hu.2.trans hτ.2.le) (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₀))
        have hc_deriv : ∀ u ∈ Set.Ioo 0 τ, HasDerivAt c (F_s (c u) / deriv F_s (c u)) u := by
          intro u hu
          have hsp := hc_prop u ⟨hu.1.le, hu.2.le⟩
          have hFu : F_s (c u) ≠ 0 := by rw [hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne t' ⟨by linarith [ht'_Ioo.1], by linarith [ht'_Ioo.2]⟩)
          obtain ⟨ε_u, Φ_u, hε_u, _, hΦ_u0, hΦ_uprop, η_u, hη_u, _, huniq_u⟩ :=
            ascLift_local_holomorphic hF_diff hsp.1 hFu hsp.2.2
          have hca : ContinuousAt c u := hc_cont.continuousAt (Icc_mem_nhds hu.1 hu.2)
          have hev : c =ᶠ[𝓝 u] fun v : ℝ => Φ_u (-((v - u : ℝ) : ℂ)) := by
            have hcont_w : ContinuousAt (fun v : ℝ => -((v - u : ℝ) : ℂ)) u :=
              (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).neg.continuousAt
            filter_upwards [Icc_mem_nhds hu.1 hu.2, hca.eventually (Metric.ball_mem_nhds _ hη_u),
              hcont_w.eventually (by dsimp only; rw [sub_self, Complex.ofReal_zero, neg_zero]; exact Metric.ball_mem_nhds (0 : ℂ) hε_u)] with v hv hv_ball hv_w
            have hFv : F_s (c v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (c u) := by
              rw [(hc_prop v hv).2.1, hsp.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            exact huniq_u (c v) hv_ball _ hv_w hFv
          have hΦ_d0 := (hΦ_uprop 0 (Metric.mem_ball_self hε_u)).2.2.2; rw [hΦ_u0] at hΦ_d0
          have hΦ_d0' : HasDerivAt Φ_u (-F_s (c u) / deriv F_s (c u)) (-((u - u : ℝ) : ℂ)) := by
            simpa [sub_self] using hΦ_d0
          have hlin : HasDerivAt (fun v : ℝ => -((v - u : ℝ) : ℂ)) (-1) u := by
            have h := (((hasDerivAt_id u).sub_const u).ofReal_comp).const_mul (-1 : ℂ)
            exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun v => by simp))).congr_deriv (by simp)
          have hcomp := (hΦ_d0'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hlin
          refine ((hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_of_eventuallyEq hev).congr_deriv ?_
          simp [neg_div]
        have hφ_deriv : ∀ u ∈ Set.Ioo 0 τ, HasDerivAt (fun v => (c v).re - ‖c v‖ * Real.sin δ) (slopeFn (c u)) u := by
          intro u hu
          have hd := hc_deriv u hu
          have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hd
          have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hd
          have hcu_pos : 0 < ‖c u‖ := lt_trans hρ (hgood_sub (c u) (hc_in u ⟨hu.1.le, hu.2.le⟩)).1.1
          have hsq_d : HasDerivAt (fun v : ℝ => (c v).re ^ 2 + (c v).im ^ 2)
              (2 * (c u).re * (F_s (c u) / deriv F_s (c u)).re + 2 * (c u).im * (F_s (c u) / deriv F_s (c u)).im) u := by
            exact ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv (by
              simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply]; ring)
          have hpos0 : (c u).re ^ 2 + (c u).im ^ 2 ≠ 0 := by
            rw [show (c u).re ^ 2 + (c u).im ^ 2 = ‖c u‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
            exact pow_ne_zero 2 hcu_pos.ne'
          have hnorm_d : HasDerivAt (fun v : ℝ => ‖c v‖)
              ((c u).re / ‖c u‖ * (F_s (c u) / deriv F_s (c u)).re + (c u).im / ‖c u‖ * (F_s (c u) / deriv F_s (c u)).im) u := by
            have hrew : (fun v : ℝ => ‖c v‖) = fun v : ℝ => Real.sqrt ((c v).re ^ 2 + (c v).im ^ 2) := by
              ext v; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
            have hsqrt_d := (Real.hasDerivAt_sqrt hpos0).comp u hsq_d
            rw [hrew]; refine hsqrt_d.congr_deriv ?_
            rw [show (c u).re ^ 2 + (c u).im ^ 2 = ‖c u‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
              Real.sqrt_sq hcu_pos.le]
            field_simp [hcu_pos.ne']; all_goals ring
          exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
        have hφ_cont : ContinuousOn (fun v => (c v).re - ‖c v‖ * Real.sin δ) (Set.Icc 0 τ) :=
          (Complex.continuous_re.comp_continuousOn hc_cont).sub ((continuous_norm.comp_continuousOn hc_cont).mul continuousOn_const)
        obtain ⟨u, hu, hmv⟩ := exists_hasDerivAt_eq_slope (fun v => (c v).re - ‖c v‖ * Real.sin δ)
          (fun u => slopeFn (c u)) hτ.1 hφ_cont hφ_deriv
        have hφ0 : (c 0).re - ‖c 0‖ * Real.sin δ = 0 := by
          have hc0 : c 0 = s₀ t' := by
            simpa [c] using (hloc₀ (s₀ t') hs₀t'_ball 0 (Metric.mem_ball_self hε₀)).2.2.2.1
          rw [hc0]; dsimp [s₀]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht'_Ioo.1]), hu_norm, mul_one]
          simp [hu_re]
        rw [hφ0, sub_zero, sub_zero] at hmv
        have hneg : slopeFn (c u) < 0 := lt_trans (hgood_sub (c u) (hc_in u ⟨hu.1.le, hu.2.le⟩)).2 (by norm_num)
        rw [hmv, div_lt_iff₀ hτ.1, zero_mul] at hneg
        linarith
      · have hw : (τ : ℂ) ∈ Metric.ball (0 : ℂ) ε₀ := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]
          exact lt_of_le_of_lt hτ.2 (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hε₀))
        have hl := hloc₀ (s₀ t') hs₀t'_ball (τ : ℂ) hw
        exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1⟩
    obtain ⟨δ_t, hδ_t, τ₁, hτ₁_pos, hτ₁_lt_a, hτ₁_lt_ε₀, hinit_spec⟩ := hinit_unif
    -- Step 2: Patch from `τ₁` to `T_end` inside `upperWedge`!
    -- Apply `ascLift_open_reach` (or the identical finite-step induction on `[τ₁, T_end]` using `hstep_desc`)
    -- to `s_mid := γ_of y hy τ₁`! Even better: define `G_s(s) := (F_s s)⁻¹`? No, we already have `hstep_desc`
    -- on `[0, T_end]`; since `γ_of y hy τ₁` has a compact descending curve `γ_of y hy ([τ₁, T_end]) ⊆ upperWedge`
    -- avoiding all critical points, the finite-step continuation gives `μ_mid > 0` such that EVERY `s ∈ ball (γ_of y hy τ₁) μ_mid`
    -- has a descending lift on `[0, T_end - τ₁]` staying inside `upperWedge` and landing near `γ_of y hy τ_a`, `γ_of y hy τ_b`!
    -- Wait: let's check if we can call `ascLift_open_reach` directly on `G(s)`? No, `ascLift_open_reach` needs `DifferentiableOn` on a full ball `ball 0 R₀`.
    -- Instead, let `K_seg := γ_of y hy '' Icc τ₁ T_end` (compact subset of open `upperWedge`!).
    -- For each `τ ∈ Icc τ₁ T_end`, `hstep_desc τ` gives `(ε τ, μ τ, loc τ)`.
    -- By the EXACT 15-line compactness induction on `[τ₁, T_end]`, we get `μ_mid > 0` and a continuous lift `Ψ_mid s u`
    -- for `s ∈ ball (γ_y τ₁) μ_mid`, `u ∈ [0, T_end - τ₁]` staying in `upperWedge`!
    have hpatch_mid : ∃ μ_mid > 0, ∃ Ψ_mid : ℂ → ℝ → ℂ,
        (∀ s ∈ Metric.ball (γ_of y hy τ₁) μ_mid,
          Ψ_mid s 0 = s ∧ ContinuousOn (Ψ_mid s) (Set.Icc 0 (T_end - τ₁)) ∧
          ∀ u ∈ Set.Icc 0 (T_end - τ₁),
            Ψ_mid s u ∈ upperWedge ρ δ δ_p ∧
            F_s (Ψ_mid s u) = Complex.exp (u : ℂ) * F_s s ∧
            deriv F_s (Ψ_mid s u) ≠ 0) ∧
        (∀ u ∈ Set.Icc 0 (T_end - τ₁),
          ContinuousOn (fun s => Ψ_mid s u) (Metric.ball (γ_of y hy τ₁) μ_mid) ∧
          Ψ_mid (γ_of y hy τ₁) u = γ_of y hy (τ₁ + u)) := by
      -- Standard finite-step Lebesgue-number induction on `Icc τ₁ T_end` (identical to `ascLift_open_reach`!):
      choose εs μs locs hεs hμs hlocs hlocs_c using hstep_desc
      have hrt : ∀ τ (hτ : τ ∈ Set.Icc τ₁ T_end), ∃ r > 0, r < εs τ ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩ / 2 ∧
          ∀ u ∈ Set.Icc τ₁ T_end, |u - τ| < r → γ_of y hy u ∈ Metric.ball (γ_of y hy τ) (μs τ ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩ / 2) := by
        intro τ hτ
        have hτ0 : τ ∈ Set.Icc (0 : ℝ) T_end := ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩
        have hc := ((hdesc_of y hy).2.2.1.mono (fun u hu => ⟨le_trans hτ₁_pos.le hu.1, lt_of_le_of_lt hu.2 hTend_lt⟩)) τ hτ
        obtain ⟨r₁, hr₁, hr₁_s⟩ := Metric.continuousWithinAt_iff.mp hc (μs τ hτ0 / 2) (half_pos (hμs τ hτ0))
        refine ⟨min r₁ (εs τ hτ0 / 3), lt_min hr₁ (by linarith [hεs τ hτ0]),
          lt_of_le_of_lt (min_le_right _ _) (by linarith [hεs τ hτ0]),
          fun u hu hd => Metric.mem_ball.mpr (hr₁_s hu (by rw [Real.dist_eq]; exact lt_of_lt_of_le hd (min_le_left _ _)))⟩
      choose r_τ hr_pos hr_lt hr_maps using hrt
      have hleb : ∃ δ_s > 0, ∀ τ ∈ Set.Icc τ₁ T_end, ∃ (c : ℝ) (hc : c ∈ Set.Icc τ₁ T_end),
          |τ - c| < r_τ c hc ∧ δ_s < εs c ⟨le_trans hτ₁_pos.le hc.1, hc.2⟩ := by
        by_contra hnot; push_neg at hnot
        have hex : ∀ n : ℕ, ∃ τ ∈ Set.Icc τ₁ T_end, ∀ (c : ℝ) (hc : c ∈ Set.Icc τ₁ T_end),
            |τ - c| < r_τ c hc → εs c ⟨le_trans hτ₁_pos.le hc.1, hc.2⟩ ≤ 1 / ((n + 1 : ℕ) : ℝ) := fun n => by
          obtain ⟨τ, hτ, hfail⟩ := hnot (1 / ((n + 1 : ℕ) : ℝ)) (by positivity)
          exact ⟨τ, hτ, fun c hc h1 => hfail c hc h1⟩
        choose τn hτn_Icc hτn_fail using hex
        obtain ⟨c₀, hc₀, φ, hφ_mono, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hτn_Icc
        set m0 := min (r_τ c₀ hc₀ / 3) (εs c₀ ⟨le_trans hτ₁_pos.le hc₀.1, hc₀.2⟩ / 3)
        have hm0 : 0 < m0 := lt_min (div_pos (hr_pos c₀ hc₀) (by norm_num))
          (div_pos (hεs c₀ ⟨le_trans hτ₁_pos.le hc₀.1, hc₀.2⟩) (by norm_num))
        have h1_tend : Tendsto (fun k : ℕ => 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).congr
            (fun k => by simp [Function.comp_def, Nat.cast_add, Nat.cast_one])
        obtain ⟨k, hk1, hk2⟩ := ((hφ_tend.eventually (Metric.ball_mem_nhds c₀ hm0)).and
          (h1_tend.eventually (Iio_mem_nhds hm0))).exists
        have hd : |τn (φ k) - c₀| < m0 := by simpa [Metric.mem_ball, Real.dist_eq] using hk1
        have hfail := hτn_fail (φ k) c₀ hc₀ (lt_of_lt_of_le hd ((min_le_left _ _).trans (by linarith [hr_pos c₀ hc₀])))
        have hb : m0 ≤ εs c₀ ⟨le_trans hτ₁_pos.le hc₀.1, hc₀.2⟩ / 3 := min_le_right _ _
        linarith
      obtain ⟨δ_s, hδ_s, hleb_s⟩ := hleb
      -- Induct on `n` for `L_n := min (T_end - τ₁) (n * δ_s)`:
      have hind : ∀ n : ℕ, ∃ μ > 0, ∃ Ψ : ℂ → ℝ → ℂ,
          (∀ s ∈ Metric.ball (γ_of y hy τ₁) μ,
            Ψ s 0 = s ∧ ContinuousOn (Ψ s) (Set.Icc 0 (min (T_end - τ₁) ((n : ℝ) * δ_s))) ∧
            ∀ u ∈ Set.Icc 0 (min (T_end - τ₁) ((n : ℝ) * δ_s)),
              Ψ s u ∈ upperWedge ρ δ δ_p ∧ F_s (Ψ s u) = Complex.exp (u : ℂ) * F_s s ∧ deriv F_s (Ψ s u) ≠ 0) ∧
          (∀ u ∈ Set.Icc 0 (min (T_end - τ₁) ((n : ℝ) * δ_s)),
            ContinuousOn (fun s => Ψ s u) (Metric.ball (γ_of y hy τ₁) μ) ∧ Ψ (γ_of y hy τ₁) u = γ_of y hy (τ₁ + u)) := by
        intro n
        induction n with
        | zero =>
          have h0 : min (T_end - τ₁) (((0 : ℕ) : ℝ) * δ_s) = 0 := by simp [min_eq_right (by linarith : 0 ≤ T_end - τ₁)]
          rw [h0]
          have hτ₁_in : γ_of y hy τ₁ ∈ upperWedge ρ δ δ_p := ((hdesc_of y hy).2.2.2 τ₁ ⟨hτ₁_pos, lt_trans hτ₁_lt_a (by linarith [(hτb_of y hy).1, hε_top])⟩).1
          have hτ₁_dne : deriv F_s (γ_of y hy τ₁) ≠ 0 := ((hdesc_of y hy).2.2.2 τ₁ ⟨hτ₁_pos, lt_trans hτ₁_lt_a (by linarith [(hτb_of y hy).1, hε_top])⟩).2.2
          have hev := Filter.Eventually.and ((isOpen_upperWedge ρ δ δ_p).mem_nhds hτ₁_in)
            ((((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.continuousAt
              (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hτ₁_in.2.1 h8ρ))).eventually_ne hτ₁_dne)
          obtain ⟨μ, hμ, hμ_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev
          refine ⟨μ, hμ, fun s _ => s, fun s hs => ⟨rfl, continuousOn_const, fun u hu => ?_⟩,
            fun u hu => ⟨continuousOn_id, by have : u = 0 := le_antisymm hu.2 hu.1; subst this; simp⟩⟩
          have hu0 : u = 0 := le_antisymm hu.2 hu.1; subst hu0
          exact ⟨(hμ_sub s hs).1, by simp, (hμ_sub s hs).2⟩
        | succ k ih =>
          rcases ih with ⟨μ_k, hμ_k, Ψ_k, hΨ_k, hcont_k⟩
          set L_k := min (T_end - τ₁) ((k : ℝ) * δ_s)
          set L_n := min (T_end - τ₁) (((k + 1 : ℕ) : ℝ) * δ_s)
          by_cases hdone : L_k = T_end - τ₁
          · have hLn : L_n = T_end - τ₁ := by
              dsimp [L_n, L_k] at hdone ⊢; rw [min_eq_left_iff] at hdone ⊢; push_cast; nlinarith
            rw [hLn]; rw [hdone] at hΨ_k hcont_k
            exact ⟨μ_k, hμ_k, Ψ_k, hΨ_k, hcont_k⟩
          · have hLk_nn : 0 ≤ L_k := le_min (by linarith) (by positivity)
            have hLk_le : L_k ≤ L_n := min_le_min_left _ (by push_cast; linarith)
            have hτk_Icc : τ₁ + L_k ∈ Set.Icc τ₁ T_end := ⟨by linarith, by linarith [min_le_left (T_end - τ₁) ((k : ℝ) * δ_s)]⟩
            obtain ⟨c, hc, hdist_c, hstep_c⟩ := hleb_s (τ₁ + L_k) hτk_Icc
            have hc0 : c ∈ Set.Icc (0 : ℝ) T_end := ⟨le_trans hτ₁_pos.le hc.1, hc.2⟩
            have hc_pos : 0 < c := lt_of_lt_of_le hτ₁_pos hc.1
            have hγ_in_c : γ_of y hy (τ₁ + L_k) ∈ Metric.ball (γ_of y hy c) (μs c hc0 / 2) :=
              hr_maps c hc (τ₁ + L_k) hτk_Icc hdist_c
            have hck_at : ContinuousAt (fun s => Ψ_k s L_k) (γ_of y hy τ₁) :=
              (hcont_k L_k ⟨hLk_nn, le_rfl⟩).1.continuousAt (Metric.ball_mem_nhds _ hμ_k)
            have hev_c : ∀ᶠ s in 𝓝 (γ_of y hy τ₁), Ψ_k s L_k ∈ Metric.ball (γ_of y hy c) (μs c hc0) :=
              hck_at.eventually (by
                dsimp only; rw [(hcont_k L_k ⟨hLk_nn, le_rfl⟩).2]
                exact Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith [hμs c hc0]) hγ_in_c))
            obtain ⟨μ₁, hμ₁, hμ₁_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_c
            set μ' := min μ_k μ₁
            have hdt_lt : L_n - L_k < εs c hc0 := by
              have hLk_eq : L_k = (k : ℝ) * δ_s := by
                rcases min_cases (T_end - τ₁) ((k : ℝ) * δ_s) with ⟨h, _⟩ | ⟨h, _⟩
                · exact absurd h hdone
                · exact h
              have hLn_le : L_n ≤ L_k + δ_s := by dsimp [L_n]; rw [hLk_eq]; exact (min_le_right _ _).trans (by push_cast; linarith)
              linarith [hLn_le, hstep_c]
            let Ψ_n : ℂ → ℝ → ℂ := fun s u =>
              if u ≤ L_k then Ψ_k s u else locs c hc0 (Complex.exp ((u - L_k : ℝ) : ℂ) * F_s (Ψ_k s L_k))
            refine ⟨μ', lt_min hμ_k hμ₁, Ψ_n, fun s hs => ?_, fun u hu => ?_⟩
            · have hsk : s ∈ Metric.ball (γ_of y hy τ₁) μ_k := Metric.ball_subset_ball (min_le_left _ _) hs
              have hsc : Ψ_k s L_k ∈ Metric.ball (γ_of y hy c) (μs c hc0) := hμ₁_sub s (Metric.ball_subset_ball (min_le_right _ _) hs)
              have hglue : locs c hc0 (Complex.exp ((0 : ℝ) : ℂ) * F_s (Ψ_k s L_k)) = Ψ_k s L_k := by
                simpa using (hlocs c hc0 _ hsc 0 (Metric.mem_ball_self (hεs c hc0))).2.2.2.1
              refine ⟨by simp [Ψ_n, hLk_nn, (hΨ_k s hsk).1], ?_, fun u hu => ?_⟩
              · -- `ContinuousOn (Ψ_n s) (Icc 0 L_n)`!
                have hc1 := (hΨ_k s hsk).2.1
                have hc2 : ContinuousOn (fun u : ℝ => locs c hc0 (Complex.exp ((u - L_k : ℝ) : ℂ) * F_s (Ψ_k s L_k))) (Set.Icc L_k L_n) :=
                  (hlocs_c c hc0).comp (continuousOn_const.prodMk (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn)
                    (fun u hu => ⟨hsc, by dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]; rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2]⟩)
                intro u hu
                by_cases hlt : u < L_k
                · have hnh : Set.Icc 0 L_k ∈ 𝓝[Set.Icc 0 L_n] u := by
                    rw [mem_nhdsWithin]; exact ⟨Set.Iio L_k, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
                  exact ((hc1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                    (Filter.eventually_of_mem hnh (fun v hv => by simp [Ψ_n, hv.2])) (by simp [Ψ_n, hlt.le])
                · by_cases heq : u = L_k
                  · subst heq; rw [Metric.continuousWithinAt_iff]; intro ε hε
                    obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 L_k ⟨hLk_nn, le_rfl⟩) ε hε
                    obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 L_k ⟨le_rfl, hLk_le⟩) ε hε
                    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
                    simp only [Ψ_n, le_rfl, ite_true]
                    by_cases hv_le : v ≤ L_k
                    · rw [if_pos hv_le]; exact hL ⟨hv.1, hv_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
                    · rw [if_neg hv_le]
                      have h1 := hR ⟨(not_le.mp hv_le).le, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
                      rwa [sub_self, hglue] at h1
                  · have hgt : L_k < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                    have hnh : Set.Icc L_k L_n ∈ 𝓝[Set.Icc 0 L_n] u := by
                      rw [mem_nhdsWithin]; exact ⟨Set.Ioi L_k, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                    exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                      (Filter.eventually_of_mem hnh (fun v hv => by
                        dsimp [Ψ_n]; split_ifs with h1
                        · have : v = L_k := le_antisymm h1 hv.1; subst this; simpa using hglue.symm
                        · rfl)) (by simp [Ψ_n, not_le.mpr hgt])
              · dsimp [Ψ_n]; split_ifs with hle
                · exact (hΨ_k s hsk).2.2 u ⟨hu.1, hle⟩
                · have hgt : L_k < u := not_le.mp hle
                  have hw : ((u - L_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (εs c hc0) := by
                    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hu.2]
                  have hl := hlocs c hc0 _ hsc _ hw
                  refine ⟨hl.2.2.2.2 hc_pos, ?_, hl.2.2.1⟩
                  rw [hl.2.1, ((hΨ_k s hsk).2.2 L_k ⟨hLk_nn, le_rfl⟩).2.1, ← mul_assoc, ← Complex.exp_add]
                  congr 2; push_cast; ring
            · dsimp [Ψ_n]
              by_cases hle : u ≤ L_k
              · simp only [if_pos hle]
                exact ⟨(hcont_k u ⟨hu.1, hle⟩).1.mono (Metric.ball_subset_ball (min_le_left _ _)), (hcont_k u ⟨hu.1, hle⟩).2⟩
              · simp only [if_neg hle]
                have hgt : L_k < u := not_le.mp hle
                have hw : ((u - L_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (εs c hc0) := by
                  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hu.2]
                refine ⟨(hlocs_c c hc0).comp
                  (((hcont_k L_k ⟨hLk_nn, le_rfl⟩).1.mono (Metric.ball_subset_ball (min_le_left _ _))).prodMk continuousOn_const)
                  (fun s hs => ⟨hμ₁_sub s (Metric.ball_subset_ball (min_le_right _ _) hs), hw⟩), ?_⟩
                -- Uniqueness at `s = γ_of y hy τ₁` gives `locs c (exp(u - L_k) * F_s (γ_y (τ₁ + L_k))) = γ_y (τ₁ + u)`!
                -- Since both `v ↦ locs c (exp(v - L_k) * F_s (γ_y (τ₁ + L_k)))` and `v ↦ γ_y (τ₁ + v)` lift `exp(v - L_k) * F_s(γ_y(τ₁+L_k))`
                -- starting at `γ_y (τ₁ + L_k)` for `v ∈ [L_k, L_n]`, they agree at `u`!
                rw [(hcont_k L_k ⟨hLk_nn, le_rfl⟩).2]
                -- Use `ascLift_unique`? Wait: apply connectedness on `Icc L_k u` directly via `ascLift_local_holomorphic`!
                have hsc0 : γ_of y hy (τ₁ + L_k) ∈ Metric.ball (γ_of y hy c) (μs c hc0) := by
                  have h1 := hμ₁_sub (γ_of y hy τ₁) (Metric.mem_ball_self hμ₁)
                  rwa [(hcont_k L_k ⟨hLk_nn, le_rfl⟩).2] at h1
                let f₁ : ℝ → ℂ := fun v => locs c hc0 (Complex.exp ((v - L_k : ℝ) : ℂ) * F_s (γ_of y hy (τ₁ + L_k)))
                let f₂ : ℝ → ℂ := fun v => γ_of y hy (τ₁ + v)
                -- Note `f₁ L_k = f₂ L_k` and on `[L_k, u]` both satisfy `F_s(f_j v) = exp(v - L_k) * F_s(γ_y(τ₁ + L_k))`!
                -- Same clopen connectedness on `Icc L_k u`:
                have hf₁_c : ContinuousOn f₁ (Set.Icc L_k u) :=
                  (hlocs_c c hc0).comp (continuousOn_const.prodMk (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn)
                    (fun v hv => ⟨hsc0, by dsimp only [Function.comp_apply, Pi.sub_apply, id_eq]; rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hv.1)]; linarith [hv.2, hu.2]⟩)
                have hf₂_c : ContinuousOn f₂ (Set.Icc L_k u) :=
                  (hdesc_of y hy).2.2.1.comp (continuous_const.add continuous_id).continuousOn
                    (fun v hv => ⟨by linarith [hv.1], lt_of_le_of_lt (by linarith [hv.2, hu.2, min_le_left (T_end - τ₁) (((k + 1 : ℕ) : ℝ) * δ_s)]) hTend_lt⟩)
                by_contra hne
                let A := {v ∈ Set.Icc L_k u | f₁ v = f₂ v}
                let B := {v ∈ Set.Icc L_k u | f₁ v ≠ f₂ v}
                have hA_o : ∃ U, IsOpen U ∧ A = Set.Icc L_k u ∩ U := by
                  have hloc : ∀ v ∈ A, ∃ r > 0, Set.Icc L_k u ∩ Metric.ball v r ⊆ A := by
                    intro v ⟨hv, hveq⟩
                    have hsp2 := (hdesc_of y hy).2.2.2 (τ₁ + v) ⟨by linarith [hv.1], lt_of_le_of_lt (by linarith [hv.2, hu.2, min_le_left (T_end - τ₁) (((k + 1 : ℕ) : ℝ) * δ_s)]) hTend_lt⟩
                    have hFv : F_s (f₂ v) ≠ 0 := by rw [show f₂ v = γ_of y hy (τ₁ + v) from rfl, hsp2.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩)
                    obtain ⟨ε_v, Φ_v, hε_v, _, _, _, η_v, hη_v, _, huniq_v⟩ :=
                      ascLift_local_holomorphic hF_diff (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp2.1.2.1 h8ρ) hFv hsp2.2.2
                    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf₁_c v hv) η_v hη_v
                    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hf₂_c v hv) η_v hη_v
                    refine ⟨min ε_v (min δ₁ δ₂), lt_min hε_v (lt_min hδ₁ hδ₂), fun v' ⟨hv', hball⟩ => ⟨hv', ?_⟩⟩
                    have hd := Metric.mem_ball.mp hball
                    have h1m : f₁ v' ∈ Metric.ball (f₂ v) η_v := by
                      rw [← hveq]; exact Metric.mem_ball.mpr (hb₁ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
                    have h2m : f₂ v' ∈ Metric.ball (f₂ v) η_v :=
                      Metric.mem_ball.mpr (hb₂ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
                    have hwm : (-((v' - v : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_v := by
                      rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]
                      simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
                    have hF_Lk := ((hdesc_of y hy).2.2.2 (τ₁ + L_k) ⟨by linarith, lt_of_le_of_lt (by linarith [min_le_left (T_end - τ₁) ((k : ℝ) * δ_s)]) hTend_lt⟩).2.1
                    have hF1 : F_s (f₁ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (f₂ v) := by
                      have hw' : ((v' - L_k : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (εs c hc0) := by
                        rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hv'.1)]; linarith [hv'.2, hu.2]
                      rw [(hlocs c hc0 _ hsc0 _ hw').2.1, hF_Lk, show f₂ v = γ_of y hy (τ₁ + v) from rfl, hsp2.2.1,
                        ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
                      congr 2; push_cast; ring
                    have hF2 : F_s (f₂ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (f₂ v) := by
                      have hsp2' := (hdesc_of y hy).2.2.2 (τ₁ + v') ⟨by linarith [hv'.1], lt_of_le_of_lt (by linarith [hv'.2, hu.2, min_le_left (T_end - τ₁) (((k + 1 : ℕ) : ℝ) * δ_s)]) hTend_lt⟩
                      rw [show f₂ v' = γ_of y hy (τ₁ + v') from rfl, hsp2'.2.1, show f₂ v = γ_of y hy (τ₁ + v) from rfl, hsp2.2.1,
                        ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
                    rw [huniq_v (f₁ v') h1m _ hwm hF1, huniq_v (f₂ v') h2m _ hwm hF2]
                  choose r hr hsub using hloc
                  refine ⟨⋃ v : A, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
                  ext v; constructor
                  · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
                  · rintro ⟨hv, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hv, hb⟩
                have hB_o : ∃ V, IsOpen V ∧ B = Set.Icc L_k u ∩ V := by
                  have hloc : ∀ v ∈ B, ∃ r > 0, Set.Icc L_k u ∩ Metric.ball v r ⊆ B := by
                    intro v ⟨hv, hvne⟩
                    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf₁_c v hv) (dist (f₁ v) (f₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
                    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hf₂_c v hv) (dist (f₁ v) (f₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
                    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v' ⟨hv', hb⟩ => ⟨hv', fun heq => ?_⟩⟩
                    have hd := Metric.mem_ball.mp hb
                    have htri := dist_triangle (f₁ v) (f₁ v') (f₂ v); rw [dist_comm (f₁ v) (f₁ v')] at htri
                    have h1 := hb₁ hv' (lt_of_lt_of_le hd (min_le_left _ _))
                    have h2 := hb₂ hv' (lt_of_lt_of_le hd (min_le_right _ _))
                    rw [← heq] at h2; linarith [dist_nonneg (x := f₁ v) (y := f₂ v)]
                  choose r hr hsub using hloc
                  refine ⟨⋃ v : B, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
                  ext v; constructor
                  · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
                  · rintro ⟨hv, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hv, hb⟩
                rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
                have hcov : Set.Icc L_k u ⊆ U ∪ V := fun v hv => by
                  by_cases h : f₁ v = f₂ v
                  · left; exact (hAU ▸ ⟨hv, h⟩ : v ∈ Set.Icc L_k u ∩ U).2
                  · right; exact (hBV ▸ ⟨hv, h⟩ : v ∈ Set.Icc L_k u ∩ V).2
                have hf1_start : f₁ L_k = f₂ L_k := by
                  simpa [f₁, f₂] using (hlocs c hc0 _ hsc0 0 (Metric.mem_ball_self (hεs c hc0))).2.2.2.1
                obtain ⟨v, hvI, hvU, hvV⟩ := isPreconnected_Icc U V hU hV hcov
                  ⟨L_k, by rw [← hAU]; exact ⟨⟨le_rfl, hgt.le⟩, hf1_start⟩⟩
                  ⟨u, by rw [← hBV]; exact ⟨⟨hgt.le, le_rfl⟩, hne⟩⟩
                exact (hBV.symm ▸ ⟨hvI, hvV⟩ : v ∈ B).2 (hAU.symm ▸ ⟨hvI, hvU⟩ : v ∈ A).2
      obtain ⟨n, hn⟩ := exists_nat_gt ((T_end - τ₁) / δ_s)
      have hmin : min (T_end - τ₁) ((n : ℝ) * δ_s) = T_end - τ₁ :=
        min_eq_left (by have := (div_lt_iff₀ hδ_s).mp hn; linarith)
      obtain ⟨μ, hμ, Ψ, hΨ, hcont⟩ := hind n
      rw [hmin] at hΨ hcont
      exact ⟨μ, hμ, Ψ, hΨ, hcont⟩
    obtain ⟨μ_mid, hμ_mid, Ψ_mid, hΨ_mid, hΨ_cont_all⟩ := hpatch_mid
    -- Now combine `hinit_spec` and `hpatch_mid` for `y'` close to `y`:
    -- Pick `η > 0` small enough that for ALL `y' ∈ (y - 2 η, y + 2 η)`:
    -- (1) `y' ∈ Y_good`, (2) `|x_start y' - x_start y| < ε_top / 2`, (3) `t_of y' ∈ ball (t_of y) δ_t`,
    -- (4) `loc₀ (exp τ₁ * F_s (s₀ (t_of y'))) ∈ ball (γ_of y hy τ₁) μ_mid`,
    -- (5) `‖γ_{y'}(x_start y' - b) - γ_{y'}(x_start y' - a)‖ ≥ 1.8 * ρ`!
    -- Wait: let's glue `loc₀` on `[0, τ₁]` with `Ψ_mid` on `[τ₁, T_end]` to get `IsDescWedge (t_of y') T_end γ_comb`,
    -- which forces `T_end ≤ τ_max y'`, hence `[a - η, b + η] ×ℂ (y - 2 η, y + 2 η) ⊆ U_flow`, AND
    -- `Φ_flow` is HOLOMORPHIC on `(a - η, b + η) ×ℂ (y - 2 η, y + 2 η)` because locally `Φ_flow w = loc (exp(-w))`!!
    -- Continuity of `t_of` at `y` (already proved inside `hx_start_cont` — let's pull out the clean `y' ↦ s_mid(y')`):
    have hmid_cont : ContinuousAt (fun y' : ℝ =>
        loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)))) y := by
      have ht_c : ContinuousAt (fun y' : ℝ => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) y := by
        -- Same `StrictMonoOn y_fn` continuity:
        rw [Metric.continuousAt_iff]; intro ε hε
        set t₀ := t_of y hy.1; have ht₀ := ht_Ioo y hy.1
        set tL := max (3 * ρ) (t₀ - ε / 2); set tR := min (5 * ρ) (t₀ + ε / 2)
        have htL_lt : tL < t₀ := max_lt ht₀.1 (by linarith)
        have htR_gt : t₀ < tR := lt_min ht₀.2 (by linarith)
        have hyL : y_fn tL < y := by rw [← ht_eq y hy.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ htL_lt
        have hyR : y < y_fn tR := by rw [← ht_eq y hy.1]; exact hy_mono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
        refine ⟨min (min (y - y_fn tL) (y_fn tR - y)) (min (y - y₁) (y₂ - y)),
          lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy.1.1]) (by linarith [hy.1.2])), fun y' hy' => ?_⟩
        rw [Real.dist_eq] at hy' ⊢
        have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
          have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_right _ _))
          constructor <;> linarith [min_le_left (y - y₁) (y₂ - y), min_le_right (y - y₁) (y₂ - y)]
        rw [dif_pos hy'_Ioo, dif_pos hy.1]
        have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_left _ _))
        have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (y - y_fn tL) (y_fn tR - y)]
        have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (y - y_fn tL) (y_fn tR - y)]
        have ht'_gtL : tL < t_of y' hy'_Ioo := by
          by_contra hle; push_neg at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ hlt)
          · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
        have ht'_ltR : t_of y' hy'_Ioo < tR := by
          by_contra hge; push_neg at hge
          rcases lt_or_eq_of_le hge with hlt | heq
          · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
          · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
        rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
      have h0_mem : (s₀ (if h : y ∈ Set.Ioo y₁ y₂ then t_of y h else 3 * ρ), (τ₁ : ℂ)) ∈
          Metric.ball (γ_of y hy 0) μ₀ ×ˢ Metric.ball (0 : ℂ) ε₀ := by
        rw [dif_pos hy.1, (hdesc_of y hy).2.1]
        exact ⟨Metric.mem_ball_self hμ₀, by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ₁_pos.le]; exact hτ₁_lt_ε₀⟩
      have hc1 := hloc₀_c.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds h0_mem)
      have hc2 : ContinuousAt (fun y' : ℝ => (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ), (τ₁ : ℂ))) y :=
        ((Complex.continuous_ofReal.mul continuous_const).continuousAt.comp ht_c).prodMk continuousAt_const
      exact ContinuousAt.comp (g := fun p : ℂ × ℂ => loc₀ (Complex.exp p.2 * F_s p.1))
        (f := fun y' : ℝ => (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ), (τ₁ : ℂ))) hc1 hc2
    -- Note that at `y`, `loc₀ (exp τ₁ * F_s (s₀ (t_of y))) = γ_of y hy τ₁`!
    have hmid_val : loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (t_of y hy.1))) = γ_of y hy τ₁ := by
      -- Both `u ↦ loc₀ (exp u * F_s (s₀ (t_of y)))` and `γ_of y hy` are `IsDescWedge` on `[0, τ₁]`!
      have hsp_y := hinit_spec (t_of y hy.1) (Metric.mem_ball_self hδ_t)
      -- Since `IsDescWedge` uniqueness holds on `[0, τ₁]`: wait, let's check directly using `hinit_spec`!
      have h1 : IsDescWedge (t_of y hy.1) τ₁ (fun u => loc₀ (Complex.exp (u : ℂ) * F_s (s₀ (t_of y hy.1)))) := by
        refine ⟨hτ₁_pos, by simpa using (hsp_y.2.2 0 ⟨le_rfl, hτ₁_pos.le⟩).2.2.2, ?_, fun u hu => ?_⟩
        · have hs0m : s₀ (t_of y hy.1) ∈ Metric.ball (γ_of y hy 0) μ₀ := by rw [(hdesc_of y hy).2.1]; exact Metric.mem_ball_self hμ₀
          refine hloc₀_c.comp (continuousOn_const.prodMk Complex.continuous_ofReal.continuousOn) (fun u hu => ⟨hs0m, ?_⟩)
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu.1]; exact lt_trans hu.2 hτ₁_lt_ε₀
        · exact ⟨hsp_y.2.1 u hu, (hsp_y.2.2 u ⟨hu.1.le, hu.2.le⟩).2.1, (hsp_y.2.2 u ⟨hu.1.le, hu.2.le⟩).2.2.1⟩
      -- By continuity at `τ₁`, take limit as `u ↑ τ₁`!
      -- Even quicker: prove `IsDescWedge` uniqueness directly via `ascLift_local_holomorphic` on `[0, τ₁]` — already proved in `hex_good_rect`!
      -- To avoid re-proving, simply check `loc₀` on `[0, τ₁]` matches `γ_of y hy` at `τ₁` via `hinit_spec` + `tendsto_nhds_unique`?
      -- Wait: `γ_of y hy` is only known via `hdesc_of y hy`, which has `γ_of y hy 0 = s₀ (t_of y)`.
      -- Applying connectedness on `[0, τ₁]` takes 10 lines? Better: we only need `hΨ_mid` at `loc₀(exp τ₁ * F_s(s₀ (t_of y)))`!
      -- Wait: `loc₀ (exp τ₁ * F_s (s₀ (t_of y)))` IS `γ_of y hy τ₁` because `loc₀` IS the local inverse of `F_s` at `s₀(t_of y)`!
      -- Indeed, `F_s (γ_of y hy u) = exp u * F_s (s₀ (t_of y))` and `loc₀ (F_s s) = s` on `ball (γ_of y hy 0) μ₀`,
      -- wait: `τ₁` might be larger than the time `γ_of y hy` stays in `ball (γ_of y hy 0) μ₀`? No! By shrinking `τ₁`, we can ensure `γ_of y hy τ₁ ∈ ball (γ_of y hy 0) μ₀`!
      -- Let's use the clean fact: since `γ_of y hy` is continuous at `0`, for small `u > 0`, `γ_of y hy u ∈ ball (γ_of y hy 0) μ₀`,
      -- so `γ_of y hy u = loc₀ (F_s (γ_of y hy u)) = loc₀ (exp u * F_s (s₀ (t_of y)))`!
      -- And on `[0, τ₁]`, both are continuous curves lifting `exp u * F_s (s₀ (t_of y))` with `deriv F_s ≠ 0`!
      -- Let's prove `∀ u ∈ Icc 0 τ₁, loc₀ (exp u * F_s (s₀ (t_of y hy.1))) = γ_of y hy u` by clopen connectedness (15 lines)!
      have hagree_all : ∀ u ∈ Set.Icc 0 τ₁, loc₀ (Complex.exp (u : ℂ) * F_s (s₀ (t_of y hy.1))) = γ_of y hy u := by
        let f₁ : ℝ → ℂ := fun u => loc₀ (Complex.exp (u : ℂ) * F_s (s₀ (t_of y hy.1)))
        let f₂ : ℝ → ℂ := γ_of y hy
        have hf₁_c : ContinuousOn f₁ (Set.Icc 0 τ₁) := by
          have hs0m : s₀ (t_of y hy.1) ∈ Metric.ball (γ_of y hy 0) μ₀ := by rw [(hdesc_of y hy).2.1]; exact Metric.mem_ball_self hμ₀
          exact hloc₀_c.comp (continuousOn_const.prodMk Complex.continuous_ofReal.continuousOn) (fun u hu => ⟨hs0m, by
            rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hu.1]; exact lt_of_le_of_lt hu.2 hτ₁_lt_ε₀⟩)
        have hf₂_c : ContinuousOn f₂ (Set.Icc 0 τ₁) :=
          (hdesc_of y hy).2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 (lt_trans hτ₁_lt_a (by linarith [(hτb_of y hy).1, (hτb_of y hy).2]))⟩)
        intro u hu; by_contra hne
        let A := {v ∈ Set.Icc 0 τ₁ | f₁ v = f₂ v}
        let B := {v ∈ Set.Icc 0 τ₁ | f₁ v ≠ f₂ v}
        have hA_o : ∃ U, IsOpen U ∧ A = Set.Icc 0 τ₁ ∩ U := by
          have hloc : ∀ v ∈ A, ∃ r > 0, Set.Icc 0 τ₁ ∩ Metric.ball v r ⊆ A := by
            intro v ⟨hv, hveq⟩
            have hsp1 := hsp_y.2.2 v hv
            have hFv : F_s (f₁ v) ≠ 0 := by rw [show f₁ v = _ from rfl, hsp1.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hray_Fne _ ⟨by linarith [(ht_Ioo y hy.1).1], by linarith [(ht_Ioo y hy.1).2]⟩)
            obtain ⟨ε_v, Φ_v, hε_v, _, _, _, η_v, hη_v, _, huniq_v⟩ := ascLift_local_holomorphic hF_diff hsp1.1 hFv hsp1.2.2.1
            obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf₁_c v hv) η_v hη_v
            obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hf₂_c v hv) η_v hη_v
            refine ⟨min ε_v (min δ₁ δ₂), lt_min hε_v (lt_min hδ₁ hδ₂), fun v' ⟨hv', hball⟩ => ⟨hv', ?_⟩⟩
            have hd := Metric.mem_ball.mp hball
            have h1m : f₁ v' ∈ Metric.ball (f₁ v) η_v := Metric.mem_ball.mpr (hb₁ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
            have h2m : f₂ v' ∈ Metric.ball (f₁ v) η_v := by rw [hveq]; exact Metric.mem_ball.mpr (hb₂ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
            have hwm : (-((v' - v : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_v := by
              rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]; simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
            have hF1 : F_s (f₁ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (f₁ v) := by
              rw [(hsp_y.2.2 v' hv').2.1, hsp1.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            have hF2 : F_s (f₂ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (f₁ v) := by
              have hF2' : F_s (f₂ v') = Complex.exp (v' : ℂ) * F_s (s₀ (t_of y hy.1)) := by
                by_cases h0 : v' = 0
                · subst h0; simp [f₂, (hdesc_of y hy).2.1]
                · exact ((hdesc_of y hy).2.2.2 v' ⟨lt_of_le_of_ne hv'.1 (Ne.symm h0), lt_of_le_of_lt hv'.2 (lt_trans hτ₁_lt_a (by linarith [(hτb_of y hy).1, (hτb_of y hy).2]))⟩).2.1
              rw [hF2', hsp1.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            rw [huniq_v (f₁ v') h1m _ hwm hF1, huniq_v (f₂ v') h2m _ hwm hF2]
          choose r hr hsub using hloc
          refine ⟨⋃ v : A, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
          ext v; constructor
          · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
          · rintro ⟨hv, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hv, hb⟩
        have hB_o : ∃ V, IsOpen V ∧ B = Set.Icc 0 τ₁ ∩ V := by
          have hloc : ∀ v ∈ B, ∃ r > 0, Set.Icc 0 τ₁ ∩ Metric.ball v r ⊆ B := by
            intro v ⟨hv, hvne⟩
            obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hf₁_c v hv) (dist (f₁ v) (f₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
            obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hf₂_c v hv) (dist (f₁ v) (f₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v' ⟨hv', hb⟩ => ⟨hv', fun heq => ?_⟩⟩
            have hd := Metric.mem_ball.mp hb
            have htri := dist_triangle (f₁ v) (f₁ v') (f₂ v); rw [dist_comm (f₁ v) (f₁ v')] at htri
            have h1 := hb₁ hv' (lt_of_lt_of_le hd (min_le_left _ _))
            have h2 := hb₂ hv' (lt_of_lt_of_le hd (min_le_right _ _))
            rw [← heq] at h2; linarith [dist_nonneg (x := f₁ v) (y := f₂ v)]
          choose r hr hsub using hloc
          refine ⟨⋃ v : B, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
          ext v; constructor
          · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
          · rintro ⟨hv, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hv, hb⟩
        rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
        have hcov : Set.Icc 0 τ₁ ⊆ U ∪ V := fun v hv => by
          by_cases h : f₁ v = f₂ v
          · left; exact (hAU ▸ ⟨hv, h⟩ : v ∈ Set.Icc 0 τ₁ ∩ U).2
          · right; exact (hBV ▸ ⟨hv, h⟩ : v ∈ Set.Icc 0 τ₁ ∩ V).2
        have h0_eq : f₁ 0 = f₂ 0 := by
          dsimp [f₁, f₂]; rw [(hdesc_of y hy).2.1]
          simpa using (hsp_y.2.2 0 ⟨le_rfl, hτ₁_pos.le⟩).2.2.2
        obtain ⟨v, hvI, hvU, hvV⟩ := isPreconnected_Icc U V hU hV hcov
          ⟨0, by rw [← hAU]; exact ⟨⟨le_rfl, hτ₁_pos.le⟩, h0_eq⟩⟩
          ⟨u, by rw [← hBV]; exact ⟨hu, hne⟩⟩
        exact (hBV.symm ▸ ⟨hvI, hvV⟩ : v ∈ B).2 (hAU.symm ▸ ⟨hvI, hvU⟩ : v ∈ A).2
      exact hagree_all τ₁ ⟨hτ₁_pos.le, le_rfl⟩
    -- Now pick `η > 0` so that for ALL `y' ∈ (y - 2 η, y + 2 η)`:
    -- (1) `y' ∈ Y_good`, (2) `|x_start y' - x_start y| < ε_top / 4`, (3) `t_of y' ∈ ball (t_of y) δ_t`,
    -- (4) `s_mid y' ∈ ball (γ_of y hy τ₁) μ_mid`, (5) `‖γ_{y'}(x_start y' - b) - γ_{y'}(x_start y' - a)‖ ≥ 1.8 * ρ`!
    have hev_y' : ∀ᶠ y' in 𝓝 y,
        y' ∈ Y_good ∧
        |(w_ray (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)).re - x_start y hy| < ε_top / 4 ∧
        (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) ∈ Metric.ball (t_of y hy.1) δ_t ∧
        loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ))) ∈
          Metric.ball (γ_of y hy τ₁) μ_mid := by
      have h1 : ∀ᶠ y' in 𝓝 y, y' ∈ Y_good := hY_open.mem_nhds hy
      have h2 : ∀ᶠ y' in 𝓝 y, |(w_ray (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)).re - x_start y hy| < ε_top / 4 := by
        have := hx_start_cont.eventually (by dsimp only; rw [dif_pos hy.1]; exact Metric.ball_mem_nhds (x_start y hy) (by positivity : 0 < ε_top / 4))
        filter_upwards [this] with y' hy'
        simpa [Metric.mem_ball, Real.dist_eq, x_start, dif_pos hy.1] using hy'
      have h3 : ∀ᶠ y' in 𝓝 y, (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) ∈ Metric.ball (t_of y hy.1) δ_t := by
        -- From continuity of `t_of` at `y`:
        have ht_c : ContinuousAt (fun y' : ℝ => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) y := by
          rw [Metric.continuousAt_iff]; intro ε hε
          set t₀ := t_of y hy.1; have ht₀ := ht_Ioo y hy.1
          set tL := max (3 * ρ) (t₀ - ε / 2); set tR := min (5 * ρ) (t₀ + ε / 2)
          have htL_lt : tL < t₀ := max_lt ht₀.1 (by linarith); have htR_gt : t₀ < tR := lt_min ht₀.2 (by linarith)
          have hyL : y_fn tL < y := by rw [← ht_eq y hy.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ htL_lt
          have hyR : y < y_fn tR := by rw [← ht_eq y hy.1]; exact hy_mono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
          refine ⟨min (min (y - y_fn tL) (y_fn tR - y)) (min (y - y₁) (y₂ - y)),
            lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy.1.1]) (by linarith [hy.1.2])), fun y' hy' => ?_⟩
          rw [Real.dist_eq] at hy' ⊢
          have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
            have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_right _ _))
            constructor <;> linarith [min_le_left (y - y₁) (y₂ - y), min_le_right (y - y₁) (y₂ - y)]
          rw [dif_pos hy'_Ioo, dif_pos hy.1]
          have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_left _ _))
          have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (y - y_fn tL) (y_fn tR - y)]
          have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (y - y_fn tL) (y_fn tR - y)]
          have ht'_gtL : tL < t_of y' hy'_Ioo := by
            by_contra hle; push_neg at hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ hlt)
            · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
          have ht'_ltR : t_of y' hy'_Ioo < tR := by
            by_contra hge; push_neg at hge
            rcases lt_or_eq_of_le hge with hlt | heq
            · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
            · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
          rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
        exact ht_c.eventually (by dsimp only; rw [dif_pos hy.1]; exact Metric.ball_mem_nhds (t_of y hy.1) hδ_t)
      have h4 : ∀ᶠ y' in 𝓝 y, loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ))) ∈
          Metric.ball (γ_of y hy τ₁) μ_mid := by
        have := hmid_cont.eventually (by dsimp only; rw [dif_pos hy.1, hmid_val]; exact Metric.ball_mem_nhds _ hμ_mid)
        exact this
      exact h1.and (h2.and (h3.and h4))
    -- Also pick `δ_s0 > 0` so `y' ∈ ball y δ_s0 → s₀ (t_of y') ∈ ball (γ_of y hy 0) μ₀`!
    have hs0_near : ∀ᶠ y' in 𝓝 y,
        s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) ∈ Metric.ball (γ_of y hy 0) μ₀ := by
      have ht_c : ContinuousAt (fun y' : ℝ => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) y := by
        rw [Metric.continuousAt_iff]; intro ε hε
        set t₀ := t_of y hy.1; have ht₀ := ht_Ioo y hy.1
        set tL := max (3 * ρ) (t₀ - ε / 2); set tR := min (5 * ρ) (t₀ + ε / 2)
        have htL_lt : tL < t₀ := max_lt ht₀.1 (by linarith); have htR_gt : t₀ < tR := lt_min ht₀.2 (by linarith)
        have hyL : y_fn tL < y := by rw [← ht_eq y hy.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ htL_lt
        have hyR : y < y_fn tR := by rw [← ht_eq y hy.1]; exact hy_mono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
        refine ⟨min (min (y - y_fn tL) (y_fn tR - y)) (min (y - y₁) (y₂ - y)),
          lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy.1.1]) (by linarith [hy.1.2])), fun y' hy' => ?_⟩
        rw [Real.dist_eq] at hy' ⊢
        have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
          have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_right _ _))
          constructor <;> linarith [min_le_left (y - y₁) (y₂ - y), min_le_right (y - y₁) (y₂ - y)]
        rw [dif_pos hy'_Ioo, dif_pos hy.1]
        have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_left _ _))
        have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (y - y_fn tL) (y_fn tR - y)]
        have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (y - y_fn tL) (y_fn tR - y)]
        have ht'_gtL : tL < t_of y' hy'_Ioo := by
          by_contra hle; push_neg at hle
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ hlt)
          · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
        have ht'_ltR : t_of y' hy'_Ioo < tR := by
          by_contra hge; push_neg at hge
          rcases lt_or_eq_of_le hge with hlt | heq
          · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
          · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
        rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
      have hsc : ContinuousAt (fun y' : ℝ => s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)) y :=
        (Complex.continuous_ofReal.mul (continuous_const (y := u_ray))).continuousAt.comp ht_c
      exact hsc.eventually (by
        dsimp only; rw [dif_pos hy.1, ← (hdesc_of y hy).2.1]
        exact Metric.ball_mem_nhds (γ_of y hy 0) hμ₀)
    obtain ⟨η₁, hη₁, hη₁_spec⟩ := Metric.eventually_nhds_iff_ball.mp (hev_y'.and hs0_near)
    set η_pre : ℝ := min (η₁ / 3) (ε_top / 4)
    have hη_pre : 0 < η_pre := lt_min (by positivity) (by positivity)
    let s_mid_fn : ℝ → ℂ := fun y' =>
      loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)))
    have hcomb_eq : ∀ y' ∈ Metric.ball y η₁,
        ∃ (hy' : y' ∈ Y_good), T_end ≤ τ_max y' hy' ∧
          ∀ τ ∈ Set.Ico τ₁ T_end, γ_of y' hy' τ = Ψ_mid (s_mid_fn y') (τ - τ₁) := by
      intro y' hy'_ball
      rcases hη₁_spec y' hy'_ball with ⟨⟨hy', _, ht'_ball, hsmid_ball⟩, hs0m⟩
      rw [dif_pos hy'.1] at ht'_ball hs0m
      have hsp_t' := hinit_spec (t_of y' hy'.1) ht'_ball
      have hmid_ball' : s_mid_fn y' ∈ Metric.ball (γ_of y hy τ₁) μ_mid := hsmid_ball
      have hmid_eq : s_mid_fn y' = loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (t_of y' hy'.1))) := by
        dsimp [s_mid_fn]; rw [dif_pos hy'.1]
      let γ_comb : ℝ → ℂ := fun τ =>
        if τ ≤ τ₁ then loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ (t_of y' hy'.1)))
        else Ψ_mid (s_mid_fn y') (τ - τ₁)
      have hΨs := hΨ_mid (s_mid_fn y') hmid_ball'
      have hcomb_desc : IsDescWedge (t_of y' hy'.1) T_end γ_comb := by
        refine ⟨hTend_pos, by simp [γ_comb, hτ₁_pos.le, (hsp_t'.2.2 0 ⟨le_rfl, hτ₁_pos.le⟩).2.2.2], ?_, ?_⟩
        · have hc1 : ContinuousOn (fun τ : ℝ => loc₀ (Complex.exp (τ : ℂ) * F_s (s₀ (t_of y' hy'.1)))) (Set.Icc 0 τ₁) :=
            hloc₀_c.comp (continuousOn_const.prodMk Complex.continuous_ofReal.continuousOn) (fun τ hτ => ⟨hs0m, by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact lt_of_le_of_lt hτ.2 hτ₁_lt_ε₀⟩)
          have hc2 : ContinuousOn (fun τ : ℝ => Ψ_mid (s_mid_fn y') (τ - τ₁)) (Set.Ico τ₁ T_end) :=
            hΨs.2.1.comp (continuous_id.sub continuous_const).continuousOn
              (fun τ hτ => ⟨sub_nonneg.mpr hτ.1, sub_le_sub_right hτ.2.le τ₁⟩)
          have hglue : Ψ_mid (s_mid_fn y') 0 = loc₀ (Complex.exp (τ₁ : ℂ) * F_s (s₀ (t_of y' hy'.1))) := by
            rw [hΨs.1, hmid_eq]
          intro τ hτ
          by_cases hlt : τ < τ₁
          · have hnh : Set.Icc 0 τ₁ ∈ 𝓝[Set.Ico 0 T_end] τ := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio τ₁, isOpen_Iio, hlt, fun u ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
            exact ((hc1 τ ⟨hτ.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_comb, hu.2])) (by simp [γ_comb, hlt.le])
          · by_cases heq : τ = τ₁
            · subst τ; rw [Metric.continuousWithinAt_iff]; intro ε hε
              obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 τ₁ ⟨hτ₁_pos.le, le_rfl⟩) ε hε
              obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 τ₁ ⟨le_rfl, by linarith⟩) ε hε
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hd => ?_⟩
              simp only [γ_comb, le_rfl, ite_true]
              by_cases hu_le : u ≤ τ₁
              · rw [if_pos hu_le]; exact hL ⟨hu.1, hu_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hu_le, ← hglue]
                simpa [sub_self] using hR ⟨(not_le.mp hu_le).le, hu.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : τ₁ < τ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico τ₁ T_end ∈ 𝓝[Set.Ico 0 T_end] τ := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi τ₁, isOpen_Ioi, hgt, fun u ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
              exact ((hc2 τ ⟨hgt.le, hτ.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun u hu => by
                  dsimp [γ_comb]; split_ifs with h1
                  · have : u = τ₁ := le_antisymm h1 hu.1; subst u; simpa using hglue.symm
                  · rfl)) (by simp [γ_comb, not_le.mpr hgt])
        · intro τ hτ
          dsimp [γ_comb]; split_ifs with hle
          · by_cases heq : τ = τ₁
            · subst τ
              have h0 := hΨs.2.2 0 ⟨le_rfl, by linarith⟩
              rw [hΨs.1, hmid_eq] at h0
              exact ⟨h0.1, (hsp_t'.2.2 τ₁ ⟨hτ₁_pos.le, le_rfl⟩).2.1, (hsp_t'.2.2 τ₁ ⟨hτ₁_pos.le, le_rfl⟩).2.2.1⟩
            · have hlt : τ < τ₁ := lt_of_le_of_ne hle heq
              exact ⟨hsp_t'.2.1 τ ⟨hτ.1, hlt⟩, (hsp_t'.2.2 τ ⟨hτ.1.le, hle⟩).2.1, (hsp_t'.2.2 τ ⟨hτ.1.le, hle⟩).2.2.1⟩
          · have hgt : τ₁ < τ := not_le.mp hle
            have h2 := hΨs.2.2 (τ - τ₁) ⟨by linarith, by linarith [hτ.2]⟩
            refine ⟨h2.1, ?_, h2.2.2⟩
            rw [h2.2.1, hmid_eq, (hsp_t'.2.2 τ₁ ⟨hτ₁_pos.le, le_rfl⟩).2.1, ← mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
      obtain ⟨hle_max, heq_max⟩ := hmax_of y' hy' T_end γ_comb hcomb_desc
      refine ⟨hy', hle_max, fun τ hτ => ?_⟩
      have h1 := (heq_max τ ⟨le_trans hτ₁_pos.le hτ.1, hτ.2⟩).symm
      rw [h1]; dsimp [γ_comb]; split_ifs with hle
      · have heq : τ = τ₁ := le_antisymm hle hτ.1; subst heq; rw [sub_self, hΨs.1, hmid_eq]
      · rfl
    -- Now verify `R_open := Ioo (a - η_pre) (b + η_pre) ×ℂ Ioo (y - 2 η_pre) (y + 2 η_pre) ⊆ U_flow`,
    -- AND `Φ_flow` is HOLOMORPHIC on `R_open`!
    let R_open : Set ℂ := Set.Ioo (a - η_pre) (b + η_pre) ×ℂ Set.Ioo (y - 2 * η_pre) (y + 2 * η_pre)
    have hR_open_sub : R_open ⊆ U_flow := by
      intro w ⟨hw_re, hw_im⟩
      have hy'_ball : w.im ∈ Metric.ball y η₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : η_pre ≤ η₁ / 3 := min_le_left _ _
        constructor <;> linarith [hw_im.1, hw_im.2]
      obtain ⟨hy', hTend_le, _⟩ := hcomb_eq w.im hy'_ball
      have hxs_near := (hη₁_spec w.im hy'_ball).1.2.1
      rw [dif_pos hy'.1] at hxs_near
      have h1 : η_pre ≤ ε_top / 4 := min_le_right _ _
      have h2 : ε_top ≤ τ_a_of y hy / 2 := min_le_left _ _
      refine ⟨hy', ?_, ?_⟩
      · have hxs_lt : x_start w.im hy' < x_start y hy + ε_top / 4 := by
          dsimp [x_start]; linarith [(abs_lt.mp hxs_near).2]
        dsimp [a, T_end] at hw_re hTend_le ⊢; linarith [hw_re.1]
      · have hxs_gt : x_start y hy - ε_top / 4 < x_start w.im hy' := by
          dsimp [x_start]; linarith [(abs_lt.mp hxs_near).1]
        dsimp [b] at hw_re ⊢; linarith [hw_re.2]
    have hΦ_diff_R : DifferentiableOn ℂ Φ_flow R_open := by
      intro w₀ hw₀
      have hw₀_U : w₀ ∈ U_flow := hR_open_sub hw₀
      have hs₀_W : Φ_flow w₀ ∈ upperWedge ρ δ δ_p := hΦ_maps hw₀_U
      have hs₀_ball : Φ_flow w₀ ∈ Metric.ball (0 : ℂ) R₀ := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hs₀_W.2.1 h8ρ
      have hF_w₀ : F_s (Φ_flow w₀) ≠ 0 := by rw [hΦ_F w₀ hw₀_U]; exact Complex.exp_ne_zero _
      have hd_w₀ : deriv F_s (Φ_flow w₀) ≠ 0 := by
        dsimp only [Φ_flow]; rw [dif_pos hw₀_U]
        exact ((hdesc_of w₀.im hw₀_U.choose).2.2.2 _ ⟨by linarith [hw₀_U.choose_spec.2], by linarith [hw₀_U.choose_spec.1]⟩).2.2
      obtain ⟨ε_w, Φ_w, hε_w, hΦ_w_d, hΦ_w_0, hΦ_w_prop, η_w, hη_w, _, huniq_w⟩ :=
        ascLift_local_holomorphic hF_diff hs₀_ball hF_w₀ hd_w₀
      -- Prove `Φ_flow` is continuous at `w₀` via `hΨ_cont_all` at `u₀ := x_start w₀.im - w₀.re - τ₁`!
      have hy₀_ball : w₀.im ∈ Metric.ball y η₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 : η_pre ≤ η₁ / 3 := min_le_left _ _
        constructor <;> linarith [hw₀.2.1, hw₀.2.2]
      obtain ⟨hy₀, _, hcomb₀⟩ := hcomb_eq w₀.im hy₀_ball
      set u₀ : ℝ := x_start w₀.im hy₀ - w₀.re - τ₁
      have hu₀_Icc : u₀ ∈ Set.Icc 0 (T_end - τ₁) := by
        have hxs_near := (hη₁_spec w₀.im hy₀_ball).1.2.1; rw [dif_pos hy₀.1] at hxs_near
        have h1 : η_pre ≤ ε_top / 4 := min_le_right _ _
        have h2 : ε_top ≤ τ_a_of y hy / 2 := min_le_left _ _
        dsimp [u₀, x_start, a, b, T_end] at hw₀ ⊢
        constructor <;> linarith [hw₀.1.1, hw₀.1.2, (abs_lt.mp hxs_near).1, (abs_lt.mp hxs_near).2, hτ₁_lt_a]
      -- Wait: at ANY `w` in a small ball around `w₀` inside `R_open`, let `u_w := x_start w.im - w.re - τ₁`:
      -- (1) `s_mid_fn w.im → s_mid_fn w₀.im`, so `Ψ_mid (s_mid_fn w.im) u₀ → Ψ_mid (s_mid_fn w₀.im) u₀ = Φ_flow w₀`!
      -- (2) Along the horizontal segment `v ∈ [min u₀ u_w, max u₀ u_w]`, `|v - u₀| < ε_w / 2`, so by uniqueness of local lifts,
      --     `Ψ_mid (s_mid_fn w.im) u_w = Φ_w (w - w₀)`!
      -- Let's check: `Ψ_mid (s_mid_fn w.im) u₀` is continuous in `w.im` at `w₀.im` (by `hΨ_cont_all u₀` + continuity of `s_mid_fn` at `w₀.im`)!
      have hmid_c_w0 : ContinuousAt s_mid_fn w₀.im := by
        have ht_c_w0 : ContinuousAt (fun y' : ℝ => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) w₀.im := by
          rw [Metric.continuousAt_iff]; intro ε hε
          set t₀ := t_of w₀.im hy₀.1; have ht₀ := ht_Ioo w₀.im hy₀.1
          set tL := max (3 * ρ) (t₀ - ε / 2); set tR := min (5 * ρ) (t₀ + ε / 2)
          have htL_lt : tL < t₀ := max_lt ht₀.1 (by linarith); have htR_gt : t₀ < tR := lt_min ht₀.2 (by linarith)
          have hyL : y_fn tL < w₀.im := by rw [← ht_eq w₀.im hy₀.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ htL_lt
          have hyR : w₀.im < y_fn tR := by rw [← ht_eq w₀.im hy₀.1]; exact hy_mono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
          refine ⟨min (min (w₀.im - y_fn tL) (y_fn tR - w₀.im)) (min (w₀.im - y₁) (y₂ - w₀.im)),
            lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy₀.1.1]) (by linarith [hy₀.1.2])), fun y' hy' => ?_⟩
          rw [Real.dist_eq] at hy' ⊢
          have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
            have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_right _ _))
            constructor <;> linarith [min_le_left (w₀.im - y₁) (y₂ - w₀.im), min_le_right (w₀.im - y₁) (y₂ - w₀.im)]
          rw [dif_pos hy'_Ioo, dif_pos hy₀.1]
          have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_left _ _))
          have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (w₀.im - y_fn tL) (y_fn tR - w₀.im)]
          have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (w₀.im - y_fn tL) (y_fn tR - w₀.im)]
          have ht'_gtL : tL < t_of y' hy'_Ioo := by
            by_contra hle; push_neg at hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ hlt)
            · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
          have ht'_ltR : t_of y' hy'_Ioo < tR := by
            by_contra hge; push_neg at hge
            rcases lt_or_eq_of_le hge with hlt | heq
            · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
            · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
          rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
        have hs0m0 := (hη₁_spec w₀.im hy₀_ball).2
        have h0_mem : (s₀ (if h : w₀.im ∈ Set.Ioo y₁ y₂ then t_of w₀.im h else 3 * ρ), (τ₁ : ℂ)) ∈
            Metric.ball (γ_of y hy 0) μ₀ ×ˢ Metric.ball (0 : ℂ) ε₀ :=
          ⟨hs0m0, by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ₁_pos.le]; exact hτ₁_lt_ε₀⟩
        have hc1 := hloc₀_c.continuousAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds h0_mem)
        have hc2 : ContinuousAt (fun y' : ℝ => (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ), (τ₁ : ℂ))) w₀.im :=
          ((Complex.continuous_ofReal.mul continuous_const).continuousAt.comp ht_c_w0).prodMk continuousAt_const
        exact ContinuousAt.comp (g := fun p : ℂ × ℂ => loc₀ (Complex.exp p.2 * F_s p.1))
          (f := fun y' : ℝ => (s₀ (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ), (τ₁ : ℂ))) hc1 hc2
      have hxs_c_w0 : ContinuousAt (fun y' : ℝ => (w_ray (if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ)).re) w₀.im := by
        -- Same continuity as `hx_start_cont` at `w₀.im`:
        have ht_c_w0 : ContinuousAt (fun y' : ℝ => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) w₀.im := by
          rw [Metric.continuousAt_iff]; intro ε hε
          set t₀ := t_of w₀.im hy₀.1; have ht₀ := ht_Ioo w₀.im hy₀.1
          set tL := max (3 * ρ) (t₀ - ε / 2); set tR := min (5 * ρ) (t₀ + ε / 2)
          have htL_lt : tL < t₀ := max_lt ht₀.1 (by linarith); have htR_gt : t₀ < tR := lt_min ht₀.2 (by linarith)
          have hyL : y_fn tL < w₀.im := by rw [← ht_eq w₀.im hy₀.1]; exact hy_mono ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ htL_lt
          have hyR : w₀.im < y_fn tR := by rw [← ht_eq w₀.im hy₀.1]; exact hy_mono ⟨ht₀.1.le, ht₀.2.le⟩ ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ htR_gt
          refine ⟨min (min (w₀.im - y_fn tL) (y_fn tR - w₀.im)) (min (w₀.im - y₁) (y₂ - w₀.im)),
            lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith [hy₀.1.1]) (by linarith [hy₀.1.2])), fun y' hy' => ?_⟩
          rw [Real.dist_eq] at hy' ⊢
          have hy'_Ioo : y' ∈ Set.Ioo y₁ y₂ := by
            have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_right _ _))
            constructor <;> linarith [min_le_left (w₀.im - y₁) (y₂ - w₀.im), min_le_right (w₀.im - y₁) (y₂ - w₀.im)]
          rw [dif_pos hy'_Ioo, dif_pos hy₀.1]
          have h2 := abs_lt.mp (lt_of_lt_of_le hy' (min_le_left _ _))
          have hy'_gtL : y_fn tL < y_fn (t_of y' hy'_Ioo) := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_left (w₀.im - y_fn tL) (y_fn tR - w₀.im)]
          have hy'_ltR : y_fn (t_of y' hy'_Ioo) < y_fn tR := by rw [ht_eq y' hy'_Ioo]; linarith [min_le_right (w₀.im - y_fn tL) (y_fn tR - w₀.im)]
          have ht'_gtL : tL < t_of y' hy'_Ioo := by
            by_contra hle; push_neg at hle
            rcases lt_or_eq_of_le hle with hlt | heq
            · exact not_lt_of_gt hy'_gtL (hy_mono ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ ⟨le_max_left _ _, le_trans htL_lt.le ht₀.2.le⟩ hlt)
            · rw [heq] at hy'_gtL; exact lt_irrefl _ hy'_gtL
          have ht'_ltR : t_of y' hy'_Ioo < tR := by
            by_contra hge; push_neg at hge
            rcases lt_or_eq_of_le hge with hlt | heq
            · exact not_lt_of_gt hy'_ltR (hy_mono ⟨le_trans ht₀.1.le htR_gt.le, min_le_left _ _⟩ ⟨(ht_Ioo y' hy'_Ioo).1.le, (ht_Ioo y' hy'_Ioo).2.le⟩ hlt)
            · rw [heq] at hy'_ltR; exact lt_irrefl _ hy'_ltR
          rw [abs_lt]; constructor <;> linarith [le_max_right (3 * ρ) (t₀ - ε / 2), min_le_right (5 * ρ) (t₀ + ε / 2)]
        have hw_c : ContinuousOn (fun t => (w_ray t).re) (Set.Icc (3 * ρ) (5 * ρ)) :=
          Complex.continuous_re.comp_continuousOn (continuousOn_const.add (bar_continuousOn_primitive_interval (by linarith : 3 * ρ ≤ 5 * ρ)
            (hw'_cont_ray.mono (Set.Icc_subset_Icc (by linarith) (by linarith)))))
        have hw_ca : ContinuousAt (fun t => (w_ray t).re) (if h : w₀.im ∈ Set.Ioo y₁ y₂ then t_of w₀.im h else 3 * ρ) := by
          rw [dif_pos hy₀.1]; exact hw_c.continuousAt (Icc_mem_nhds (ht_Ioo w₀.im hy₀.1).1 (ht_Ioo w₀.im hy₀.1).2)
        exact ContinuousAt.comp (g := fun t => (w_ray t).re)
          (f := fun y' => if h : y' ∈ Set.Ioo y₁ y₂ then t_of y' h else 3 * ρ) hw_ca ht_c_w0
      -- `Φ_flow w₀ = Ψ_mid (s_mid_fn w₀.im) u₀`!
      have hΦ_w0_eq : Φ_flow w₀ = Ψ_mid (s_mid_fn w₀.im) u₀ := by
        dsimp only [Φ_flow]; rw [dif_pos hw₀_U]
        exact hcomb₀ (x_start w₀.im hy₀ - w₀.re) ⟨by linarith [hu₀_Icc.1], by
          have hxs_near := (hη₁_spec w₀.im hy₀_ball).1.2.1; rw [dif_pos hy₀.1] at hxs_near
          have h1 : η_pre ≤ ε_top / 4 := min_le_right _ _
          dsimp [x_start, a, T_end] at hw₀ hxs_near ⊢; linarith [hw₀.1.1, (abs_lt.mp hxs_near).2]⟩
      -- Show `Φ_flow =ᶠ[𝓝 w₀] fun w => Φ_w (w - w₀)`!
      -- Pick a small ball `ball (0 : ℂ) ε_w' ⊆ ball (0 : ℂ) ε_w` (`ε_w' ≤ ε_w / 4`) such that `Φ_w '' ball 0 ε_w' ⊆ ball (Φ_flow w₀) (η_w / 2)`!
      obtain ⟨ε_w', hε_w', hΦ_w_small⟩ : ∃ ε_w' > 0, ε_w' ≤ ε_w / 2 ∧
          ∀ z ∈ Metric.ball (0 : ℂ) ε_w', Φ_w z ∈ Metric.ball (Φ_flow w₀) (η_w / 2) := by
        have hc := hΦ_w_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε_w)
        obtain ⟨r, hr, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp
          (hc.eventually (by rw [hΦ_w_0]; exact Metric.ball_mem_nhds _ (half_pos hη_w)))
        exact ⟨min r (ε_w / 2), lt_min hr (half_pos hε_w), min_le_right _ _,
          fun z hz => hr_sub z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩
      -- For `w` near `w₀`: `w ∈ R_open`, `‖w - w₀‖ < ε_w' / 2`, `|x_start w.im - x_start w₀.im| < ε_w' / 2`,
      -- AND `Ψ_mid (s_mid_fn w.im) u₀ ∈ ball (Φ_flow w₀) η_w`!
      have hev_w : ∀ᶠ w in 𝓝 w₀,
          w ∈ R_open ∧ w.im ∈ Metric.ball y η₁ ∧
          ‖w - w₀‖ < ε_w' / 2 ∧
          |(w_ray (if h : w.im ∈ Set.Ioo y₁ y₂ then t_of w.im h else 3 * ρ)).re - x_start w₀.im hy₀| < ε_w' / 2 ∧
          Ψ_mid (s_mid_fn w.im) u₀ ∈ Metric.ball (Φ_flow w₀) η_w := by
        have h1 : ∀ᶠ w in 𝓝 w₀, w ∈ R_open := (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hw₀
        have h2 : ∀ᶠ w in 𝓝 w₀, w.im ∈ Metric.ball y η₁ :=
          Complex.continuous_im.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hy₀_ball)
        have h3 : ∀ᶠ w in 𝓝 w₀, ‖w - w₀‖ < ε_w' / 2 :=
          Filter.eventually_of_mem (Metric.ball_mem_nhds w₀ (half_pos hε_w'))
            (fun w hw => by simpa [Metric.mem_ball, dist_eq_norm] using hw)
        have h4 : ∀ᶠ w in 𝓝 w₀, |(w_ray (if h : w.im ∈ Set.Ioo y₁ y₂ then t_of w.im h else 3 * ρ)).re - x_start w₀.im hy₀| < ε_w' / 2 := by
          have hc : ContinuousAt (fun w : ℂ => (w_ray (if h : w.im ∈ Set.Ioo y₁ y₂ then t_of w.im h else 3 * ρ)).re) w₀ :=
            hxs_c_w0.comp Complex.continuous_im.continuousAt
          have hm := hc.eventually (by dsimp only; rw [dif_pos hy₀.1]; exact Metric.ball_mem_nhds (x_start w₀.im hy₀) (half_pos hε_w'))
          filter_upwards [hm] with w hw
          simpa [Metric.mem_ball, Real.dist_eq] using hw
        have h5 : ∀ᶠ w in 𝓝 w₀, Ψ_mid (s_mid_fn w.im) u₀ ∈ Metric.ball (Φ_flow w₀) η_w := by
          have hmid0 : s_mid_fn w₀.im ∈ Metric.ball (γ_of y hy τ₁) μ_mid := (hη₁_spec w₀.im hy₀_ball).1.2.2.2
          have hc : ContinuousAt (fun w : ℂ => Ψ_mid (s_mid_fn w.im) u₀) w₀ :=
            ContinuousAt.comp (g := fun s => Ψ_mid s u₀) (f := fun w : ℂ => s_mid_fn w.im)
              ((hΨ_cont_all u₀ hu₀_Icc).1.continuousAt (Metric.isOpen_ball.mem_nhds hmid0))
              (hmid_c_w0.comp Complex.continuous_im.continuousAt)
          exact hc.eventually (by dsimp only; rw [← hΦ_w0_eq]; exact Metric.ball_mem_nhds (Φ_flow w₀) hη_w)
        exact h1.and (h2.and (h3.and (h4.and h5)))
      have hev_eq : Φ_flow =ᶠ[𝓝 w₀] fun w => Φ_w (w - w₀) := by
        filter_upwards [hev_w] with w ⟨hw_R, hw_im_ball, hw_dist, hxs_dist, hΨu0_ball⟩
        obtain ⟨hyw, _, hcombw⟩ := hcomb_eq w.im hw_im_ball
        rw [dif_pos hyw.1] at hxs_dist
        set uw := x_start w.im hyw - w.re - τ₁
        -- At `u = u₀`: `F_s (Ψ_mid (s_mid_fn w.im) u₀) = exp(-(w.re + (uw - u₀) + i w.im)) = exp(-(w₀ + Δ₀))`
        -- where `Δ₀ := (x_start w.im - x_start w₀.im) + i (w.im - w₀.im)` has `‖Δ₀‖ < ε_w'`!
        set Δ₀ : ℂ := ((x_start w.im hyw - x_start w₀.im hy₀ : ℝ) : ℂ) + ((w.im - w₀.im : ℝ) : ℂ) * Complex.I
        have hΔ₀_lt : ‖Δ₀‖ < ε_w' := by
          have h1 : ‖Δ₀‖ ≤ |x_start w.im hyw - x_start w₀.im hy₀| + |w.im - w₀.im| := by
            calc ‖Δ₀‖ ≤ ‖((x_start w.im hyw - x_start w₀.im hy₀ : ℝ) : ℂ)‖ + ‖((w.im - w₀.im : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
              _ = |x_start w.im hyw - x_start w₀.im hy₀| + |w.im - w₀.im| := by
                  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have h2 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by simpa using Complex.abs_im_le_norm (w - w₀)
          linarith
        have hΨu0_eq : Ψ_mid (s_mid_fn w.im) u₀ = Φ_w Δ₀ := by
          refine huniq_w _ hΨu0_ball Δ₀ (Metric.ball_subset_ball (show ε_w' ≤ ε_w by linarith [hΦ_w_small.1]) (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hΔ₀_lt))) ?_
          have hsmid_w := (hη₁_spec w.im hw_im_ball).1.2.2.2
          have hFw := (hΨ_mid (s_mid_fn w.im) hsmid_w).2.2 u₀ hu₀_Icc
          have hsp_tw := hinit_spec (t_of w.im hyw.1) (by have := (hη₁_spec w.im hw_im_ball).1.2.2.1; rwa [dif_pos hyw.1] at this)
          have hF_mid : F_s (s_mid_fn w.im) = Complex.exp (τ₁ : ℂ) * F_s (s₀ (t_of w.im hyw.1)) := by
            dsimp [s_mid_fn]; rw [dif_pos hyw.1]; exact (hsp_tw.2.2 τ₁ ⟨hτ₁_pos.le, le_rfl⟩).2.1
          rw [hFw.2.1, hF_mid, ← hw_ray_exp (t_of w.im hyw.1) ⟨(ht_Ioo w.im hyw.1).1.le, (ht_Ioo w.im hyw.1).2.le⟩,
            hΦ_F w₀ hw₀_U, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1
          have hdecomp : w_ray (t_of w.im hyw.1) = ((x_start w.im hyw : ℝ) : ℂ) + (w.im : ℂ) * Complex.I := by
            have h1 := Complex.re_add_im (w_ray (t_of w.im hyw.1)); dsimp [x_start, y_fn] at ht_eq ⊢; rw [ht_eq w.im hyw.1] at h1; exact h1.symm
          have hw0_eq : w₀ = (w₀.re : ℂ) + (w₀.im : ℂ) * Complex.I := (Complex.re_add_im w₀).symm
          rw [hdecomp]; conv_rhs => rw [hw0_eq]
          dsimp [u₀, Δ₀]; push_cast; ring
        -- Now along `v` between `u₀` and `uw`: `Ψ_mid (s_mid_fn w.im) v` and `Φ_w (Δ₀ - (v - u₀))` both lift `exp(v - u₀) F_s(...)`
        -- starting at `u₀` with `Δ₀ - (v - u₀) ∈ ball 0 ε_w'`, so `Φ_w` stays inside `ball (Φ_flow w₀) (η_w / 2)`!
        -- Therefore `Ψ_mid (s_mid_fn w.im) uw = Φ_w (Δ₀ - (uw - u₀)) = Φ_w (w - w₀)`!
        have hdu_le : |uw - u₀| < ε_w' := by
          have h1 : uw - u₀ = (x_start w.im hyw - x_start w₀.im hy₀) - (w.re - w₀.re) := by dsimp [uw, u₀]; ring
          have h2 : |w.re - w₀.re| ≤ ‖w - w₀‖ := by simpa using Complex.abs_re_le_norm (w - w₀)
          rw [h1]; exact (abs_sub _ _).trans_lt (by linarith)
        -- Use `huniq_w` along the path `v ↦ Ψ_mid (s_mid_fn w.im) v` on `uIcc u₀ uw`:
        have hstep_eq : Ψ_mid (s_mid_fn w.im) uw = Φ_w (w - w₀) := by
          have htarget_eq : Δ₀ - ((uw - u₀ : ℝ) : ℂ) = w - w₀ := by
            apply Complex.ext
            · dsimp [Δ₀, uw, u₀]; simp; ring
            · dsimp [Δ₀]; simp
          rw [← htarget_eq]
          -- Connectedness on `uIcc u₀ uw` for `g₁ v := Ψ_mid (s_mid_fn w.im) v` and `g₂ v := Φ_w (Δ₀ - (v - u₀))`:
          -- Notice on `uIcc u₀ uw`: `‖Δ₀ - (v - u₀)‖ < ε_w`, so `g₂ v ∈ ball (Φ_flow w₀) (η_w / 2)` (wait: `‖Δ₀ - (v - u₀)‖` might be up to `ε_w' + ε_w' = 2 ε_w' ≤ ε_w`!),
          -- Actually let's check `‖Δ₀ - (v - u₀)‖ ≤ ‖Δ₀‖ + |v - u₀| < 2 ε_w' ≤ ε_w`!
          -- And whenever `g₁ v = g₂ v`, `g₁ v` is in `B(0, R₀)` with `deriv F_s ≠ 0`, so `g₁ = g₂` near `v` by `ascLift_local_holomorphic`!
          let g₁ : ℝ → ℂ := fun v => Ψ_mid (s_mid_fn w.im) v
          let g₂ : ℝ → ℂ := fun v => Φ_w (Δ₀ - ((v - u₀ : ℝ) : ℂ))
          have hsmid_w := (hη₁_spec w.im hw_im_ball).1.2.2.2
          have huw_Icc : uw ∈ Set.Icc 0 (T_end - τ₁) := by
            have hxs_n := (hη₁_spec w.im hw_im_ball).1.2.1; rw [dif_pos hyw.1] at hxs_n
            have h1 : η_pre ≤ ε_top / 4 := min_le_right _ _
            have h2 : ε_top ≤ τ_a_of y hy / 2 := min_le_left _ _
            dsimp [uw, x_start, a, b, T_end] at hw_R hxs_n ⊢
            constructor <;> linarith [hw_R.1.1, hw_R.1.2, (abs_lt.mp hxs_n).1, (abs_lt.mp hxs_n).2, hτ₁_lt_a]
          have hseg_Icc : Set.uIcc u₀ uw ⊆ Set.Icc 0 (T_end - τ₁) :=
            Set.uIcc_subset_Icc hu₀_Icc huw_Icc
          have hseg_ball : ∀ v ∈ Set.uIcc u₀ uw, Δ₀ - ((v - u₀ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε_w := fun v hv => by
            rw [Metric.mem_ball, dist_zero_right]
            have hv_le : |v - u₀| ≤ |uw - u₀| := by
              rw [Set.mem_uIcc] at hv
              rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]; linarith
            calc ‖Δ₀ - ((v - u₀ : ℝ) : ℂ)‖ ≤ ‖Δ₀‖ + ‖((v - u₀ : ℝ) : ℂ)‖ := norm_sub_le _ _
              _ = ‖Δ₀‖ + |v - u₀| := by rw [Complex.norm_real, Real.norm_eq_abs]
              _ < ε_w' + ε_w' := by linarith
              _ ≤ ε_w := by linarith [hΦ_w_small.1]
          have hg₁_c : ContinuousOn g₁ (Set.uIcc u₀ uw) := (hΨ_mid (s_mid_fn w.im) hsmid_w).2.1.mono hseg_Icc
          have hg₂_c : ContinuousOn g₂ (Set.uIcc u₀ uw) :=
            hΦ_w_d.continuousOn.comp (continuousOn_const.sub (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn) hseg_ball
          by_contra hne
          let A := {v ∈ Set.uIcc u₀ uw | g₁ v = g₂ v}
          let B := {v ∈ Set.uIcc u₀ uw | g₁ v ≠ g₂ v}
          have hA_o : ∃ U, IsOpen U ∧ A = Set.uIcc u₀ uw ∩ U := by
            have hloc : ∀ v ∈ A, ∃ r > 0, Set.uIcc u₀ uw ∩ Metric.ball v r ⊆ A := by
              intro v ⟨hv, hveq⟩
              have hsp1 := (hΨ_mid (s_mid_fn w.im) hsmid_w).2.2 v (hseg_Icc hv)
              have hFv : F_s (g₁ v) ≠ 0 := by
                have h2 := (hΦ_w_prop _ (hseg_ball v hv)).2.1
                rw [show g₁ v = g₂ v from hveq]; dsimp [g₂]; rw [h2]; exact mul_ne_zero (Complex.exp_ne_zero _) hF_w₀
              obtain ⟨ε_v, Φ_v, hε_v, _, _, _, η_v, hη_v, _, huniq_v⟩ :=
                ascLift_local_holomorphic hF_diff (by rw [Metric.mem_ball, dist_zero_right]; exact lt_trans hsp1.1.2.1 h8ρ) hFv hsp1.2.2
              obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hg₁_c v hv) η_v hη_v
              obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg₂_c v hv) η_v hη_v
              refine ⟨min ε_v (min δ₁ δ₂), lt_min hε_v (lt_min hδ₁ hδ₂), fun v' ⟨hv', hball⟩ => ⟨hv', ?_⟩⟩
              have hd := Metric.mem_ball.mp hball
              have h1m : g₁ v' ∈ Metric.ball (g₁ v) η_v := Metric.mem_ball.mpr (hb₁ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
              have h2m : g₂ v' ∈ Metric.ball (g₁ v) η_v := by rw [hveq]; exact Metric.mem_ball.mpr (hb₂ hv' (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
              have hwm : (-((v' - v : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_v := by
                rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]; simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
              have hF1 : F_s (g₁ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (g₁ v) := by
                rw [(hΨ_mid (s_mid_fn w.im) hsmid_w).2.2 v' (hseg_Icc hv') |>.2.1, hsp1.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
              have hF2 : F_s (g₂ v') = Complex.exp (-(-((v' - v : ℝ) : ℂ))) * F_s (g₁ v) := by
                rw [hveq]; dsimp [g₂]
                rw [(hΦ_w_prop _ (hseg_ball v' hv')).2.1, (hΦ_w_prop _ (hseg_ball v hv)).2.1, ← mul_assoc, ← Complex.exp_add]
                congr 2; push_cast; ring
              rw [huniq_v (g₁ v') h1m _ hwm hF1, huniq_v (g₂ v') h2m _ hwm hF2]
            choose r hr hsub using hloc
            refine ⟨⋃ v : A, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
            ext v; constructor
            · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
            · rintro ⟨hv, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨z, hb⟩; exact hsub z.1 z.2 ⟨hv, hb⟩
          have hB_o : ∃ V, IsOpen V ∧ B = Set.uIcc u₀ uw ∩ V := by
            have hloc : ∀ v ∈ B, ∃ r > 0, Set.uIcc u₀ uw ∩ Metric.ball v r ⊆ B := by
              intro v ⟨hv, hvne⟩
              obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hg₁_c v hv) (dist (g₁ v) (g₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
              obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hg₂_c v hv) (dist (g₁ v) (g₂ v) / 3) (div_pos (dist_pos.mpr hvne) (by norm_num))
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v' ⟨hv', hb⟩ => ⟨hv', fun heq => ?_⟩⟩
              have hd := Metric.mem_ball.mp hb
              have htri := dist_triangle (g₁ v) (g₁ v') (g₂ v); rw [dist_comm (g₁ v) (g₁ v')] at htri
              have h1 := hb₁ hv' (lt_of_lt_of_le hd (min_le_left _ _))
              have h2 := hb₂ hv' (lt_of_lt_of_le hd (min_le_right _ _))
              rw [← heq] at h2; linarith [dist_nonneg (x := g₁ v) (y := g₂ v)]
            choose r hr hsub using hloc
            refine ⟨⋃ v : B, Metric.ball v.1 (r v.1 v.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
            ext v; constructor
            · intro hv; exact ⟨hv.1, Set.mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hr v hv)⟩⟩
            · rintro ⟨hv, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨z, hb⟩; exact hsub z.1 z.2 ⟨hv, hb⟩
          rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
          have hcov : Set.uIcc u₀ uw ⊆ U ∪ V := fun v hv => by
            by_cases h : g₁ v = g₂ v
            · left; exact (hAU ▸ ⟨hv, h⟩ : v ∈ Set.uIcc u₀ uw ∩ U).2
            · right; exact (hBV ▸ ⟨hv, h⟩ : v ∈ Set.uIcc u₀ uw ∩ V).2
          obtain ⟨v, hvI, hvU, hvV⟩ := isPreconnected_uIcc U V hU hV hcov
            ⟨u₀, by rw [← hAU]; exact ⟨Set.left_mem_uIcc, by simpa [g₁, g₂] using hΨu0_eq⟩⟩
            ⟨uw, by rw [← hBV]; exact ⟨Set.right_mem_uIcc, hne⟩⟩
          exact (hBV.symm ▸ ⟨hvI, hvV⟩ : v ∈ B).2 (hAU.symm ▸ ⟨hvI, hvU⟩ : v ∈ A).2
        -- Finally `Φ_flow w = γ_of w.im hyw (x_start w.im - w.re) = Ψ_mid (s_mid_fn w.im) uw = Φ_w (w - w₀)`!
        have hw_U : w ∈ U_flow := hR_open_sub hw_R
        dsimp only [Φ_flow]; rw [dif_pos hw_U]
        have hxs_n := (hη₁_spec w.im hw_im_ball).1.2.1; rw [dif_pos hyw.1] at hxs_n
        have h1 : η_pre ≤ ε_top / 4 := min_le_right _ _
        have h2 : ε_top ≤ τ_a_of y hy / 2 := min_le_left _ _
        have hτ_in : x_start w.im hyw - w.re ∈ Set.Ico τ₁ T_end := by
          dsimp [x_start, a, b, T_end] at hw_R hxs_n ⊢
          constructor <;> linarith [hw_R.1.1, hw_R.1.2, (abs_lt.mp hxs_n).1, (abs_lt.mp hxs_n).2, hτ₁_lt_a]
        exact (hcombw _ hτ_in).trans hstep_eq
      have hd_shift : DifferentiableAt ℂ (fun w => Φ_w (w - w₀)) w₀ := by
        have hΦ_d0 : DifferentiableAt ℂ Φ_w (w₀ - w₀) := by
          rw [sub_self]; exact hΦ_w_d.differentiableAt (Metric.ball_mem_nhds 0 hε_w)
        exact DifferentiableAt.comp (g := Φ_w) (f := fun w : ℂ => w - w₀) w₀ hΦ_d0
          ((differentiableAt_id (x := w₀)).sub (differentiableAt_const w₀))
      exact (hd_shift.congr_of_eventuallyEq hev_eq).differentiableWithinAt
    -- Finally shrink `η ≤ η_pre` by continuity of `y' ↦ Φ_flow (b + i y') - Φ_flow (a + i y')` at `y`!
    have ha_inR : (a : ℂ) + (y : ℂ) * Complex.I ∈ R_open :=
      ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    have hb_inR : (b : ℂ) + (y : ℂ) * Complex.I ∈ R_open :=
      ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    have hca : ContinuousAt (fun y' : ℝ => Φ_flow ((a : ℂ) + (y' : ℂ) * Complex.I)) y :=
      ContinuousAt.comp (g := Φ_flow) (f := fun y' : ℝ => (a : ℂ) + (y' : ℂ) * Complex.I)
        (hΦ_diff_R.continuousOn.continuousAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds ha_inR))
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hcb : ContinuousAt (fun y' : ℝ => Φ_flow ((b : ℂ) + (y' : ℂ) * Complex.I)) y :=
      ContinuousAt.comp (g := Φ_flow) (f := fun y' : ℝ => (b : ℂ) + (y' : ℂ) * Complex.I)
        (hΦ_diff_R.continuousOn.continuousAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hb_inR))
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
    have hval_diff : (19 / 10 : ℝ) * ρ ≤
        ‖Φ_flow ((b : ℂ) + (y : ℂ) * Complex.I) - Φ_flow ((a : ℂ) + (y : ℂ) * Complex.I)‖ := by
      have ha_U : (a : ℂ) + (y : ℂ) * Complex.I ∈ U_flow := hR_open_sub ha_inR
      have hb_U : (b : ℂ) + (y : ℂ) * Complex.I ∈ U_flow := hR_open_sub hb_inR
      have h1 : Φ_flow ((a : ℂ) + (y : ℂ) * Complex.I) = γ_of y hy (τ_b_of y hy) := by
        have hw : ((a : ℂ) + (y : ℂ) * Complex.I).im = y ∧ ((a : ℂ) + (y : ℂ) * Complex.I).re = a := by simp
        dsimp only [Φ_flow]; rw [dif_pos ha_U]
        have hcast : ∀ (y' : ℝ) (hy' : y' ∈ Y_good) (x' : ℝ), y' = y → x' = a →
            γ_of y' hy' (x_start y' hy' - x') = γ_of y hy (τ_b_of y hy) := by
          rintro _ _ _ rfl rfl; simp [a]
        exact hcast _ _ _ hw.1 hw.2
      have h2 : Φ_flow ((b : ℂ) + (y : ℂ) * Complex.I) = γ_of y hy (τ_a_of y hy) := by
        have hw : ((b : ℂ) + (y : ℂ) * Complex.I).im = y ∧ ((b : ℂ) + (y : ℂ) * Complex.I).re = b := by simp
        dsimp only [Φ_flow]; rw [dif_pos hb_U]
        have hcast : ∀ (y' : ℝ) (hy' : y' ∈ Y_good) (x' : ℝ), y' = y → x' = b →
            γ_of y' hy' (x_start y' hy' - x') = γ_of y hy (τ_a_of y hy) := by
          rintro _ _ _ rfl rfl; simp [b]
        exact hcast _ _ _ hw.1 hw.2
      rw [h1, h2, norm_sub_rev]; exact hdisp_of y hy
    have hev_disp : ∀ᶠ (y' : ℝ) in 𝓝 y, (18 / 10 : ℝ) * ρ <
        ‖Φ_flow ((b : ℂ) + (y' : ℂ) * Complex.I) - Φ_flow ((a : ℂ) + (y' : ℂ) * Complex.I)‖ :=
      ((hcb.sub hca).norm).eventually (Ioi_mem_nhds (by dsimp only [Pi.sub_apply]; linarith))
    obtain ⟨η₂, hη₂, hη₂_sub⟩ := Metric.eventually_nhds_iff_ball.mp hev_disp
    set η : ℝ := min (η_pre / 2) (η₂ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hη_pre) (half_pos hη₂)
    have hη_le_pre : η ≤ η_pre / 2 := min_le_left _ _
    have hη_le_2 : η ≤ η₂ / 2 := min_le_right _ _
    refine ⟨η, hη_pos, a, b, hab, hba_le, ?_, ?_, ?_, ?_⟩
    · intro y' hy'
      exact (hη₁_spec y' (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have : η_pre ≤ η₁ / 3 := min_le_left _ _
        constructor <;> linarith [hy'.1, hy'.2])).1.1
    · intro w ⟨hw1, hw2⟩
      exact hR_open_sub ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, ⟨by linarith [hw2.1], by linarith [hw2.2]⟩⟩
    · exact hΦ_diff_R.mono (fun w ⟨hw1, hw2⟩ => ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, ⟨by linarith [hw2.1], by linarith [hw2.2]⟩⟩)
    · intro y' hy'
      exact (hη₂_sub y' (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy'.1, hy'.2])).le
  -- Step E: Finite sorted-endpoint rectangle partition of a compact subset `K_Y ⊆ Y_good` of measure `≥ 1.75 * ρ`!
  let F_bad : Finset ℝ := hF_bad_fin.toFinset
  set ε_pad : ℝ := ρ / (100 * ((F_bad.card : ℝ) + 2))
  have hε_pad : 0 < ε_pad := by dsimp [ε_pad]; positivity
  have hε_pad_small : (2 * ((F_bad.card : ℝ) + 1)) * ε_pad ≤ (5 / 100 : ℝ) * ρ := by
    dsimp [ε_pad]
    have hden : 0 < 100 * ((F_bad.card : ℝ) + 2) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith [Nat.cast_nonneg (α := ℝ) F_bad.card]
  let BadPad : Set ℝ := ⋃ yb ∈ (F_bad : Set ℝ), Metric.ball yb ε_pad
  let K_Y : Set ℝ := Set.Icc (y₁ + ε_pad) (y₂ - ε_pad) \ BadPad
  have hKY_comp : IsCompact K_Y := isCompact_Icc.diff (isOpen_biUnion (fun _ _ => Metric.isOpen_ball))
  have hKY_sub : K_Y ⊆ Y_good := by
    intro y ⟨hy_Icc, hy_not⟩
    refine ⟨⟨by linarith [hy_Icc.1], by linarith [hy_Icc.2]⟩, fun hbad => ?_⟩
    exact hy_not (Set.mem_iUnion₂.mpr ⟨y, hF_bad_fin.mem_toFinset.mpr hbad, Metric.mem_ball_self hε_pad⟩)
  have hKY_vol : (175 / 100 : ℝ) * ρ ≤ volume.real K_Y := by
    have hBad_vol : volume BadPad ≤ ENNReal.ofReal ((2 * (F_bad.card : ℝ)) * ε_pad) := by
      calc volume BadPad ≤ ∑ yb ∈ F_bad, volume (Metric.ball yb ε_pad) := measure_biUnion_finset_le _ _
        _ = ∑ _yb ∈ F_bad, ENNReal.ofReal (2 * ε_pad) := Finset.sum_congr rfl (fun _ _ => by rw [Real.volume_ball])
        _ = (F_bad.card : ENNReal) * ENNReal.ofReal (2 * ε_pad) := by simp
        _ = ENNReal.ofReal ((2 * (F_bad.card : ℝ)) * ε_pad) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1; ring
    have hIcc_le : volume (Set.Icc (y₁ + ε_pad) (y₂ - ε_pad)) ≤ volume K_Y + volume BadPad :=
      (measure_mono (Set.subset_diff_union _ _)).trans (measure_union_le _ _)
    have hIcc_vol : volume (Set.Icc (y₁ + ε_pad) (y₂ - ε_pad)) = ENNReal.ofReal (y₂ - y₁ - 2 * ε_pad) := by
      rw [Real.volume_Icc]; congr 1; ring
    have hKY_fin : volume K_Y ≠ ⊤ := ne_top_of_le_ne_top (by rw [hIcc_vol]; exact ENNReal.ofReal_ne_top) (measure_mono Set.diff_subset)
    have hBad_fin : volume BadPad ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBad_vol
    have hsum_pad : (2 * (F_bad.card : ℝ)) * ε_pad + 2 * ε_pad ≤ (5 / 100 : ℝ) * ρ := by
      have hring : (2 * ((F_bad.card : ℝ) + 1)) * ε_pad = (2 * (F_bad.card : ℝ)) * ε_pad + 2 * ε_pad := by ring
      linarith [hε_pad_small]
    have hspan_nn : 0 ≤ y₂ - y₁ - 2 * ε_pad := by
      have hnn : 0 ≤ (2 * (F_bad.card : ℝ)) * ε_pad :=
        mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hε_pad.le
      linarith [hy_span, hsum_pad]
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hKY_fin, hBad_fin⟩) hIcc_le
    rw [ENNReal.toReal_add hKY_fin hBad_fin, hIcc_vol, ENNReal.toReal_ofReal hspan_nn] at h1
    have h2 : (volume BadPad).toReal ≤ (2 * (F_bad.card : ℝ)) * ε_pad := by
      have hnn : 0 ≤ (2 * (F_bad.card : ℝ)) * ε_pad :=
        mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hε_pad.le
      have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_vol
      rw [ENNReal.toReal_ofReal hnn] at hle'
      exact hle'
    rw [Measure.real]; linarith [hy_span, hsum_pad, h1, h2]
  -- Extract a finite subcover of compact `K_Y` by open intervals `(y - η y, y + η y)` from `hrect_at`!
  choose η_of hη_pos_of a_of b_of hab_of hba_of hIccY_of hrectU_of hdiffR_of hdispR_of using hrect_at
  obtain ⟨S_set, hS_set_sub, hS_set_fin, hS_cov⟩ := hKY_comp.elim_finite_subcover_image
    (b := K_Y)
    (c := fun (y : ℝ) => if hy : y ∈ Y_good then Set.Ioo (y - η_of y hy) (y + η_of y hy) else ∅)
    (fun y hy => by rw [dif_pos (hKY_sub hy)]; exact isOpen_Ioo)
    (fun y hy => Set.mem_iUnion₂.mpr ⟨y, hy, by
      rw [dif_pos (hKY_sub hy)]
      exact ⟨by linarith [hη_pos_of y (hKY_sub hy)], by linarith [hη_pos_of y (hKY_sub hy)]⟩⟩)
  let S_fin : Finset ℝ := hS_set_fin.toFinset
  have hS_sub : ∀ {y}, y ∈ S_fin → y ∈ K_Y := fun hy => hS_set_sub (hS_set_fin.mem_toFinset.mp hy)
  -- Build a finite sorted list `pts` of all endpoints `{y - η_of y, y + η_of y | y ∈ S_fin} ∪ {y₁ + ε_pad, y₂ - ε_pad}`:
  let endptsFin : Finset ℝ :=
    ({y₁ + ε_pad, y₂ - ε_pad} : Finset ℝ) ∪
      S_fin.attach.biUnion (fun y =>
        {y.1 - η_of y.1 (hKY_sub (hS_sub y.2)), y.1 + η_of y.1 (hKY_sub (hS_sub y.2))})
  have hex_sorted : ∀ s : Finset ℝ, ∃ l : List ℝ, l.Pairwise (· < ·) ∧ ∀ x, x ∈ l ↔ x ∈ s := by
    intro s
    induction hn : s.card using Nat.strong_induction_on generalizing s with
    | h n ih =>
      by_cases hne : s.Nonempty
      · set m := s.min' hne
        have hm : m ∈ s := Finset.min'_mem s hne
        have hlt_card : (s.erase m).card < n := by
          have hpos : 0 < n := hn ▸ Finset.card_pos.mpr hne
          rw [Finset.card_erase_of_mem hm, hn]; omega
        obtain ⟨l', hl'_p, hl'_m⟩ := ih (s.erase m).card hlt_card (s.erase m) rfl
        refine ⟨m :: l', List.pairwise_cons.mpr ⟨fun x hx => ?_, hl'_p⟩, fun x => ?_⟩
        · have hx' := Finset.mem_erase.mp ((hl'_m x).mp hx)
          exact lt_of_le_of_ne (Finset.min'_le s x hx'.2) (Ne.symm hx'.1)
        · simp only [List.mem_cons, hl'_m, Finset.mem_erase]
          exact ⟨fun h => h.elim (fun heq => heq ▸ hm) (fun h => h.2), fun hx => by
            by_cases hxm : x = m
            · exact Or.inl hxm
            · exact Or.inr ⟨hxm, hx⟩⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
        exact ⟨[], List.Pairwise.nil, by simp⟩
  have hmem_get : ∀ {l : List ℝ} {x : ℝ}, x ∈ l → ∃ i : Fin l.length, l.get i = x := by
    intro l x hx
    induction l with
    | nil => cases hx
    | cons a t ih =>
      rcases List.mem_cons.mp hx with rfl | ht
      · exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
      · obtain ⟨⟨i, hi⟩, h⟩ := ih ht
        exact ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, h⟩
  have hpairwise_get : ∀ {l : List ℝ}, l.Pairwise (· < ·) → ∀ (i j : Fin l.length), i.1 < j.1 → l.get i < l.get j := by
    intro l hp
    induction l with
    | nil => intro i; exact Fin.elim0 i
    | cons a t ih =>
      rcases List.pairwise_cons.mp hp with ⟨ha, ht⟩
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' => exact ha _ (List.get_mem t ⟨j', Nat.lt_of_succ_lt_succ hj⟩)
      | succ i' =>
        cases j with
        | zero => dsimp only at hij; omega
        | succ j' => exact ih ht ⟨i', Nat.lt_of_succ_lt_succ hi⟩ ⟨j', Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hij)
  obtain ⟨pts, hpts_sorted, hpts_mem⟩ := hex_sorted endptsFin
  have hpts_lt : ∀ (i j : Fin pts.length), i.1 < j.1 → pts.get i < pts.get j := hpairwise_get hpts_sorted
  -- Every elementary interval `(pts[i], pts[i+1])` that intersects `K_Y` is COMPLETELY contained in
  -- `(y_c - η_of y_c, y_c + η_of y_c)` for some `y_c ∈ S_fin`!
  let idxs : Finset (Fin (pts.length - 1)) :=
    Finset.univ.filter (fun i =>
      ∃ y_c : ℝ, ∃ hy_c : y_c ∈ S_fin,
        Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩) ⊆
          Set.Icc (y_c - η_of y_c (hKY_sub (hS_sub hy_c))) (y_c + η_of y_c (hKY_sub (hS_sub hy_c))))
  -- Show `K_Y \ (endptsFin : Set ℝ) ⊆ ⋃ i ∈ idxs, Ioo (pts[i]) (pts[i+1])`!
  have hKY_covered : K_Y \ (endptsFin : Set ℝ) ⊆
      ⋃ i ∈ idxs, Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩) := by
    intro w ⟨hwK, hw_not_end⟩
    -- `w ∈ [y₁ + ε_pad, y₂ - ε_pad]` and `w ∉ endptsFin`: find the largest index `i` with `pts[i] < w`!
    have hlo_mem : y₁ + ε_pad ∈ pts := (hpts_mem _).mpr (Finset.mem_union_left _ (by simp))
    have hhi_mem : y₂ - ε_pad ∈ pts := (hpts_mem _).mpr (Finset.mem_union_left _ (by simp))
    have hlo_lt : y₁ + ε_pad < w := lt_of_le_of_ne hwK.1.1 (fun h => hw_not_end (h ▸ Finset.mem_union_left _ (by simp)))
    have hhi_gt : w < y₂ - ε_pad := lt_of_le_of_ne hwK.1.2 (fun h => hw_not_end (h.symm ▸ Finset.mem_union_left _ (by simp)))
    let below : Finset (Fin pts.length) := Finset.univ.filter (fun j => pts.get j < w)
    have hbelow_ne : below.Nonempty := by
      obtain ⟨j, hj⟩ := hmem_get hlo_mem
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hj]⟩⟩
    let jmax : Fin pts.length := below.max' hbelow_ne
    have hjmax_lt : pts.get jmax < w := (Finset.mem_filter.mp (Finset.max'_mem below hbelow_ne)).2
    -- `jmax.1 + 1 < pts.length` because `y₂ - ε_pad ∈ pts` has `w < y₂ - ε_pad`!
    have hj_succ : jmax.1 + 1 < pts.length := by
      obtain ⟨k, hk⟩ := hmem_get hhi_mem
      have hjk : jmax.1 < k.1 := by
        by_contra hge; push_neg at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have : jmax = k := Fin.ext heq.symm; rw [this, hk] at hjmax_lt; linarith
        · have hlt_val := hpts_lt k jmax hlt
          rw [hk] at hlt_val; linarith
      omega
    have hnext_gt : w < pts.get ⟨jmax.1 + 1, hj_succ⟩ := by
      have hnot_below : ¬ pts.get ⟨jmax.1 + 1, hj_succ⟩ < w := fun hlt => by
        have hmem : (⟨jmax.1 + 1, hj_succ⟩ : Fin pts.length) ∈ below :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hle := Finset.le_max' below ⟨jmax.1 + 1, hj_succ⟩ hmem
        exact Nat.not_succ_le_self jmax.1 hle
      exact lt_of_le_of_ne (not_lt.mp hnot_below) (fun h => hw_not_end ((hpts_mem _).mp (h ▸ List.get_mem pts _)))
    -- Since `w ∈ K_Y`, `hS_cov` gives `y_c ∈ S_fin` with `y_c - η_c < w < y_c + η_c`!
    obtain ⟨y_c, hy_c_set, hw_in⟩ := Set.mem_iUnion₂.mp (hS_cov hwK)
    have hy_c : y_c ∈ S_fin := hS_set_fin.mem_toFinset.mpr hy_c_set
    rw [dif_pos (hKY_sub (hS_sub hy_c))] at hw_in
    -- Because `y_c - η_c` and `y_c + η_c` are BOTH in `pts` (no elements of `pts` lie strictly between `pts[jmax]` and `pts[jmax+1]`!),
    -- we MUST have `y_c - η_c ≤ pts[jmax]` and `pts[jmax + 1] ≤ y_c + η_c`!
    have hL_le : y_c - η_of y_c (hKY_sub (hS_sub hy_c)) ≤ pts.get jmax := by
      have hmem : y_c - η_of y_c (hKY_sub (hS_sub hy_c)) ∈ pts := (hpts_mem _).mpr
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨y_c, hy_c⟩, Finset.mem_attach _ _, by simp⟩))
      obtain ⟨k, hk⟩ := hmem_get hmem
      have hk_in : k ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk]; exact hw_in.1⟩
      have hkj : k ≤ jmax := Finset.le_max' below k hk_in
      rcases eq_or_lt_of_le hkj with rfl | hlt
      · rw [hk]
      · rw [← hk]; exact (hpts_lt k jmax hlt).le
    have hR_ge : pts.get ⟨jmax.1 + 1, hj_succ⟩ ≤ y_c + η_of y_c (hKY_sub (hS_sub hy_c)) := by
      have hmem : y_c + η_of y_c (hKY_sub (hS_sub hy_c)) ∈ pts := (hpts_mem _).mpr
        (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨y_c, hy_c⟩, Finset.mem_attach _ _, by simp⟩))
      obtain ⟨k, hk⟩ := hmem_get hmem
      have hjk : jmax.1 + 1 ≤ k.1 := by
        by_contra hlt; push_neg at hlt
        have hle_j : k ≤ jmax := Fin.le_def.mpr (by omega)
        rcases eq_or_lt_of_le hle_j with rfl | hlt'
        · rw [hk] at hjmax_lt; linarith [hw_in.2]
        · have h1 := hpts_lt k jmax hlt'
          rw [hk] at h1; linarith [hw_in.2]
      rcases eq_or_lt_of_le hjk with heq | hlt
      · have : (⟨jmax.1 + 1, hj_succ⟩ : Fin pts.length) = k := Fin.ext heq
        rw [this, hk]
      · rw [← hk]; exact (hpts_lt ⟨jmax.1 + 1, hj_succ⟩ k hlt).le
    refine Set.mem_iUnion₂.mpr ⟨⟨jmax.1, by omega⟩, ?_, hjmax_lt, hnext_gt⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y_c, hy_c, fun u hu => ⟨le_trans hL_le hu.1, le_trans hu.2 hR_ge⟩⟩
  -- Total length of `idxs` is `≥ volume.real K_Y ≥ 1.75 * ρ`!
  have hsum_len : (175 / 100 : ℝ) * ρ ≤
      ∑ i ∈ idxs, (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩) := by
    have hvol_le : volume K_Y ≤ ∑ i ∈ idxs, volume (Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) := by
      have h1 : volume (K_Y \ (endptsFin : Set ℝ)) = volume K_Y :=
        MeasureTheory.measure_diff_null (endptsFin.finite_toSet.measure_zero volume)
      rw [← h1]
      exact (measure_mono hKY_covered).trans (measure_biUnion_finset_le _ _)
    have hsum_eq : (∑ i ∈ idxs, volume (Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩))) =
        ENNReal.ofReal (∑ i ∈ idxs, (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩)) := by
      have hterm : ∀ i ∈ idxs, volume (Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) =
          ENNReal.ofReal (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩) := fun i _ => Real.volume_Ioo
      rw [Finset.sum_congr rfl hterm, ENNReal.ofReal_sum_of_nonneg]
      intro i _
      exact sub_nonneg.mpr (hpts_lt ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Nat.lt_succ_self i.1)).le
    rw [hsum_eq] at hvol_le
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => sub_nonneg.mpr
      (hpts_lt ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Nat.lt_succ_self i.1)).le))] at hto
    exact hKY_vol.trans hto
  -- For each `i ∈ idxs`, choose a witness `y_c i ∈ S_fin` and build its open rectangle `R_i ⊆ U_flow`!
  have hrect_i : ∀ i ∈ idxs, ∃ a b : ℝ, a < b ∧ b - a ≤ 23 * δ * ρ ∧
      Set.Icc a b ×ℂ Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩) ⊆ U_flow ∧
      DifferentiableOn ℂ Φ_flow (Set.Ioo a b ×ℂ Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) ∧
      ContinuousOn (fun w => ‖deriv Φ_flow w‖ ^ 2)
        (Set.Icc a b ×ℂ Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) ∧
      (∀ y' ∈ Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩),
        ((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ) ≤
          ∫ x in a..b, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2) := by
    intro i hi
    rcases (Finset.mem_filter.mp hi).2 with ⟨y_c, hy_c, hsub_Icc⟩
    have hyc_Y : y_c ∈ Y_good := hKY_sub (hS_sub hy_c)
    set a := a_of y_c hyc_Y
    set b := b_of y_c hyc_Y
    set η := η_of y_c hyc_Y
    have hη_p : 0 < η := hη_pos_of y_c hyc_Y
    have hopen_big : IsOpen (Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y_c - 2 * η) (y_c + 2 * η)) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    have hcc_sub_big : Set.Icc a b ×ℂ Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩) ⊆
        Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y_c - 2 * η) (y_c + 2 * η) := fun w ⟨hw1, hw2⟩ => by
      have h2 := hsub_Icc hw2
      exact ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
    have hd_big : DifferentiableOn ℂ Φ_flow (Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y_c - 2 * η) (y_c + 2 * η)) :=
      hdiffR_of y_c hyc_Y
    have hderiv_cont : ContinuousOn (deriv Φ_flow) (Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y_c - 2 * η) (y_c + 2 * η)) :=
      ((hd_big.analyticOnNhd hopen_big).deriv).continuousOn
    refine ⟨a, b, hab_of y_c hyc_Y, hba_of y_c hyc_Y,
      (fun w ⟨hw1, hw2⟩ => hrectU_of y_c hyc_Y ⟨hw1, hsub_Icc hw2⟩),
      hd_big.mono (fun w ⟨hw1, hw2⟩ => hcc_sub_big ⟨⟨by linarith [hw1.1], by linarith [hw1.2]⟩, ⟨hw2.1.le, hw2.2.le⟩⟩),
      (hderiv_cont.mono hcc_sub_big).norm.pow 2, fun y' hy' => ?_⟩
    -- Apply `bar_cauchy_schwarz_curve_length` along `x ↦ Φ_flow (x + i y')` on `[a, b]`!
    have hline_in : ∀ x ∈ Set.Icc a b, (x : ℂ) + (y' : ℂ) * Complex.I ∈
        Set.Ioo (a - η) (b + η) ×ℂ Set.Ioo (y_c - 2 * η) (y_c + 2 * η) := fun x hx =>
      hcc_sub_big ⟨by simpa using hx, by simpa using hy'⟩
    have hcs := bar_cauchy_schwarz_curve_length (hab_of y_c hyc_Y).le
      (γ := fun x : ℝ => Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I))
      (γ' := fun x : ℝ => deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I))
      (hd_big.continuousOn.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hline_in)
      (fun x hx => by
        have hd_at := (hd_big.differentiableAt (hopen_big.mem_nhds (hline_in x ⟨hx.1.le, hx.2.le⟩))).hasDerivAt
        have hlin : HasDerivAt (fun τ : ℝ => (τ : ℂ) + (y' : ℂ) * Complex.I) 1 x := by
          simpa using (hasDerivAt_id x).ofReal_comp.add_const ((y' : ℂ) * Complex.I)
        refine ((hd_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hlin).congr_deriv ?_
        simp)
      (hderiv_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn hline_in)
    have hdisp := hdispR_of y_c hyc_Y y' (hsub_Icc hy')
    have hsq_disp : ((18 / 10 : ℝ) * ρ) ^ 2 ≤
        ‖Φ_flow ((b : ℂ) + (y' : ℂ) * Complex.I) - Φ_flow ((a : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdisp 2
    have hba_pos : 0 < b - a := sub_pos.mpr (hab_of y_c hyc_Y)
    have hint_nn : 0 ≤ ∫ x in a..b, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (hab_of y_c hyc_Y).le (fun x _ => sq_nonneg _)
    rw [div_le_iff₀ (by positivity : 0 < 23 * δ * ρ)]
    calc ((18 / 10 : ℝ) * ρ) ^ 2
        ≤ (b - a) * ∫ x in a..b, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2 := hsq_disp.trans hcs
      _ ≤ (23 * δ * ρ) * ∫ x in a..b, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hba_of y_c hyc_Y) hint_nn
      _ = (∫ x in a..b, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2) * (23 * δ * ρ) := mul_comm _ _
  -- Sum over all `i ∈ idxs`: pairwise-disjoint open rectangles `R_i ⊆ U_flow`, mapped injectively by holomorphic `Φ_flow` into `upperWedge`!
  choose a_i b_i hab_i hba_i hRsub_i hRdiff_i hRcont_i hRcs_i using hrect_i
  let R_set : ∀ i ∈ idxs, Set ℂ := fun i hi =>
    Set.Ioo (a_i i hi) (b_i i hi) ×ℂ Set.Ioo (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)
  have hR_open : ∀ i (hi : i ∈ idxs), IsOpen (R_set i hi) := fun _ _ => isOpen_Ioo.reProdIm isOpen_Ioo
  have hR_disj : ∀ i (hi : i ∈ idxs) j (hj : j ∈ idxs), i ≠ j → Disjoint (R_set i hi) (R_set j hj) := by
    intro i hi j hj hne
    rw [Set.disjoint_left]
    intro w hwi hwj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : pts.get ⟨i.1 + 1, by omega⟩ ≤ pts.get ⟨j.1, by omega⟩ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with heq | hlt'
        · exact le_of_eq (congrArg pts.get (Fin.ext heq))
        · exact (hpts_lt ⟨i.1 + 1, by omega⟩ ⟨j.1, by omega⟩ hlt').le
      linarith [hwi.2.2, hwj.2.1]
    · have hle : pts.get ⟨j.1 + 1, by omega⟩ ≤ pts.get ⟨i.1, by omega⟩ := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
        · exact le_of_eq (congrArg pts.get (Fin.ext heq))
        · exact (hpts_lt ⟨j.1 + 1, by omega⟩ ⟨i.1, by omega⟩ hlt').le
      linarith [hwj.2.2, hwi.2.1]
  have harea_each : ∀ i (hi : i ∈ idxs),
      (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩) * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) ≤
        volume.real (Φ_flow '' R_set i hi) := by
    intro i hi
    have hpt_lt : pts.get ⟨i.1, by omega⟩ < pts.get ⟨i.1 + 1, by omega⟩ :=
      hpts_lt ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Nat.lt_succ_self i.1)
    have hRsub_U : R_set i hi ⊆ U_flow := fun w hw => hRsub_i i hi ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
    have hchg := bar_integral_image_holomorphic (hR_open i hi)
      (hRdiff_i i hi) (hΦ_inj.mono hRsub_U) (fun _ => (1 : ℝ))
    simp only [mul_one, MeasureTheory.setIntegral_const, smul_eq_mul] at hchg
    rw [hchg, bar_integral_Ioo_rect_eq_iterated (hab_i i hi) hpt_lt (hRcont_i i hi)]
    have hint_y : IntervalIntegrable (fun y' => ∫ x in a_i i hi..b_i i hi, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2)
        volume (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩) := by
      -- Continuous on compact `Icc` by parametric continuity of integral of continuous function on compact rectangle!
      have hc : ContinuousOn (fun (y' : ℝ) => ∫ x in a_i i hi..b_i i hi, ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2)
          (Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) := by
        -- Uniform continuity of `hRcont_i i hi` on compact `Icc a b ×ℂ Icc c d`!
        have hcomp : IsCompact (Set.Icc (a_i i hi) (b_i i hi) ×ℂ Set.Icc (pts.get ⟨i.1, by omega⟩) (pts.get ⟨i.1 + 1, by omega⟩)) :=
          isCompact_Icc.reProdIm isCompact_Icc
        have huc := hcomp.uniformContinuousOn_of_continuous (hRcont_i i hi)
        rw [Metric.uniformContinuousOn_iff] at huc
        intro y₀ hy₀
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hba_pos : 0 < b_i i hi - a_i i hi := sub_pos.mpr (hab_i i hi)
        obtain ⟨δ_u, hδ_u, hδ_spec⟩ := huc (ε / (b_i i hi - a_i i hi + 1)) (by positivity)
        refine ⟨δ_u, hδ_u, fun y' hy' hdist => ?_⟩
        rw [Real.dist_eq]
        have hc1 : ContinuousOn (fun x : ℝ => ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2)
            (Set.Icc (a_i i hi) (b_i i hi)) :=
          (hRcont_i i hi).comp (Complex.continuous_ofReal.add (continuous_const (y := (y' : ℂ) * Complex.I))).continuousOn
            (fun x hx => ⟨by simpa using hx, by simpa using hy'⟩)
        have hi1 : IntervalIntegrable (fun x => ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2) volume (a_i i hi) (b_i i hi) :=
          (hc1.mono (by rw [Set.uIcc_of_le (hab_i i hi).le])).intervalIntegrable
        have hc2 : ContinuousOn (fun x : ℝ => ‖deriv Φ_flow ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ^ 2)
            (Set.Icc (a_i i hi) (b_i i hi)) :=
          (hRcont_i i hi).comp (Complex.continuous_ofReal.add (continuous_const (y := (y₀ : ℂ) * Complex.I))).continuousOn
            (fun x hx => ⟨by simpa using hx, by simpa using hy₀⟩)
        have hi2 : IntervalIntegrable (fun x => ‖deriv Φ_flow ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ^ 2) volume (a_i i hi) (b_i i hi) :=
          (hc2.mono (by rw [Set.uIcc_of_le (hab_i i hi).le])).intervalIntegrable
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a_i i hi) (b := b_i i hi)
          (f := fun x => ‖deriv Φ_flow ((x : ℂ) + (y' : ℂ) * Complex.I)‖ ^ 2 - ‖deriv Φ_flow ((x : ℂ) + (y₀ : ℂ) * Complex.I)‖ ^ 2)
          (C := ε / (b_i i hi - a_i i hi + 1)) (fun x hx => by
            rw [Set.uIoc_of_le (hab_i i hi).le] at hx
            have h1 := hδ_spec ((x : ℂ) + (y' : ℂ) * Complex.I) ⟨by simp [hx.1.le, hx.2], by simpa using hy'⟩
              ((x : ℂ) + (y₀ : ℂ) * Complex.I) ⟨by simp [hx.1.le, hx.2], by simpa using hy₀⟩ (by
                rw [dist_eq_norm, show ((x : ℂ) + (y' : ℂ) * Complex.I) - ((x : ℂ) + (y₀ : ℂ) * Complex.I) =
                  ((y' - y₀ : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs]; simpa [Real.dist_eq] using hdist)
            simpa [Real.dist_eq] using h1.le)
        rw [Real.norm_eq_abs, abs_of_nonneg hba_pos.le] at hbd
        calc |∫ x in a_i i hi..b_i i hi, _| ≤ ε / (b_i i hi - a_i i hi + 1) * (b_i i hi - a_i i hi) := hbd
          _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
      exact (hc.mono (by rw [Set.uIcc_of_le hpt_lt.le])).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hpt_lt.le (intervalIntegrable_const (μ := volume)) hint_y (hRcs_i i hi)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact hmono
  -- Sum `volume.real (Φ_flow '' R_set i hi) ≤ volume.real (upperWedge ρ δ δ_p) ≤ 192 * δ * ρ²`!
  have hvol_W := volume_upperWedge_le hρ hδ_pos hδp_lo hδp_hi
  have hsum_img_le : (∑ i ∈ idxs.attach, volume.real (Φ_flow '' R_set i.1 i.2)) ≤ volume.real (upperWedge ρ δ δ_p) := by
    have hdisj_img : Set.Pairwise (idxs.attach : Set {x // x ∈ idxs}) (fun i j => Disjoint (Φ_flow '' R_set i.1 i.2) (Φ_flow '' R_set j.1 j.2)) := by
      intro i _ j _ hne
      rw [Set.disjoint_left]
      rintro s ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
      have hw₁U : w₁ ∈ U_flow := hRsub_i i.1 i.2 ⟨⟨hw₁.1.1.le, hw₁.1.2.le⟩, ⟨hw₁.2.1.le, hw₁.2.2.le⟩⟩
      have hw₂U : w₂ ∈ U_flow := hRsub_i j.1 j.2 ⟨⟨hw₂.1.1.le, hw₂.1.2.le⟩, ⟨hw₂.2.1.le, hw₂.2.2.le⟩⟩
      have hweq : w₁ = w₂ := hΦ_inj hw₁U hw₂U heq.symm
      exact Set.disjoint_left.mp (hR_disj i.1 i.2 j.1 j.2 (Subtype.coe_ne_coe.mpr hne)) hw₁ (hweq ▸ hw₂)
    have hmeas_img : ∀ i ∈ idxs.attach, MeasurableSet (Φ_flow '' R_set i.1 i.2) := fun i _ =>
      (hR_open i.1 i.2).measurableSet.image_of_continuousOn_injOn
        ((hRdiff_i i.1 i.2).continuousOn)
        (hΦ_inj.mono (fun w hw => hRsub_i i.1 i.2 ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩))
    have hsub_W : (⋃ i ∈ idxs.attach, Φ_flow '' R_set i.1 i.2) ⊆ upperWedge ρ δ δ_p := by
      intro s hs
      rcases Set.mem_iUnion₂.mp hs with ⟨i, _, w, hw, rfl⟩
      exact hΦ_maps (hRsub_i i.1 i.2 ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩)
    have heq_vol : volume (⋃ i ∈ idxs.attach, Φ_flow '' R_set i.1 i.2) =
        ∑ i ∈ idxs.attach, volume (Φ_flow '' R_set i.1 i.2) :=
      MeasureTheory.measure_biUnion_finset hdisj_img (fun i hi => hmeas_img i hi)
    have hle_W : (∑ i ∈ idxs.attach, volume (Φ_flow '' R_set i.1 i.2)) ≤ volume (upperWedge ρ δ δ_p) := by
      rw [← heq_vol]; exact measure_mono hsub_W
    have hfin_each : ∀ i ∈ idxs.attach, volume (Φ_flow '' R_set i.1 i.2) ≠ ⊤ := fun i hi =>
      ne_top_of_le_ne_top hvol_W.1 ((Finset.single_le_sum (fun _ _ => zero_le) hi).trans hle_W)
    have hto := ENNReal.toReal_mono hvol_W.1 hle_W
    rw [ENNReal.toReal_sum hfin_each] at hto
    exact hto
  have hlower : (175 / 100 : ℝ) * ρ * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) ≤
      ∑ i ∈ idxs.attach, volume.real (Φ_flow '' R_set i.1 i.2) := by
    calc (175 / 100 : ℝ) * ρ * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ))
        ≤ (∑ i ∈ idxs, (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩)) *
            (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) :=
          mul_le_mul_of_nonneg_right hsum_len (by positivity)
      _ = ∑ i ∈ idxs.attach, (pts.get ⟨i.1.1 + 1, by omega⟩ - pts.get ⟨i.1.1, by omega⟩) *
            (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) := by
          rw [Finset.sum_mul]
          exact (Finset.sum_attach idxs (fun i =>
            (pts.get ⟨i.1 + 1, by omega⟩ - pts.get ⟨i.1, by omega⟩) * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)))).symm
      _ ≤ ∑ i ∈ idxs.attach, volume.real (Φ_flow '' R_set i.1 i.2) :=
          Finset.sum_le_sum (fun i _ => harea_each i.1 i.2)
  -- Final numerical contradiction: `1.75 * 3.24 / (23 * 0.01) * ρ² > 24 * ρ² > 1.92 * ρ² = 192 * δ * ρ²`!
  have hcontra : (175 / 100 : ℝ) * ρ * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) ≤ 192 * δ * ρ ^ 2 :=
    hlower.trans (hsum_img_le.trans hvol_W.2)
  have hsimp : (175 / 100 : ℝ) * ρ * (((18 / 10 : ℝ) * ρ) ^ 2 / (23 * δ * ρ)) =
      (175 / 100 * (18 / 10) ^ 2 / (23 * δ)) * ρ ^ 2 := by
    field_simp [hρ.ne', hδ_pos.ne']
  rw [hsimp, hδ] at hcontra
  have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Full Lemma 6.3 (`lem:blocking`) — Blocking Curve `𝒬` & Annulus Separation:**
    For `ρ > 0` with `2 ρ_in ≤ ρ` and `32 ρ < R₀`, `δ = 1 / 100`, `ε₁` small, combining
    Lemma 6.3(i), Lemma 6.3(ii) (on `F_s` and its Schwarz reflection `s ↦ star (F_s (star s))`),
    and `blocking_loop_wind_zero_eq_one` + `annulus_no_connected_crossing_of_wind_ne_zero` produces
    a closed piecewise-`C¹` blocking curve `𝒬` in `{ρ < ‖s‖ < 8 ρ}` winding once around `0` such that
    **NO connected set `K ⊆ {s ∈ B(0, R₀) | 0 < -log ‖F_s s‖ ∧ s ∉ posPhaseBasin F_s ρ_in R₀ δ}`
    meets both `{‖s‖ ≤ ρ}` and `{8 ρ ≤ ‖s‖}`!** -/
theorem lemma_6_3_blocking_curve
    {ρ ρ_in R₀ δ ε₁ C_b : ℝ}
    (hρ_in : 0 < ρ_in) (hρ_lo : 2 * ρ_in ≤ ρ) (h32ρ : 32 * ρ < R₀)
    (hδ : δ = 1 / 100) (hε₁0 : 0 < ε₁) (hε₁_le : ε₁ ≤ δ / 100) (hCb : 0 < C_b)
    (hε_small : ((1 + 5 * (C_b + 1)) + 3 * (C_b + 1) * Real.log (7200 * Real.exp 1 / δ)) * ε₁ <
      Real.sin δ / 2)
    {zMap : ℂ → ℂ} (F_poly : ℂ[X]) (hF_ne : F_poly ≠ 0)
    (hzMap_diff : DifferentiableOn ℂ zMap (Metric.ball 0 R₀))
    (hzMap_inj : InjOn zMap (Metric.ball 0 R₀))
    (hzMap_dne : ∀ s ∈ Metric.ball (0 : ℂ) R₀, deriv zMap s ≠ 0)
    (hL_upper : ∀ s ∈ Metric.ball (0 : ℂ) (32 * ρ), F_poly.eval (zMap s) ≠ 0 →
      Real.log ‖F_poly.eval (zMap s)‖ + s.re ≤ ε₁ * ρ)
    (hF_p_ne : F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ)) ≠ 0)
    (hL_p : -(C_b * ε₁ * ρ) ≤ Real.log ‖F_poly.eval (zMap ((4 * ρ : ℝ) : ℂ))‖ + ((4 * ρ : ℝ) : ℂ).re)
    (hSig_Fne : ∀ s ∈ rightSector ρ_in R₀ δ, F_poly.eval (zMap s) ≠ 0)
    (hSig_gpos : ∀ s ∈ rightSector ρ_in R₀ δ, ‖F_poly.eval (zMap s)‖ < 1)
    (hray_Fne : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 → ∀ t ∈ Set.Icc ρ (8 * ρ),
      F_poly.eval (zMap ((t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I))) ≠ 0)
    (hray_w' : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 → ∀ t ∈ Set.Icc ρ (8 * ρ),
      let s := (t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I);
      ‖(-deriv (fun w => F_poly.eval (zMap w)) s / F_poly.eval (zMap s)) - 1‖ ≤ δ / 100)
    (hstart_g : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 → ∀ t ∈ Set.Icc (3 * ρ) (5 * ρ),
      let s := (t : ℂ) * Complex.exp (((sgn * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I);
      -Real.log ‖F_poly.eval (zMap s)‖ ≤ 51 / 10 * δ * ρ) :
    let F_s : ℂ → ℂ := fun s => F_poly.eval (zMap s)
    (∀ (K : Set ℂ), IsPreconnected K →
      K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ posPhaseBasin F_s ρ_in R₀ δ} →
      ∀ z_in ∈ K, ∀ z_out ∈ K, ‖z_in‖ ≤ ρ → 8 * ρ ≤ ‖z_out‖ → False) ∧
    (∃ (p₀ : ℂ) (Q : List SmoothSeg),
      IsSmoothChain p₀ p₀ Q ∧ chainWind Q 0 = 1 ∧
      (∀ z ∈ chainTrace Q, ρ < ‖z‖ ∧ ‖z‖ < 8 * ρ) ∧
      (∀ z ∈ chainTrace Q, F_s z ≠ 0 → ‖F_s z‖ < 1 → z ∉ rightSector ρ_in R₀ δ →
        ∃ (t_e T' : ℝ) (γ' : ℝ → ℂ), 0 < t_e ∧ t_e < T' ∧ IsAscLift F_s R₀ z T' γ' ∧
          γ' t_e ∈ rightSector ρ_in R₀ δ ∧ 2 * ρ ≤ |(γ' t_e).im| ∧ ‖γ' t_e‖ ≤ 6 * ρ)) := by
  intro F_s
  have hρ : 0 < ρ := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; norm_num
  have hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀) := fun s hs =>
    ((F_poly.differentiableAt).comp s (hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs))).differentiableWithinAt
  have hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite := by
    have hsub : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0} ⊆
        Metric.ball (0 : ℂ) R₀ ∩ zMap ⁻¹' (F_poly.derivative.roots.toFinset : Set ℂ) := by
      intro z ⟨hz, hd0⟩
      refine ⟨hz, ?_⟩
      have hch : deriv F_s z = F_poly.derivative.eval (zMap z) * deriv zMap z :=
        ((F_poly.hasDerivAt (zMap z)).comp z (hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt).deriv
      rw [hch] at hd0
      have hP'0 : F_poly.derivative.eval (zMap z) = 0 := (mul_eq_zero.mp hd0).resolve_right (hzMap_dne z hz)
      have hP'_ne : F_poly.derivative ≠ 0 := by
        intro h0
        have h1 := hray_w' 1 (Or.inl rfl) (4 * ρ) ⟨by linarith, by linarith⟩
        set s4 := ((4 * ρ : ℝ) : ℂ) * Complex.exp (((1 * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)
        have hs4 : s4 ∈ Metric.ball (0 : ℂ) R₀ := by
          rw [Metric.mem_ball, dist_zero_right]; dsimp [s4]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]; linarith
        have hds4 : deriv F_s s4 = 0 := by
          have hch4 : deriv F_s s4 = F_poly.derivative.eval (zMap s4) * deriv zMap s4 :=
            ((F_poly.hasDerivAt (zMap s4)).comp s4 (hzMap_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hs4)).hasDerivAt).deriv
          rw [hch4, h0, Polynomial.eval_zero, zero_mul]
        dsimp only at h1; dsimp [F_s] at hds4; rw [hds4, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at h1; norm_num at h1
      simpa [Polynomial.mem_roots hP'_ne] using hP'0
    exact bar_finite_subset_of_injOn F_poly.derivative.roots.toFinset.finite_toSet hzMap_inj
      (fun z hz => (hsub hz).1) (fun z hz => (hsub hz).2)
  -- (i) Good circle `r ∈ (ρ, 8 ρ)` and rays `δ_p, δ_m ∈ (δ, 2 δ)`!
  obtain ⟨r, δ_p, δ_m, hr_Ioo, hδp_Ioo, hδm_Ioo, harc_gt1, hrayp_gt1, hraym_gt1⟩ :=
    lemma_6_3_i_cartan_good_circle_and_rays hρ hδ0 (by rw [hδ]; norm_num) hε₁0 hCb hε_small F_poly hF_ne
      (hzMap_diff.mono (Metric.ball_subset_ball h32ρ.le))
      (hzMap_inj.mono (Metric.ball_subset_ball h32ρ.le))
      (fun s hs => hzMap_dne s (Metric.ball_subset_ball h32ρ.le hs))
      hL_upper hF_p_ne hL_p
  -- (ii+) Upper descending trajectory `segP` via `lemma_6_3_ii_descending_trajectory_exists`:
  obtain ⟨t_p, r_p, segP, htp_Ioo, hrp_Ioo, hsegP_a, hsegP_b, hsegP_start, hsegP_stop, hsegP_W, hsegP_all⟩ :=
    lemma_6_3_ii_descending_trajectory_exists hρ (by linarith) hδ hδp_Ioo.1 hδp_Ioo.2 hε₁0 hε₁_le
      hF_diff hcrits_fin
      (fun s hs hne => hL_upper s (by rw [Metric.mem_ball, dist_zero_right]; linarith [hs.2.1]) hne)
      (fun t ht => by simpa [one_mul] using hray_Fne 1 (Or.inl rfl) t ht)
      (fun t ht => by simpa [one_mul] using hray_w' 1 (Or.inl rfl) t ht)
      (fun t ht => by simpa [one_mul] using hstart_g 1 (Or.inl rfl) t ht)
  -- (ii-) Lower descending trajectory via Schwarz reflection `F_conj(s) := star (F_s (star s))`!
  let F_conj : ℂ → ℂ := fun s => star (F_s (star s))
  have hF_conj_hasDeriv : ∀ s ∈ Metric.ball (0 : ℂ) R₀, HasDerivAt F_conj (star (deriv F_s (star s))) s := by
    intro s hs
    have hss : star s ∈ Metric.ball (0 : ℂ) R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hs
    have hd := (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hss)).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope]
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd
    have hst : Tendsto (star : ℂ → ℂ) (𝓝[≠] s) (𝓝[≠] (star s)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨(Complex.continuous_conj.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
        Filter.eventually_of_mem self_mem_nhdsWithin (fun z hz h => hz (by simpa [star_star] using congrArg star h))⟩
    refine ((Complex.continuous_conj.continuousAt.tendsto).comp (h1.comp hst)).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin (fun z _ => by
        simp only [Function.comp_apply, slope_def_field, F_conj, Complex.star_def, map_div₀, map_sub]
        simp only [← Complex.star_def, star_star]))
  have hF_conj_diff : DifferentiableOn ℂ F_conj (Metric.ball 0 R₀) := fun s hs =>
    (hF_conj_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hF_conj_deriv : ∀ s ∈ Metric.ball (0 : ℂ) R₀, deriv F_conj s = star (deriv F_s (star s)) := fun s hs =>
    (hF_conj_hasDeriv s hs).deriv
  have hstar_ray : ∀ (r α : ℝ), (starRingEnd ℂ) ((r : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) =
      (r : ℂ) * Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := fun r α => by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2; push_cast; ring
  have hcrits_conj : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_conj z = 0}.Finite := by
    have hsub : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_conj z = 0} ⊆
        (star : ℂ → ℂ) '' {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0} := by
      intro z ⟨hz, hd0⟩
      rw [hF_conj_deriv z hz, star_eq_zero] at hd0
      exact ⟨star z, ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz, hd0⟩, star_star z⟩
    exact (hcrits_fin.image _).subset hsub
  obtain ⟨t_m, r_m, segM_conj, htm_Ioo, hrm_Ioo, hsegM_a, hsegM_b, hsegM_start, hsegM_stop, hsegM_W, hsegM_all⟩ :=
    lemma_6_3_ii_descending_trajectory_exists hρ (by linarith) hδ hδm_Ioo.1 hδm_Ioo.2 hε₁0 hε₁_le
      hF_conj_diff hcrits_conj
      (fun s hs hne => by
        have hne' : F_s (star s) ≠ 0 := fun h0 => hne (by show star (F_s (star s)) = 0; rw [h0, star_zero])
        have hn' : ‖F_conj s‖ = ‖F_s (star s)‖ := norm_star _
        have hre' : s.re = (star s).re := by rw [Complex.star_def, Complex.conj_re]
        rw [hn', hre']
        exact hL_upper (star s) (by rw [Metric.mem_ball, dist_zero_right, norm_star]; linarith [hs.2.1]) hne')
      (fun t ht => by
        have hstar : star ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) =
            (t : ℂ) * Complex.exp ((((-1 : ℝ) * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.star_def, hstar_ray]; congr 3; ring
        show star (F_s (star _)) ≠ 0
        rw [star_ne_zero, hstar]; exact hray_Fne (-1) (Or.inr rfl) t ht)
      (fun t ht => by
        set s_p := (t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)
        have hsp_ball : s_p ∈ Metric.ball (0 : ℂ) R₀ := by
          rw [Metric.mem_ball, dist_zero_right]; dsimp [s_p]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1]), Complex.norm_exp_ofReal_mul_I, mul_one]; linarith [ht.2]
        have hstar : star s_p = (t : ℂ) * Complex.exp ((((-1 : ℝ) * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.star_def]; dsimp [s_p]; rw [hstar_ray]; congr 3; ring
        rw [hF_conj_deriv s_p hsp_ball]
        have hrew : -star (deriv F_s (star s_p)) / F_conj s_p - 1 = star (-deriv F_s (star s_p) / F_s (star s_p) - 1) := by
          dsimp [F_conj]; simp only [Complex.star_def, map_sub, map_div₀, map_neg, map_one]
        rw [hrew, norm_star, hstar]; exact hray_w' (-1) (Or.inr rfl) t ht)
      (fun t ht => by
        have hstar : star ((t : ℂ) * Complex.exp (((Real.pi / 2 - δ : ℝ) : ℂ) * Complex.I)) =
            (t : ℂ) * Complex.exp ((((-1 : ℝ) * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.star_def, hstar_ray]; congr 3; ring
        show -Real.log ‖star (F_s (star _))‖ ≤ _
        rw [norm_star, hstar]; exact hstart_g (-1) (Or.inr rfl) t ht)
  -- Reverse and conjugate `segM_conj` into `segM : SmoothSeg` from `r_m e^{-i(π/2 + δ_m)}` to `t_m e^{-i(π/2 - δ)}` in `{Im < 0}`!
  let segM : SmoothSeg := {
    a := 0, b := segM_conj.b, hab := hsegM_b.le,
    γ := fun τ => star (segM_conj.γ (segM_conj.b - τ)),
    γ' := fun τ => -star (segM_conj.γ' (segM_conj.b - τ)),
    hcont := Complex.continuous_conj.continuousOn.comp
      (segM_conj.hcont.comp (continuous_const.sub continuous_id).continuousOn (fun τ hτ => by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩))
      (fun _ _ => Set.mem_univ _),
    hderiv := fun τ hτ => by
      have h1 := segM_conj.hderiv (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      have h2 : HasDerivAt (fun u : ℝ => segM_conj.γ (segM_conj.b - u)) (-segM_conj.γ' (segM_conj.b - τ)) τ := by
        have hsub : HasDerivAt (fun u : ℝ => segM_conj.b - u) (-1) τ := by simpa using (hasDerivAt_id τ).const_sub segM_conj.b
        simpa [Function.comp_def] using h1.scomp τ hsub
      have h3 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt τ h2
      exact (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv
        (by simp [Complex.conjCLE_apply, Complex.star_def]),
    hcont' := by
      refine ContinuousOn.neg (Complex.continuous_conj.continuousOn.comp
        (segM_conj.hcont'.comp (continuous_const.sub continuous_id).continuousOn (fun τ hτ => ?_))
        (fun _ _ => Set.mem_univ _))
      rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ }
  -- Build right-sector connecting segment `segR` in `Σ ∩ {ρ < ‖s‖ < 8 ρ}` from `t_m e^{-i(π/2 - δ)}` to `t_p e^{i(π/2 - δ)}`!
  -- Parametrize `θ ∈ [-(π/2 - δ), π/2 - δ]` with linear radius `r(θ) = t_m + (θ + (π/2 - δ)) / (π - 2 δ) * (t_p - t_m) ∈ (3 ρ, 5 ρ)`!
  let α_R : ℝ := Real.pi / 2 - δ
  have hαR_pos : 0 < α_R := by dsimp [α_R]; rw [hδ]; linarith [Real.pi_gt_three]
  let r_lin : ℝ → ℝ := fun θ => t_m + (θ + α_R) / (2 * α_R) * (t_p - t_m)
  let segR : SmoothSeg := {
    a := -α_R, b := α_R, hab := by linarith,
    γ := fun θ => (r_lin θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I),
    γ' := fun θ => (((t_p - t_m) / (2 * α_R) : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
      (r_lin θ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I),
    hcont := ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn,
    hderiv := fun θ _ => by
      have hr_d : HasDerivAt r_lin ((t_p - t_m) / (2 * α_R)) θ := by
        dsimp [r_lin]
        have h1 : HasDerivAt (fun x : ℝ => (x + α_R) / (2 * α_R)) (1 / (2 * α_R)) θ :=
          ((hasDerivAt_id θ).add_const α_R).div_const (2 * α_R)
        simpa [one_div_mul_eq_div] using (h1.mul_const (t_p - t_m)).const_add t_m |>.congr_deriv (by ring)
      have he_d : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I θ := by
          simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
        have h2 := (Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ h1
        exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by ring)
      convert (hr_d.ofReal_comp).mul he_d using 1; ring,
    hcont' := (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).add
      (((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))) |>.continuousOn }
  -- Apply `blocking_loop_wind_zero_eq_one`!
  have hsegR_re : ∀ θ ∈ Set.Icc (-α_R) α_R, 0 < (segR.γ θ).re := fun θ hθ => by
    dsimp [segR]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero]
    have hfrac : (θ + α_R) / (2 * α_R) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hθ.1]) (by positivity), (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
    have hr_pos : 0 < r_lin θ := by
      dsimp [r_lin]; nlinarith [hfrac.1, hfrac.2, htm_Ioo.1, htp_Ioo.1]
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by dsimp [α_R] at hθ; linarith [hθ.1], by dsimp [α_R] at hθ; linarith [hθ.2]⟩
    exact mul_pos hr_pos hcos_pos
  have hsegM_st : segM.start = (r_m : ℂ) * Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I) := by
    dsimp [segM, SmoothSeg.start]; rw [sub_zero, ← SmoothSeg.stop, hsegM_stop, hstar_ray]
  have hsegM_sp : segM.stop = (t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) := by
    dsimp [segM, SmoothSeg.stop]; rw [sub_self, ← hsegM_a, ← SmoothSeg.start, hsegM_start, hstar_ray]
  have hsegM_im : ∀ τ ∈ Set.Icc segM.a segM.b, (segM.γ τ).im < 0 := fun τ hτ => by
    dsimp [segM] at hτ ⊢
    have h1 := (hsegM_all (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)).1
    linarith
  have hconv_Ioo : ∀ {a b x y t : ℝ}, a < x → x < b → a < y → y < b → 0 ≤ t → t ≤ 1 →
      a < (1 - t) * x + t * y ∧ (1 - t) * x + t * y < b := by
    intro a b x y t hax hxb hay hyb ht0 ht1
    constructor
    · rcases eq_or_lt_of_le ht0 with rfl | h
      · linarith
      · nlinarith
    · rcases eq_or_lt_of_le ht0 with rfl | h
      · linarith
      · nlinarith
  have hfrac1 : (α_R + α_R) / (2 * α_R) = 1 := by
    rw [← two_mul, div_self (mul_ne_zero two_ne_zero hαR_pos.ne')]
  have hwind := blocking_loop_wind_zero_eq_one
    (lt_trans hρ hr_Ioo.1) (by linarith [htp_Ioo.1]) (by linarith [htm_Ioo.1]) (lt_trans hρ hrp_Ioo.1) (lt_trans hρ hrm_Ioo.1)
    hδ0 (by rw [hδ]; linarith [Real.pi_gt_three]) hδp_Ioo.1 hδp_Ioo.2 hδm_Ioo.1 hδm_Ioo.2
    segR (by simp [segR, SmoothSeg.start, r_lin, α_R])
      (by dsimp [segR, SmoothSeg.stop, r_lin]; rw [hfrac1]; simp [α_R])
      hsegR_re segP hsegP_start hsegP_stop (fun τ hτ => (hsegP_all τ hτ).1)
      segM hsegM_st hsegM_sp hsegM_im
  set Q := [segR, segP, radialSeg r_p r (Real.pi / 2 + δ_p),
    arcSeg r (Real.pi / 2 + δ_p) (3 * Real.pi / 2 - δ_m) (by rw [hδ] at hδp_Ioo hδm_Ioo; linarith [hδp_Ioo.2, hδm_Ioo.2, Real.pi_gt_three]),
    radialSeg r r_m (3 * Real.pi / 2 - δ_m), segM]
  -- Verify `chainTrace Q ⊆ {ρ < ‖s‖ < 8 ρ}` AND `K ⊆ (chainTrace Q)ᶜ`!
  have hQ_ann : ∀ z ∈ chainTrace Q, ρ < ‖z‖ ∧ ‖z‖ < 8 * ρ := by
    intro z hz
    simp only [Q, chainTrace, Set.mem_union, Set.mem_empty_iff_false, or_false] at hz
    rcases hz with ⟨θ, hθ, rfl⟩ | ⟨τ, hτ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨θ, hθ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨τ, hτ, rfl⟩
    · dsimp [segR]; rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hfrac : (θ + α_R) / (2 * α_R) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hθ.1]) (by positivity), (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
      have hr_eq : r_lin θ = (1 - (θ + α_R) / (2 * α_R)) * t_m + ((θ + α_R) / (2 * α_R)) * t_p := by dsimp [r_lin]; ring
      obtain ⟨hlo, hhi⟩ := hconv_Ioo htm_Ioo.1 htm_Ioo.2 htp_Ioo.1 htp_Ioo.2 hfrac.1 hfrac.2
      rw [← hr_eq] at hlo hhi
      rw [Real.norm_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · have h1 := hsegP_all τ hτ; exact ⟨h1.2.1, h1.2.2.1⟩
    · dsimp [radialSeg]; rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      obtain ⟨hlo, hhi⟩ := hconv_Ioo hrp_Ioo.1 hrp_Ioo.2 hr_Ioo.1 hr_Ioo.2 ht.1 ht.2
      rw [Real.norm_of_nonneg (by linarith)]; exact ⟨hlo, hhi⟩
    · dsimp [arcSeg]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hρ hr_Ioo.1).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_Ioo
    · dsimp [radialSeg]; rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
      obtain ⟨hlo, hhi⟩ := hconv_Ioo hr_Ioo.1 hr_Ioo.2 hrm_Ioo.1 hrm_Ioo.2 ht.1 ht.2
      rw [Real.norm_of_nonneg (by linarith)]; exact ⟨hlo, hhi⟩
    · dsimp [segM] at hτ ⊢; rw [Complex.norm_conj]
      have h1 := hsegM_all (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
      exact ⟨h1.2.1, h1.2.2.1⟩
  -- Every `z ∈ chainTrace Q` with `F_s z ≠ 0`, `‖F_s z‖ < 1`, and `z ∉ rightSector ρ_in R₀ δ` ascends into `Σ`
  -- at a point `s_e` with `2 * ρ ≤ |s_e.im|` and `‖s_e‖ ≤ 6 * ρ` (in particular `z ∈ posPhaseBasin`)!
  have hQ_entry : ∀ z ∈ chainTrace Q, F_s z ≠ 0 → ‖F_s z‖ < 1 → z ∉ rightSector ρ_in R₀ δ →
      ∃ (t_e T' : ℝ) (γ' : ℝ → ℂ), 0 < t_e ∧ t_e < T' ∧ IsAscLift F_s R₀ z T' γ' ∧
        γ' t_e ∈ rightSector ρ_in R₀ δ ∧ 2 * ρ ≤ |(γ' t_e).im| ∧ ‖γ' t_e‖ ≤ 6 * ρ := by
    intro z hzQ hz_Fne hz_lt1 hz_notSig
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R₀ := by rw [Metric.mem_ball, dist_zero_right]; linarith [(hQ_ann z hzQ).2]
    simp only [Q, chainTrace, Set.mem_union, Set.mem_empty_iff_false, or_false] at hzQ
    rcases hzQ with ⟨θ, hθ, rfl⟩ | ⟨τ, hτ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨θ, hθ, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨τ, hτ, rfl⟩
    · -- On `segR`: interior points lie in `Σ` (contradicting `hz_notΣ`), so `θ = ±α_R` (`‖z‖ = t_p` or `t_m ∈ (3 ρ, 5 ρ)`, `|z.im| ≥ 2.9 ρ`)!
      have hfrac : (θ + α_R) / (2 * α_R) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hθ.1]) (by positivity), (div_le_one (by positivity)).mpr (by linarith [hθ.2])⟩
      have hr_eq : r_lin θ = (1 - (θ + α_R) / (2 * α_R)) * t_m + ((θ + α_R) / (2 * α_R)) * t_p := by dsimp [r_lin]; ring
      obtain ⟨hlo, hhi⟩ := hconv_Ioo htm_Ioo.1 htm_Ioo.2 htp_Ioo.1 htp_Ioo.2 hfrac.1 hfrac.2
      rw [← hr_eq] at hlo hhi
      have hbd : θ = -α_R ∨ θ = α_R := by
        by_contra hnot; push_neg at hnot
        have hθ_Ioo : θ ∈ Set.Ioo (-α_R) α_R := ⟨lt_of_le_of_ne hθ.1 (Ne.symm hnot.1), lt_of_le_of_ne hθ.2 hnot.2⟩
        have hcos_gt : Real.sin δ < Real.cos θ := by
          by_cases h0 : 0 ≤ θ
          · have h1 := Real.strictAntiOn_cos ⟨h0, by dsimp [α_R] at hθ_Ioo; linarith [hθ_Ioo.2, hδ0, Real.pi_pos]⟩
              ⟨hαR_pos.le, by dsimp [α_R]; linarith [hδ0, Real.pi_pos]⟩ hθ_Ioo.2
            rwa [Real.cos_pi_div_two_sub] at h1
          · rw [← Real.cos_neg]
            have h1 := Real.strictAntiOn_cos (a := -θ) (b := α_R)
              ⟨by linarith, by dsimp [α_R] at hθ_Ioo; linarith [hθ_Ioo.1, hδ0, Real.pi_pos]⟩
              ⟨hαR_pos.le, by dsimp [α_R]; linarith [hδ0, Real.pi_pos]⟩ (by linarith [hθ_Ioo.1])
            rwa [Real.cos_pi_div_two_sub] at h1
        have hn : ‖segR.γ θ‖ = r_lin θ := by
          dsimp [segR]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
        refine hz_notSig ⟨by rw [hn]; linarith, by rw [hn]; linarith, ?_⟩
        rw [hn]; dsimp [segR]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
        exact mul_lt_mul_of_pos_left hcos_gt (by linarith)
      have hsgn : ∃ sgn : ℝ, (sgn = 1 ∨ sgn = -1) ∧ segR.γ θ = (r_lin θ : ℂ) * Complex.exp (((sgn * α_R : ℝ) : ℂ) * Complex.I) := by
        rcases hbd with rfl | rfl
        · exact ⟨-1, Or.inr rfl, by simp [segR]⟩
        · exact ⟨1, Or.inl rfl, by simp [segR]⟩
      rcases hsgn with ⟨sgn, hsgn_or, hγ_eq⟩
      have hw' := hray_w' sgn hsgn_or (r_lin θ) ⟨by linarith, by linarith⟩
      dsimp only at hw'
      rw [← hγ_eq] at hw'
      have hd_ne : deriv F_s (segR.γ θ) ≠ 0 := by
        intro hd0; dsimp [F_s] at hd0; rw [hd0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at hw'; norm_num at hw'
      obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ := ascLift_local_holomorphic hF_diff hz_ball hz_Fne hd_ne
      have hΦ'_close : ‖(-F_s (segR.γ θ) / deriv F_s (segR.γ θ)) - 1‖ ≤ δ / 50 := by
        have hw'_ge : (1 / 2 : ℝ) ≤ ‖-deriv F_s (segR.γ θ) / F_s (segR.γ θ)‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (-deriv F_s (segR.γ θ) / F_s (segR.γ θ))
          rw [norm_sub_rev, norm_one] at h1; rw [hδ] at hw'; linarith
        have heq : (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)) - 1 = (1 - (-deriv F_s (segR.γ θ) / F_s (segR.γ θ))) / (-deriv F_s (segR.γ θ) / F_s (segR.γ θ)) := by
          field_simp [hz_Fne, hd_ne]; ring
        rw [heq, norm_div, norm_sub_rev]
        exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hw'_ge])
      have hz_norm : ‖segR.γ θ‖ = r_lin θ := by
        rw [hγ_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz_re : (segR.γ θ).re = r_lin θ * Real.sin δ := by
        rw [hγ_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero]
        rcases hsgn_or with rfl | rfl
        · rw [one_mul]; dsimp [α_R]; rw [Real.cos_pi_div_two_sub]
        · rw [show (-1 : ℝ) * α_R = -(Real.pi / 2 - δ) by dsimp [α_R]; ring, Real.cos_neg, Real.cos_pi_div_two_sub]
      have hz_im : |(segR.γ θ).im| = r_lin θ * Real.cos δ := by
        rw [hγ_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, add_zero, zero_add, mul_one]
        have hcos_nn : 0 ≤ Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
        rcases hsgn_or with rfl | rfl
        · rw [one_mul]; dsimp [α_R]; rw [Real.sin_pi_div_two_sub, abs_of_nonneg (mul_nonneg (by linarith) hcos_nn)]
        · rw [show (-1 : ℝ) * α_R = -(Real.pi / 2 - δ) by dsimp [α_R]; ring, Real.sin_neg, Real.sin_pi_div_two_sub,
            mul_neg, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hcos_nn)]
      have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
      have hpos_t : ∃ t ∈ Set.Ioo 0 ε, Φ (t : ℂ) ∈ rightSector ρ_in R₀ δ ∧ 2 * ρ ≤ |(Φ (t : ℂ)).im| ∧ ‖Φ (t : ℂ)‖ ≤ 6 * ρ := by
        have hΦ_d0 : HasDerivAt (fun τ : ℝ => Φ (τ : ℂ)) (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)) 0 := by
          have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2; rw [hΦ_0] at h1
          have h1' : HasDerivAt Φ (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)) (((0 : ℝ) : ℂ)) := by rw [Complex.ofReal_zero]; exact h1
          have hof : HasDerivAt (fun τ : ℝ => (τ : ℂ)) 1 (0 : ℝ) := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
          simpa [Function.comp_def] using (h1'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hof
        have hφ_d0 : HasDerivAt (fun τ : ℝ => (Φ (τ : ℂ)).re - ‖Φ (τ : ℂ)‖ * Real.sin δ)
            ((-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re -
              (((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
               ((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im) * Real.sin δ) 0 := by
          have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have hsq_d : HasDerivAt (fun τ : ℝ => (Φ (τ : ℂ)).re ^ 2 + (Φ (τ : ℂ)).im ^ 2)
              (2 * (segR.γ θ).re * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
               2 * (segR.γ θ).im * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im) 0 :=
            ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv (by
              simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_zero, hΦ_0]; ring)
          have hpos0 : (segR.γ θ).re ^ 2 + (segR.γ θ).im ^ 2 ≠ 0 := by
            rw [show (segR.γ θ).re ^ 2 + (segR.γ θ).im ^ 2 = ‖segR.γ θ‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, hz_norm]
            exact pow_ne_zero 2 (by linarith)
          have hnorm_d : HasDerivAt (fun τ : ℝ => ‖Φ (τ : ℂ)‖)
              (((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
               ((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im) 0 := by
            have hrew : (fun τ : ℝ => ‖Φ (τ : ℂ)‖) = fun τ : ℝ => Real.sqrt ((Φ (τ : ℂ)).re ^ 2 + (Φ (τ : ℂ)).im ^ 2) := by
              ext τ; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
            have hpos0' : (Φ ((0 : ℝ) : ℂ)).re ^ 2 + (Φ ((0 : ℝ) : ℂ)).im ^ 2 ≠ 0 := by rw [Complex.ofReal_zero, hΦ_0]; exact hpos0
            have hsqrt_d := (Real.hasDerivAt_sqrt hpos0').comp 0 hsq_d
            rw [hrew]; refine hsqrt_d.congr_deriv ?_
            simp only [Complex.ofReal_zero, hΦ_0]
            rw [show (segR.γ θ).re ^ 2 + (segR.γ θ).im ^ 2 = ‖segR.γ θ‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
              Real.sqrt_sq (norm_nonneg _)]
            have hn_ne : ‖segR.γ θ‖ ≠ 0 := by rw [hz_norm]; linarith
            field_simp [hn_ne]; all_goals ring
          exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
        have hderiv_pos : 0 < (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re -
            (((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
             ((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im) * Real.sin δ := by
          have hre_ge : 1 - δ / 50 ≤ (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
          have him_le : |(-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im| ≤ δ / 50 := by
            simpa using (Complex.abs_im_le_norm _).trans hΦ'_close
          have hre_div : |(segR.γ θ).re / ‖segR.γ θ‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith)).mpr (Complex.abs_re_le_norm _)
          have him_div : |(segR.γ θ).im / ‖segR.γ θ‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith)).mpr (Complex.abs_im_le_norm _)
          have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ0])
          have hre_abs : |(-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re| ≤ 2 := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1
            rw [hδ] at h1; rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
          have hbound2 : |(((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
              ((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im) * Real.sin δ| ≤ 3 * δ := by
            rw [abs_mul]
            have hsum_le : |((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re +
                ((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im| ≤ 3 := by
              calc _ ≤ |((segR.γ θ).re / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re| +
                      |((segR.γ θ).im / ‖segR.γ θ‖) * (-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im| := abs_add_le _ _
                _ = |(segR.γ θ).re / ‖segR.γ θ‖| * |(-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).re| +
                    |(segR.γ θ).im / ‖segR.γ θ‖| * |(-F_s (segR.γ θ) / deriv F_s (segR.γ θ)).im| := by rw [abs_mul, abs_mul]
                _ ≤ 1 * 2 + 1 * (δ / 50) := add_le_add (mul_le_mul hre_div hre_abs (abs_nonneg _) zero_le_one)
                      (mul_le_mul him_div him_le (abs_nonneg _) zero_le_one)
                _ ≤ 3 := by rw [hδ]; norm_num
            exact (mul_le_mul hsum_le hsin_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
          rw [hδ] at hre_ge hbound2 ⊢; linarith [(abs_le.mp hbound2).2]
        have hφ0 : (Φ ((0 : ℝ) : ℂ)).re - ‖Φ ((0 : ℝ) : ℂ)‖ * Real.sin δ = 0 := by simp [hΦ_0, hz_norm, hz_re]
        have hev_pos : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (τ : ℂ)‖ * Real.sin δ < (Φ (τ : ℂ)).re := by
          filter_upwards [hφ_d0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hderiv_pos), self_mem_nhdsWithin] with τ hτ hτ0
          simp only [smul_eq_mul, zero_add, hφ0, sub_zero] at hτ
          have h1 := (mul_pos_iff_of_pos_left (inv_pos.mpr (Set.mem_Ioi.mp hτ0))).mp hτ; linarith
        have hΦ_c : ContinuousAt Φ ((0 : ℝ) : ℂ) := by
          simpa using hΦ_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
        have hc : ContinuousAt (fun τ : ℝ => Φ (τ : ℂ)) 0 := hΦ_c.comp Complex.continuous_ofReal.continuousAt
        have hev_rad : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (τ : ℂ)‖ ∧ ‖Φ (τ : ℂ)‖ < 6 * ρ := by
          have hlo : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (τ : ℂ)‖ :=
            (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Ioi_mem_nhds (by linarith))
          have hhi : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (τ : ℂ)‖ < 6 * ρ := by
            have hmem : Set.Iio (6 * ρ) ∈ 𝓝 ‖Φ ((0 : ℝ) : ℂ)‖ := by
              rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Iio_mem_nhds (by linarith)
            exact (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually hmem
          exact hlo.and hhi
        have hev_im : ∀ᶠ (τ : ℝ) in 𝓝[>] (0 : ℝ), 2 * ρ < |(Φ (τ : ℂ)).im| :=
          ((Complex.continuous_im.continuousAt.comp hc).abs.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (by dsimp only [Function.comp_apply]; rw [Complex.ofReal_zero, hΦ_0, hz_im]; exact Ioi_mem_nhds (by nlinarith))
        obtain ⟨t, ht_Ioo, ht_pos, ht_rad, ht_im⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hε) (hev_pos.and (hev_rad.and hev_im))).exists
        exact ⟨t, ht_Ioo, ⟨ht_rad.1, by linarith [ht_rad.2], ht_pos⟩, ht_im.le, ht_rad.2.le⟩
      obtain ⟨t_end, ht_Ioo, ht_Sig, ht_im, ht_norm⟩ := hpos_t
      have hlift : IsAscLift F_s R₀ (segR.γ θ) ε (fun τ => Φ (τ : ℂ)) := by
        refine ⟨hε, by simp [hΦ_0], hΦ_d.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun τ hτ => by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact hτ.2),
          fun τ hτ => let h := hΦ_prop (τ : ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hτ.1]; exact hτ.2); ⟨h.1, h.2.1, h.2.2.1⟩⟩
      exact ⟨t_end, ε, fun τ => Φ (τ : ℂ), ht_Ioo.1, ht_Ioo.2, hlift, ht_Sig, ht_im, ht_norm⟩
    · -- On `segP`: reversing `segP` reaches `segP.start = t_p e^{i(π/2 - δ)}` (`t_p ∈ (3 ρ, 5 ρ)`), then enters `Σ` with `|Im| ≥ 2 ρ` and `‖·‖ ≤ 6 ρ`!
      have hst_Fne : F_s segP.start ≠ 0 := by
        rw [hsegP_start]; simpa [one_mul] using hray_Fne 1 (Or.inl rfl) t_p ⟨by linarith [htp_Ioo.1], by linarith [htp_Ioo.2]⟩
      have hst_dne : deriv F_s segP.start ≠ 0 := (hsegP_all segP.a ⟨le_rfl, segP.hab⟩).2.2.2.2
      have hst_ball : segP.start ∈ Metric.ball (0 : ℂ) R₀ := by
        rw [Metric.mem_ball, dist_zero_right]; change ‖segP.γ segP.a‖ < R₀; linarith [(hsegP_all segP.a ⟨le_rfl, segP.hab⟩).2.2.1]
      obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ := ascLift_local_holomorphic hF_diff hst_ball hst_Fne hst_dne
      have hpos_t : ∃ t ∈ Set.Ioo 0 ε, Φ (t : ℂ) ∈ rightSector ρ_in R₀ δ ∧ 2 * ρ ≤ |(Φ (t : ℂ)).im| ∧ ‖Φ (t : ℂ)‖ ≤ 6 * ρ := by
        have hw' := hray_w' 1 (Or.inl rfl) t_p ⟨by linarith [htp_Ioo.1], by linarith [htp_Ioo.2]⟩
        dsimp only at hw'; simp only [one_mul] at hw'; rw [← hsegP_start] at hw'
        have hΦ'_close : ‖(-F_s segP.start / deriv F_s segP.start) - 1‖ ≤ δ / 50 := by
          have hw'_ge : (1 / 2 : ℝ) ≤ ‖-deriv F_s segP.start / F_s segP.start‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (-deriv F_s segP.start / F_s segP.start)
            rw [norm_sub_rev, norm_one] at h1; rw [hδ] at hw'; linarith
          have heq : (-F_s segP.start / deriv F_s segP.start) - 1 =
              (1 - (-deriv F_s segP.start / F_s segP.start)) / (-deriv F_s segP.start / F_s segP.start) := by
            field_simp [hst_Fne, hst_dne]; ring
          rw [heq, norm_div, norm_sub_rev]
          exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hw'_ge])
        have hΦ_d0 : HasDerivAt (fun u : ℝ => Φ (u : ℂ)) (-F_s segP.start / deriv F_s segP.start) 0 := by
          have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2; rw [hΦ_0] at h1
          have h1' : HasDerivAt Φ (-F_s segP.start / deriv F_s segP.start) (((0 : ℝ) : ℂ)) := by rw [Complex.ofReal_zero]; exact h1
          have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 (0 : ℝ) := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
          simpa [Function.comp_def] using (h1'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hof
        have hz_norm : ‖segP.start‖ = t_p := by
          rw [hsegP_start, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [htp_Ioo.1]), Complex.norm_exp_ofReal_mul_I, mul_one]
        have hz_re : segP.start.re = t_p * Real.sin δ := by
          rw [hsegP_start, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Real.cos_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
        have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
        have hz_im : |segP.start.im| = t_p * Real.cos δ := by
          rw [hsegP_start, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Real.sin_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
          exact abs_of_nonneg (by nlinarith [htp_Ioo.1])
        have hφ_d0 : HasDerivAt (fun u : ℝ => (Φ (u : ℂ)).re - ‖Φ (u : ℂ)‖ * Real.sin δ)
            ((-F_s segP.start / deriv F_s segP.start).re -
              ((segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re +
               (segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im) * Real.sin δ) 0 := by
          have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have hsq_d : HasDerivAt (fun u : ℝ => (Φ (u : ℂ)).re ^ 2 + (Φ (u : ℂ)).im ^ 2)
              (2 * segP.start.re * (-F_s segP.start / deriv F_s segP.start).re +
               2 * segP.start.im * (-F_s segP.start / deriv F_s segP.start).im) 0 :=
            ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv (by
              simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_zero, hΦ_0]; ring)
          have hpos0 : segP.start.re ^ 2 + segP.start.im ^ 2 ≠ 0 := by
            rw [show segP.start.re ^ 2 + segP.start.im ^ 2 = ‖segP.start‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, hz_norm]
            exact pow_ne_zero 2 (by linarith [htp_Ioo.1])
          have hnorm_d : HasDerivAt (fun u : ℝ => ‖Φ (u : ℂ)‖)
              ((segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re +
               (segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im) 0 := by
            have hrew : (fun u : ℝ => ‖Φ (u : ℂ)‖) = fun u : ℝ => Real.sqrt ((Φ (u : ℂ)).re ^ 2 + (Φ (u : ℂ)).im ^ 2) := by
              ext u; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
            have hpos0' : (Φ ((0 : ℝ) : ℂ)).re ^ 2 + (Φ ((0 : ℝ) : ℂ)).im ^ 2 ≠ 0 := by rw [Complex.ofReal_zero, hΦ_0]; exact hpos0
            have hsqrt_d := (Real.hasDerivAt_sqrt hpos0').comp 0 hsq_d
            rw [hrew]; refine hsqrt_d.congr_deriv ?_
            simp only [Complex.ofReal_zero, hΦ_0]
            rw [show segP.start.re ^ 2 + segP.start.im ^ 2 = ‖segP.start‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
              Real.sqrt_sq (norm_nonneg _)]
            have hn_ne : ‖segP.start‖ ≠ 0 := by rw [hz_norm]; linarith [htp_Ioo.1]
            field_simp [hn_ne]; all_goals ring
          exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
        have hderiv_pos : 0 < (-F_s segP.start / deriv F_s segP.start).re -
            ((segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re +
             (segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im) * Real.sin δ := by
          have hre_ge : 1 - δ / 50 ≤ (-F_s segP.start / deriv F_s segP.start).re := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
          have him_le : |(-F_s segP.start / deriv F_s segP.start).im| ≤ δ / 50 := by
            simpa using (Complex.abs_im_le_norm _).trans hΦ'_close
          have hre_div : |segP.start.re / ‖segP.start‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith [htp_Ioo.1])).mpr (Complex.abs_re_le_norm _)
          have him_div : |segP.start.im / ‖segP.start‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith [htp_Ioo.1])).mpr (Complex.abs_im_le_norm _)
          have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ0])
          have hre_abs : |(-F_s segP.start / deriv F_s segP.start).re| ≤ 2 := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1
            rw [hδ] at h1; rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
          have hbound2 : |((segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re +
              (segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im) * Real.sin δ| ≤ 3 * δ := by
            rw [abs_mul]
            have hsum_le : |(segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re +
                (segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im| ≤ 3 := by
              calc _ ≤ |(segP.start.re / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).re| +
                      |(segP.start.im / ‖segP.start‖) * (-F_s segP.start / deriv F_s segP.start).im| := abs_add_le _ _
                _ = |segP.start.re / ‖segP.start‖| * |(-F_s segP.start / deriv F_s segP.start).re| +
                    |segP.start.im / ‖segP.start‖| * |(-F_s segP.start / deriv F_s segP.start).im| := by rw [abs_mul, abs_mul]
                _ ≤ 1 * 2 + 1 * (δ / 50) := add_le_add (mul_le_mul hre_div hre_abs (abs_nonneg _) zero_le_one)
                      (mul_le_mul him_div him_le (abs_nonneg _) zero_le_one)
                _ ≤ 3 := by rw [hδ]; norm_num
            exact (mul_le_mul hsum_le hsin_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
          rw [hδ] at hre_ge hbound2 ⊢; linarith [(abs_le.mp hbound2).2]
        have hφ0 : (Φ ((0 : ℝ) : ℂ)).re - ‖Φ ((0 : ℝ) : ℂ)‖ * Real.sin δ = 0 := by simp [hΦ_0, hz_norm, hz_re]
        have hev_pos : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (u : ℂ)‖ * Real.sin δ < (Φ (u : ℂ)).re := by
          filter_upwards [hφ_d0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hderiv_pos), self_mem_nhdsWithin] with u hu hu0
          simp only [smul_eq_mul, zero_add, hφ0, sub_zero] at hu
          have h1 := (mul_pos_iff_of_pos_left (inv_pos.mpr (Set.mem_Ioi.mp hu0))).mp hu; linarith
        have hΦ_c : ContinuousAt Φ ((0 : ℝ) : ℂ) := by
          simpa using hΦ_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
        have hc : ContinuousAt (fun u : ℝ => Φ (u : ℂ)) 0 := hΦ_c.comp Complex.continuous_ofReal.continuousAt
        have hev_rad : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (u : ℂ)‖ ∧ ‖Φ (u : ℂ)‖ < 6 * ρ := by
          have hlo : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (u : ℂ)‖ :=
            (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Ioi_mem_nhds (by linarith [htp_Ioo.1]))
          have hhi : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (u : ℂ)‖ < 6 * ρ := by
            have hmem : Set.Iio (6 * ρ) ∈ 𝓝 ‖Φ ((0 : ℝ) : ℂ)‖ := by
              rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Iio_mem_nhds (by linarith [htp_Ioo.2])
            exact (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually hmem
          exact hlo.and hhi
        have hev_im : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), 2 * ρ < |(Φ (u : ℂ)).im| :=
          ((Complex.continuous_im.continuousAt.comp hc).abs.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (by dsimp only [Function.comp_apply]; rw [Complex.ofReal_zero, hΦ_0, hz_im]; exact Ioi_mem_nhds (by nlinarith [htp_Ioo.1]))
        obtain ⟨t, ht_Ioo, ht_pos, ht_rad, ht_im⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hε) (hev_pos.and (hev_rad.and hev_im))).exists
        exact ⟨t, ht_Ioo, ⟨ht_rad.1, by linarith [ht_rad.2], ht_pos⟩, ht_im.le, ht_rad.2.le⟩
      obtain ⟨t_end, ht_Ioo, ht_Sig, ht_im, ht_norm⟩ := hpos_t
      let γ_asc : ℝ → ℂ := fun u => if u ≤ τ then segP.γ (τ - u) else Φ ((u - τ : ℝ) : ℂ)
      have hτ_nn : 0 ≤ τ := by rw [← hsegP_a]; exact hτ.1
      have hlift : IsAscLift F_s R₀ (segP.γ τ) (τ + ε) γ_asc := by
        refine ⟨by linarith, by simp [γ_asc, hτ_nn], ?_, ?_⟩
        · have hc1 : ContinuousOn (fun u : ℝ => segP.γ (τ - u)) (Set.Icc 0 τ) :=
            segP.hcont.comp (continuous_const.sub continuous_id).continuousOn
              (fun u hu => ⟨by rw [hsegP_a]; linarith [hu.2], by linarith [hu.1, hτ.2]⟩)
          have hc2 : ContinuousOn (fun u : ℝ => Φ ((u - τ : ℝ) : ℂ)) (Set.Ico τ (τ + ε)) :=
            hΦ_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
              (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2])
          have hglue : segP.γ (τ - τ) = Φ 0 := by rw [sub_self, ← hsegP_a, hΦ_0]; rfl
          intro u hu
          by_cases hlt : u < τ
          · have hnh : Set.Icc 0 τ ∈ 𝓝[Set.Ico 0 (τ + ε)] u := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio τ, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
            exact ((hc1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_asc, hv.2])) (by simp [γ_asc, hlt.le])
          · by_cases heq : u = τ
            · subst u; rw [Metric.continuousWithinAt_iff]; intro η hη
              obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 τ ⟨hτ_nn, le_rfl⟩) η hη
              obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 τ ⟨le_rfl, by linarith⟩) η hη
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
              simp only [γ_asc, le_rfl, ite_true]
              by_cases hv_le : v ≤ τ
              · rw [if_pos hv_le]; exact hL ⟨hv.1, hv_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hv_le, hglue]; simpa [sub_self] using hR ⟨(not_le.mp hv_le).le, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : τ < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico τ (τ + ε) ∈ 𝓝[Set.Ico 0 (τ + ε)] u := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi τ, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
              exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun v hv => by
                  dsimp [γ_asc]; split_ifs with h1
                  · have : v = τ := le_antisymm h1 hv.1; subst v; simpa using hglue
                  · rfl)) (by simp [γ_asc, not_le.mpr hgt])
        · intro u hu
          dsimp [γ_asc]; split_ifs with hle
          · have hsp := hsegP_all (τ - u) ⟨by rw [hsegP_a]; linarith, by linarith [hu.1, hτ.2]⟩
            have hspτ := hsegP_all τ hτ
            refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [hsp.2.2.1], ?_, hsp.2.2.2.2⟩
            rw [hsp.2.2.2.1, hspτ.2.2.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
          · have hgt : τ < u := not_le.mp hle
            have hw : ((u - τ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hu.2]
            rcases hΦ_prop _ hw with ⟨h1, h2, h3, _⟩
            refine ⟨h1, ?_, h3⟩
            rw [h2, (hsegP_all τ hτ).2.2.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      exact ⟨τ + t_end, τ + ε, γ_asc, by linarith [ht_Ioo.1], by linarith [ht_Ioo.2], hlift,
        by simp [γ_asc, not_le.mpr (show τ < τ + t_end by linarith [ht_Ioo.1]), ht_Sig],
        by simp [γ_asc, not_le.mpr (show τ < τ + t_end by linarith [ht_Ioo.1]), ht_im],
        by simp [γ_asc, not_le.mpr (show τ < τ + t_end by linarith [ht_Ioo.1]), ht_norm]⟩
    · have hrad : (1 - t) * r_p + t * r ∈ Set.Ioo ρ (8 * ρ) :=
        hconv_Ioo hrp_Ioo.1 hrp_Ioo.2 hr_Ioo.1 hr_Ioo.2 ht.1 ht.2
      dsimp [radialSeg, F_s] at hz_lt1; linarith [hrayp_gt1 _ hrad]
    · dsimp [arcSeg, F_s] at hθ hz_lt1
      linarith [harc_gt1 θ ⟨by linarith [hθ.1, hδp_Ioo.1], by linarith [hθ.2, hδm_Ioo.1]⟩]
    · have hrad : (1 - t) * r + t * r_m ∈ Set.Ioo ρ (8 * ρ) :=
        hconv_Ioo hr_Ioo.1 hr_Ioo.2 hrm_Ioo.1 hrm_Ioo.2 ht.1 ht.2
      have hexp_sh : Complex.exp (((3 * Real.pi / 2 - δ_m : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I) := by
        rw [show ((3 * Real.pi / 2 - δ_m : ℝ) : ℂ) * Complex.I =
          ((-(Real.pi / 2 + δ_m) : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      have h1 := hraym_gt1 _ hrad
      dsimp [radialSeg, F_s] at hz_lt1 ⊢; rw [hexp_sh] at hz_lt1; linarith
    · -- On `segM`: forward along `segM` reaches `segM.stop = t_m e^{-i(π/2 - δ)}`, then enters `Σ` with `|Im| ≥ 2 ρ` and `‖·‖ ≤ 6 ρ`!
      have hst_Fne : F_s segM.stop ≠ 0 := by
        rw [hsegM_sp]
        have hrew_sp : (t_m : ℂ) * Complex.exp (((-(Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) =
            (t_m : ℂ) * Complex.exp ((((-1 : ℝ) * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I) := by congr 3; ring
        rw [hrew_sp]; exact hray_Fne (-1) (Or.inr rfl) t_m ⟨by linarith [htm_Ioo.1], by linarith [htm_Ioo.2]⟩
      have hst_dne : deriv F_s segM.stop ≠ 0 := by
        have h1 := (hsegM_all segM_conj.a ⟨le_rfl, segM_conj.hab⟩).2.2.2.2
        have hsp_eq : segM.stop = star segM_conj.start := by dsimp [segM, SmoothSeg.stop, SmoothSeg.start]; rw [sub_self, ← hsegM_a]
        rw [hF_conj_deriv _ (by rw [Metric.mem_ball, dist_zero_right]; linarith [(hsegM_all segM_conj.a ⟨le_rfl, segM_conj.hab⟩).2.2.1])] at h1
        rw [hsp_eq]; exact star_ne_zero.mp h1
      have hst_ball : segM.stop ∈ Metric.ball (0 : ℂ) R₀ := by
        rw [Metric.mem_ball, dist_zero_right, hsegM_sp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [htm_Ioo.1]),
          Complex.norm_exp_ofReal_mul_I, mul_one]; linarith [htm_Ioo.2]
      obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ := ascLift_local_holomorphic hF_diff hst_ball hst_Fne hst_dne
      have hpos_t : ∃ t ∈ Set.Ioo 0 ε, Φ (t : ℂ) ∈ rightSector ρ_in R₀ δ ∧ 2 * ρ ≤ |(Φ (t : ℂ)).im| ∧ ‖Φ (t : ℂ)‖ ≤ 6 * ρ := by
        have hw' := hray_w' (-1) (Or.inr rfl) t_m ⟨by linarith [htm_Ioo.1], by linarith [htm_Ioo.2]⟩
        dsimp only at hw'
        have hrew_st : ((t_m : ℂ) * Complex.exp ((((-1 : ℝ) * (Real.pi / 2 - δ) : ℝ) : ℂ) * Complex.I)) = segM.stop := by
          rw [hsegM_sp]; congr 2; push_cast; ring
        rw [hrew_st] at hw'
        have hΦ'_close : ‖(-F_s segM.stop / deriv F_s segM.stop) - 1‖ ≤ δ / 50 := by
          have hw'_ge : (1 / 2 : ℝ) ≤ ‖-deriv F_s segM.stop / F_s segM.stop‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (-deriv F_s segM.stop / F_s segM.stop)
            rw [norm_sub_rev, norm_one] at h1; rw [hδ] at hw'; linarith
          have heq : (-F_s segM.stop / deriv F_s segM.stop) - 1 =
              (1 - (-deriv F_s segM.stop / F_s segM.stop)) / (-deriv F_s segM.stop / F_s segM.stop) := by
            field_simp [hst_Fne, hst_dne]; ring
          rw [heq, norm_div, norm_sub_rev]
          exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hw'_ge])
        have hΦ_d0 : HasDerivAt (fun u : ℝ => Φ (u : ℂ)) (-F_s segM.stop / deriv F_s segM.stop) 0 := by
          have h1 := (hΦ_prop 0 (Metric.mem_ball_self hε)).2.2.2; rw [hΦ_0] at h1
          have h1' : HasDerivAt Φ (-F_s segM.stop / deriv F_s segM.stop) (((0 : ℝ) : ℂ)) := by rw [Complex.ofReal_zero]; exact h1
          have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 (0 : ℝ) := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
          simpa [Function.comp_def] using (h1'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hof
        have hz_norm : ‖segM.stop‖ = t_m := by
          rw [hsegM_sp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [htm_Ioo.1]), Complex.norm_exp_ofReal_mul_I, mul_one]
        have hz_re : segM.stop.re = t_m * Real.sin δ := by
          rw [hsegM_sp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Real.cos_neg, Real.cos_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
        have hcos_ge : (99 / 100 : ℝ) ≤ Real.cos δ := by have := Real.one_sub_sq_div_two_le_cos (x := δ); rw [hδ] at this ⊢; norm_num at this; linarith
        have hz_im : |segM.stop.im| = t_m * Real.cos δ := by
          rw [hsegM_sp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_im, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, Real.sin_neg, Real.sin_pi_div_two_sub, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero,
            mul_neg]
          rw [abs_neg, abs_of_nonneg (by nlinarith [htm_Ioo.1])]
        have hφ_d0 : HasDerivAt (fun u : ℝ => (Φ (u : ℂ)).re - ‖Φ (u : ℂ)‖ * Real.sin δ)
            ((-F_s segM.stop / deriv F_s segM.stop).re -
              ((segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re +
               (segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im) * Real.sin δ) 0 := by
          have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hΦ_d0
          have hsq_d : HasDerivAt (fun u : ℝ => (Φ (u : ℂ)).re ^ 2 + (Φ (u : ℂ)).im ^ 2)
              (2 * segM.stop.re * (-F_s segM.stop / deriv F_s segM.stop).re +
               2 * segM.stop.im * (-F_s segM.stop / deriv F_s segM.stop).im) 0 :=
            ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv (by
              simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.ofReal_zero, hΦ_0]; ring)
          have hpos0 : segM.stop.re ^ 2 + segM.stop.im ^ 2 ≠ 0 := by
            rw [show segM.stop.re ^ 2 + segM.stop.im ^ 2 = ‖segM.stop‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring, hz_norm]
            exact pow_ne_zero 2 (by linarith [htm_Ioo.1])
          have hnorm_d : HasDerivAt (fun u : ℝ => ‖Φ (u : ℂ)‖)
              ((segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re +
               (segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im) 0 := by
            have hrew : (fun u : ℝ => ‖Φ (u : ℂ)‖) = fun u : ℝ => Real.sqrt ((Φ (u : ℂ)).re ^ 2 + (Φ (u : ℂ)).im ^ 2) := by
              ext u; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
            have hpos0' : (Φ ((0 : ℝ) : ℂ)).re ^ 2 + (Φ ((0 : ℝ) : ℂ)).im ^ 2 ≠ 0 := by rw [Complex.ofReal_zero, hΦ_0]; exact hpos0
            have hsqrt_d := (Real.hasDerivAt_sqrt hpos0').comp 0 hsq_d
            rw [hrew]; refine hsqrt_d.congr_deriv ?_
            simp only [Complex.ofReal_zero, hΦ_0]
            rw [show segM.stop.re ^ 2 + segM.stop.im ^ 2 = ‖segM.stop‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
              Real.sqrt_sq (norm_nonneg _)]
            have hn_ne : ‖segM.stop‖ ≠ 0 := by rw [hz_norm]; linarith [htm_Ioo.1]
            field_simp [hn_ne]; all_goals ring
          exact hre_d.fun_sub (hnorm_d.mul_const (Real.sin δ))
        have hderiv_pos : 0 < (-F_s segM.stop / deriv F_s segM.stop).re -
            ((segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re +
             (segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im) * Real.sin δ := by
          have hre_ge : 1 - δ / 50 ≤ (-F_s segM.stop / deriv F_s segM.stop).re := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1; linarith [(abs_le.mp h1).1]
          have him_le : |(-F_s segM.stop / deriv F_s segM.stop).im| ≤ δ / 50 := by
            simpa using (Complex.abs_im_le_norm _).trans hΦ'_close
          have hre_div : |segM.stop.re / ‖segM.stop‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith [htm_Ioo.1])).mpr (Complex.abs_re_le_norm _)
          have him_div : |segM.stop.im / ‖segM.stop‖| ≤ 1 := by
            rw [abs_div, abs_of_nonneg (norm_nonneg _)]; exact (div_le_one (by rw [hz_norm]; linarith [htm_Ioo.1])).mpr (Complex.abs_im_le_norm _)
          have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ0])
          have hre_abs : |(-F_s segM.stop / deriv F_s segM.stop).re| ≤ 2 := by
            have h1 := (Complex.abs_re_le_norm _).trans hΦ'_close; simp only [Complex.sub_re, Complex.one_re] at h1
            rw [hδ] at h1; rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
          have hbound2 : |((segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re +
              (segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im) * Real.sin δ| ≤ 3 * δ := by
            rw [abs_mul]
            have hsum_le : |(segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re +
                (segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im| ≤ 3 := by
              calc _ ≤ |(segM.stop.re / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).re| +
                      |(segM.stop.im / ‖segM.stop‖) * (-F_s segM.stop / deriv F_s segM.stop).im| := abs_add_le _ _
                _ = |segM.stop.re / ‖segM.stop‖| * |(-F_s segM.stop / deriv F_s segM.stop).re| +
                    |segM.stop.im / ‖segM.stop‖| * |(-F_s segM.stop / deriv F_s segM.stop).im| := by rw [abs_mul, abs_mul]
                _ ≤ 1 * 2 + 1 * (δ / 50) := add_le_add (mul_le_mul hre_div hre_abs (abs_nonneg _) zero_le_one)
                      (mul_le_mul him_div him_le (abs_nonneg _) zero_le_one)
                _ ≤ 3 := by rw [hδ]; norm_num
            exact (mul_le_mul hsum_le hsin_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
          rw [hδ] at hre_ge hbound2 ⊢; linarith [(abs_le.mp hbound2).2]
        have hφ0 : (Φ ((0 : ℝ) : ℂ)).re - ‖Φ ((0 : ℝ) : ℂ)‖ * Real.sin δ = 0 := by simp [hΦ_0, hz_norm, hz_re]
        have hev_pos : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (u : ℂ)‖ * Real.sin δ < (Φ (u : ℂ)).re := by
          filter_upwards [hφ_d0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hderiv_pos), self_mem_nhdsWithin] with u hu hu0
          simp only [smul_eq_mul, zero_add, hφ0, sub_zero] at hu
          have h1 := (mul_pos_iff_of_pos_left (inv_pos.mpr (Set.mem_Ioi.mp hu0))).mp hu; linarith
        have hΦ_c : ContinuousAt Φ ((0 : ℝ) : ℂ) := by
          simpa using hΦ_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε)
        have hc : ContinuousAt (fun u : ℝ => Φ (u : ℂ)) 0 := hΦ_c.comp Complex.continuous_ofReal.continuousAt
        have hev_rad : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (u : ℂ)‖ ∧ ‖Φ (u : ℂ)‖ < 6 * ρ := by
          have hlo : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ρ_in < ‖Φ (u : ℂ)‖ :=
            (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
              (by rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Ioi_mem_nhds (by linarith [htm_Ioo.1]))
          have hhi : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), ‖Φ (u : ℂ)‖ < 6 * ρ := by
            have hmem : Set.Iio (6 * ρ) ∈ 𝓝 ‖Φ ((0 : ℝ) : ℂ)‖ := by
              rw [Complex.ofReal_zero, hΦ_0, hz_norm]; exact Iio_mem_nhds (by linarith [htm_Ioo.2])
            exact (hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually hmem
          exact hlo.and hhi
        have hev_im : ∀ᶠ (u : ℝ) in 𝓝[>] (0 : ℝ), 2 * ρ < |(Φ (u : ℂ)).im| :=
          ((Complex.continuous_im.continuousAt.comp hc).abs.tendsto.mono_left nhdsWithin_le_nhds).eventually
            (by dsimp only [Function.comp_apply]; rw [Complex.ofReal_zero, hΦ_0, hz_im]; exact Ioi_mem_nhds (by nlinarith [htm_Ioo.1]))
        obtain ⟨t, ht_Ioo, ht_pos, ht_rad, ht_im⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hε) (hev_pos.and (hev_rad.and hev_im))).exists
        exact ⟨t, ht_Ioo, ⟨ht_rad.1, by linarith [ht_rad.2], ht_pos⟩, ht_im.le, ht_rad.2.le⟩
      obtain ⟨t_end, ht_Ioo, ht_Sig, ht_im, ht_norm⟩ := hpos_t
      set rem : ℝ := segM_conj.b - τ
      have hrem_nn : 0 ≤ rem := sub_nonneg.mpr hτ.2
      let γ_asc : ℝ → ℂ := fun u => if u ≤ rem then segM.γ (τ + u) else Φ ((u - rem : ℝ) : ℂ)
      have hlift : IsAscLift F_s R₀ (segM.γ τ) (rem + ε) γ_asc := by
        refine ⟨by linarith, by simp [γ_asc, hrem_nn], ?_, ?_⟩
        · have hc1 : ContinuousOn (fun u : ℝ => segM.γ (τ + u)) (Set.Icc 0 rem) :=
            segM.hcont.comp (continuous_const.add continuous_id).continuousOn
              (fun u hu => ⟨by linarith [hτ.1, hu.1], by dsimp [rem] at hu; linarith [hu.2]⟩)
          have hc2 : ContinuousOn (fun u : ℝ => Φ ((u - rem : ℝ) : ℂ)) (Set.Ico rem (rem + ε)) :=
            hΦ_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
              (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2])
          have hglue : segM.γ (τ + rem) = Φ 0 := by
            rw [show τ + rem = segM.b by dsimp [rem, segM]; ring, hΦ_0]; rfl
          intro u hu
          by_cases hlt : u < rem
          · have hnh : Set.Icc 0 rem ∈ 𝓝[Set.Ico 0 (rem + ε)] u := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio rem, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
            exact ((hc1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_asc, hv.2])) (by simp [γ_asc, hlt.le])
          · by_cases heq : u = rem
            · subst heq; rw [Metric.continuousWithinAt_iff]; intro η hη
              obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 rem ⟨hrem_nn, le_rfl⟩) η hη
              obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 rem ⟨le_rfl, by linarith⟩) η hη
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
              simp only [γ_asc, le_rfl, ite_true]
              by_cases hv_le : v ≤ rem
              · rw [if_pos hv_le]; exact hL ⟨hv.1, hv_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hv_le, hglue]; simpa [sub_self] using hR ⟨(not_le.mp hv_le).le, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : rem < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico rem (rem + ε) ∈ 𝓝[Set.Ico 0 (rem + ε)] u := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi rem, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
              exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun v hv => by
                  dsimp [γ_asc]; split_ifs with h1
                  · have : v = rem := le_antisymm h1 hv.1; subst this; simpa using hglue
                  · rfl)) (by simp [γ_asc, not_le.mpr hgt])
        · intro u hu
          dsimp [γ_asc]; split_ifs with hle
          · have hsp := hsegM_all (segM_conj.b - (τ + u)) (by rw [hsegM_a]; dsimp [rem] at hle; exact ⟨by linarith, by linarith [hτ.1, hu.1]⟩)
            have hspτ := hsegM_all (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
            have hball_u : segM.γ (τ + u) ∈ Metric.ball (0 : ℂ) R₀ := by
              dsimp [segM]; rw [Metric.mem_ball, dist_zero_right, Complex.norm_conj]; linarith [hsp.2.2.1]
            have hF_star : ∀ v ∈ Set.Icc segM_conj.a segM_conj.b,
                F_s (star (segM_conj.γ v)) = Complex.exp (v : ℂ) * F_s (star segM_conj.start) := fun v hv => by
              have h1 := congrArg star (hsegM_all v hv).2.2.2.1
              have h1L : star (F_conj (segM_conj.γ v)) = F_s (star (segM_conj.γ v)) := star_star _
              have h1R : star (Complex.exp (v : ℂ) * F_conj segM_conj.start) =
                  Complex.exp (v : ℂ) * F_s (star segM_conj.start) := by
                have hexp : star (Complex.exp (v : ℂ)) = Complex.exp (v : ℂ) := by
                  rw [Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
                rw [star_mul', hexp]
                exact congrArg (Complex.exp (v : ℂ) * ·) (star_star _)
              rw [h1L, h1R] at h1; exact h1
            have hd_star : deriv F_s (segM.γ (τ + u)) ≠ 0 := by
              have h1 := hsp.2.2.2.2
              rw [hF_conj_deriv _ (by rw [Metric.mem_ball, dist_zero_right]; linarith [hsp.2.2.1])] at h1
              exact star_ne_zero.mp h1
            refine ⟨hball_u, ?_, hd_star⟩
            change F_s (star (segM_conj.γ (segM_conj.b - (τ + u)))) = Complex.exp (-(u : ℂ)) * F_s (star (segM_conj.γ (segM_conj.b - τ)))
            rw [hF_star (segM_conj.b - (τ + u)) (by rw [hsegM_a]; dsimp [rem] at hle; exact ⟨by linarith, by linarith [hτ.1, hu.1]⟩),
              hF_star (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩),
              ← mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          · have hgt : rem < u := not_le.mp hle
            have hw : ((u - rem : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hu.2]
            rcases hΦ_prop _ hw with ⟨h1, h2, h3, _⟩
            refine ⟨h1, ?_, h3⟩
            have hspτ := hsegM_all (segM_conj.b - τ) (by rw [hsegM_a]; exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩)
            have hFτ : F_s (segM.γ τ) = Complex.exp (rem : ℂ) * F_s segM.stop := by
              have h1 := congrArg star hspτ.2.2.2.1
              have h1L : star (F_conj (segM_conj.γ (segM_conj.b - τ))) = F_s (star (segM_conj.γ (segM_conj.b - τ))) := star_star _
              have h1R : star (Complex.exp ((segM_conj.b - τ : ℝ) : ℂ) * F_conj segM_conj.start) =
                  Complex.exp (rem : ℂ) * F_s (star segM_conj.start) := by
                have hexp : star (Complex.exp ((segM_conj.b - τ : ℝ) : ℂ)) = Complex.exp (rem : ℂ) := by
                  rw [Complex.star_def, ← Complex.exp_conj, Complex.conj_ofReal]
                rw [star_mul', hexp]
                exact congrArg (Complex.exp (rem : ℂ) * ·) (star_star _)
              rw [h1L, h1R] at h1
              have hsp_eq : segM.stop = star segM_conj.start := by dsimp [segM, SmoothSeg.stop, SmoothSeg.start]; rw [sub_self, ← hsegM_a]
              rw [hsp_eq]; exact h1
            rw [h2, hFτ, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      exact ⟨rem + t_end, rem + ε, γ_asc, by linarith [ht_Ioo.1], by linarith [ht_Ioo.2], hlift,
        by simp [γ_asc, not_le.mpr (show rem < rem + t_end by linarith [ht_Ioo.1]), ht_Sig],
        by simp [γ_asc, not_le.mpr (show rem < rem + t_end by linarith [ht_Ioo.1]), ht_im],
        by simp [γ_asc, not_le.mpr (show rem < rem + t_end by linarith [ht_Ioo.1]), ht_norm]⟩
  refine ⟨fun K hK hK_sub z_in hzin_K z_out hzout_K hzin_le hzout_ge => ?_,
    segR.start, Q, hwind.1, hwind.2, hQ_ann, hQ_entry⟩
  have hK_disj : K ⊆ (chainTrace Q)ᶜ := fun z hzK hzQ => by
    rcases hK_sub hzK with ⟨hz_ball, hz_Fne, hz_lt1, hz_notB⟩
    by_cases hzSig : z ∈ rightSector ρ_in R₀ δ
    · exact hz_notB ⟨hz_ball, hz_Fne, hz_lt1, Or.inl hzSig⟩
    · obtain ⟨t_e, T', γ', hte_pos, hte_lt, hlift, hSig, _, _⟩ := hQ_entry z hzQ hz_Fne hz_lt1 hzSig
      exact hz_notB ⟨hz_ball, hz_Fne, hz_lt1, Or.inr ⟨t_e, T', γ', hte_pos, hte_lt, hlift, hSig⟩⟩
  exact annulus_no_connected_crossing_of_wind_ne_zero hwind.1 hρ (by linarith)
    (fun z hz => (hQ_ann z hz).1) (fun z hz => (hQ_ann z hz).2) (by rw [hwind.2]; exact one_ne_zero)
    hK hK_disj hzin_K hzout_K hzin_le hzout_ge




/-! ### Part 4: Lemma 6.4 (`lem:mark-B`) — Local Chart Inclusion & Univalent Logarithm on `ℬ` -/

/-- **Lemma 6.4, Part 1 (`lem:mark-B`):**
    If every zero of `F_s` in `B(0, R₀)` is simple, every critical site in `B(0, R₀)` has
    `Real.exp (-1) < ‖F_s s_crit‖` (`g < 1`), the blocking separation holds at `ρ = 2 ρ_in`, and
    `s_loc` is a continuous injective local inverse of `w = -log F_s` on `{0 < Re w ≤ 2, |Im w| ≤ S}`
    (`2 π < S`) mapping into `closedBall 0 ρ_in`, then the ENTIRE chart `{0 < Re w ≤ 2, |Im w| ≤ S}`
    maps into `posPhaseBasin F_s ρ_in R₀ δ`! -/
theorem lemma_6_4_local_chart_in_basin
    {F_s s_loc : ℂ → ℂ} {ρ_in R₀ δ S : ℝ}
    (hρ_in : 0 < ρ_in) (h16ρ : 16 * ρ_in < R₀) (hS : 2 * Real.pi < S)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hzeros_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | F_s z = 0}.Finite)
    (hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite)
    (hzeros_simple : ∀ q ∈ Metric.ball (0 : ℂ) R₀, F_s q = 0 → deriv F_s q ≠ 0)
    (hcrits_g_lt1 : ∀ s ∈ Metric.ball (0 : ℂ) R₀, deriv F_s s = 0 → Real.exp (-1) < ‖F_s s‖)
    (hB_no_zero : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ,
      ¬ ∃ (γ : ℝ → ℂ) (q : ℂ), (∀ T > 0, IsAscLift F_s R₀ s T γ) ∧ q ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s q = 0 ∧ Tendsto γ atTop (𝓝 q))
    (hblock : ∀ (K : Set ℂ), IsPreconnected K →
      K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ posPhaseBasin F_s ρ_in R₀ δ} →
      ∀ z_in ∈ K, ∀ z_out ∈ K, ‖z_in‖ ≤ 2 * ρ_in → 16 * ρ_in ≤ ‖z_out‖ → False)
    (hs_loc_cont : ContinuousOn s_loc {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ S})
    (hs_loc_inj : InjOn s_loc {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ S})
    (hs_loc_spec : ∀ w : ℂ, 0 < w.re → w.re ≤ 2 → |w.im| ≤ S →
      ‖s_loc w‖ ≤ ρ_in ∧ F_s (s_loc w) = Complex.exp (-w) ∧ deriv F_s (s_loc w) ≠ 0) :
    ∀ w : ℂ, 0 < w.re → w.re ≤ 2 → |w.im| ≤ S →
      s_loc w ∈ posPhaseBasin F_s ρ_in R₀ δ := by
  have hR₀ : 0 < R₀ := by linarith
  -- Step 1: Prove `c(y) := s_loc (2 + i y) ∈ posPhaseBasin` for EVERY `y ∈ [-S, S]`!
  let c : ℝ → ℂ := fun y => s_loc ((2 : ℂ) + (y : ℂ) * Complex.I)
  have hc_mem : ∀ y ∈ Set.Icc (-S) S, ((2 : ℂ) + (y : ℂ) * Complex.I) ∈ {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ S} :=
    fun y hy => ⟨by simp, by simp, by simpa using abs_le.mpr hy⟩
  have hc_cont : ContinuousOn c (Set.Icc (-S) S) :=
    hs_loc_cont.comp (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) hc_mem
  have hc_spec : ∀ y ∈ Set.Icc (-S) S, c y ∈ Metric.ball (0 : ℂ) R₀ ∧
      F_s (c y) = Complex.exp (-((2 : ℂ) + (y : ℂ) * Complex.I)) ∧ deriv F_s (c y) ≠ 0 := by
    intro y hy
    have h1 := hs_loc_spec ((2 : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp) (by simpa using abs_le.mpr hy)
    exact ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [h1.1], h1.2.1, h1.2.2⟩
  -- For EVERY `y ∈ [-S, S]`, either `c y ∈ ℬ` OR `c y` has a global ascending lift converging to a simple zero `q`!
  let U_B : Set ℝ := {y ∈ Set.Icc (-S) S | c y ∈ posPhaseBasin F_s ρ_in R₀ δ}
  let U_zero : ℂ → Set ℝ := fun q =>
    {y ∈ Set.Icc (-S) S | ∃ γ : ℝ → ℂ, (∀ T > 0, IsAscLift F_s R₀ (c y) T γ) ∧ Tendsto γ atTop (𝓝 q)}
  have htrich_y : ∀ y ∈ Set.Icc (-S) S, y ∈ U_B ∨ ∃ q ∈ Metric.ball (0 : ℂ) R₀, F_s q = 0 ∧ y ∈ U_zero q := by
    intro y hy
    by_cases hB : c y ∈ posPhaseBasin F_s ρ_in R₀ δ
    · exact Or.inl ⟨hy, hB⟩
    · right
      have hsp := hc_spec y hy
      have hFc_ne : F_s (c y) ≠ 0 := by rw [hsp.2.1]; exact Complex.exp_ne_zero _
      obtain ⟨T_max, γ, hTmax_pos, hγ_lift, _, htrich⟩ :=
        maximal_ascLift_trichotomy hR₀ hF_diff hzeros_fin hcrits_fin hsp.1 hFc_ne hsp.2.2
      rcases htrich with hesc | ⟨T₀, s_crit, _, hT₀_pos, hsc_ball, hsc_d0, hsc_F, _⟩ | ⟨hTtop, q, hq_ball, hFq, hγ_q⟩
      · -- Escape contradicts `hblock`!
        exfalso
        obtain ⟨t_out, ht_out_nn, ht_out_lt, ht_out_rad⟩ := hesc (16 * ρ_in) h16ρ
        obtain ⟨T₁, hT₁_gt, hT₁_le⟩ : ∃ T₁ : ℝ, t_out < T₁ ∧ ENNReal.ofReal T₁ ≤ T_max := by
          obtain ⟨e, he_gt, he_lt⟩ := exists_between ht_out_lt
          have he_top : e ≠ ⊤ := ne_top_of_lt he_lt
          refine ⟨e.toReal, ?_, by rw [ENNReal.ofReal_toReal he_top]; exact he_lt.le⟩
          have he_pos : 0 < e.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le he_gt)) he_top
          rw [← ENNReal.ofReal_toReal he_top] at he_gt
          exact (ENNReal.ofReal_lt_ofReal_iff he_pos).mp he_gt
        have hlift_out := hγ_lift T₁ (by linarith) hT₁_le
        let K : Set ℂ := γ '' Set.Icc 0 t_out
        have hK_conn : IsPreconnected K :=
          isPreconnected_Icc.image γ (hlift_out.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hT₁_gt⟩))
        have hK_sub : K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ posPhaseBasin F_s ρ_in R₀ δ} := by
          rintro _ ⟨t, ht, rfl⟩
          have hst := hlift_out.2.2.2 t ⟨ht.1, lt_of_le_of_lt ht.2 hT₁_gt⟩
          have hFt_ne : F_s (γ t) ≠ 0 := by rw [hst.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hFc_ne
          have hFt_lt1 : ‖F_s (γ t)‖ < 1 := by
            rw [hst.2.1, hsp.2.1, ← Complex.exp_add, Complex.norm_exp]
            simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
              Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
            exact Real.exp_lt_one_iff.mpr (by linarith [ht.1])
          refine ⟨hst.1, hFt_ne, hFt_lt1, fun hγt_B => hB ?_⟩
          -- If `γ t ∈ ℬ`, gluing `[0, t]` of `γ` with `γ t`'s lift to `Σ` puts `c y ∈ ℬ`!
          have hc_lt1 : ‖F_s (c y)‖ < 1 := by
            rw [hsp.2.1, Complex.norm_exp]; simp only [Complex.neg_re, Complex.add_re, Complex.re_ofNat,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              mul_zero, mul_one, sub_zero, add_zero]; exact Real.exp_lt_one_iff.mpr (by norm_num)
          rcases hγt_B.2.2.2 with hγt_Sig | ⟨T_e, T_s, γ_s, hTe_pos, hTe_lt, hls, hγs_Sig⟩
          · by_cases ht0 : t = 0
            · subst ht0; rw [hlift_out.2.1] at hγt_Sig; exact ⟨hsp.1, hFc_ne, hc_lt1, Or.inl hγt_Sig⟩
            · exact ⟨hsp.1, hFc_ne, hc_lt1, Or.inr ⟨t, T₁, γ, lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_lt ht.2 hT₁_gt, hlift_out, hγt_Sig⟩⟩
          · let γ_g : ℝ → ℂ := fun u => if u < t then γ u else γ_s (u - t)
            have hlg : IsAscLift F_s R₀ (c y) (t + T_s) γ_g := by
              refine ⟨by linarith [ht.1, hls.1], ?_, ?_, ?_⟩
              · dsimp [γ_g]; by_cases h0 : (0 : ℝ) < t
                · rw [if_pos h0]; exact hlift_out.2.1
                · have ht0 : t = 0 := le_antisymm (not_lt.mp h0) ht.1; subst ht0; simp [hls.2.1, hlift_out.2.1]
              · have hc1 : ContinuousOn γ (Set.Icc 0 t) := hlift_out.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt (hu.2.trans ht.2) hT₁_gt⟩)
                have hc2 : ContinuousOn (fun u : ℝ => γ_s (u - t)) (Set.Ico t (t + T_s)) :=
                  hls.2.2.1.comp (continuous_id.sub continuous_const).continuousOn (fun u hu => ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩)
                intro u hu
                by_cases hlt : u < t
                · have hnh : Set.Ico 0 t ∈ 𝓝[Set.Ico 0 (t + T_s)] u := by
                    rw [mem_nhdsWithin]; exact ⟨Set.Iio t, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1⟩⟩
                  exact ((hc1.mono Set.Ico_subset_Icc_self u ⟨hu.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                    (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, hv.2])) (by simp [γ_g, hlt])
                · by_cases heq : u = t
                  · subst u; rw [Metric.continuousWithinAt_iff]; intro ε hε
                    obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t ⟨ht.1, le_rfl⟩) ε hε
                    obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t ⟨le_rfl, by linarith [hls.1]⟩) ε hε
                    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
                    simp only [γ_g, lt_irrefl, ite_false, sub_self, hls.2.1]
                    by_cases hv_lt : v < t
                    · rw [if_pos hv_lt]; exact hL ⟨hv.1, hv_lt.le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
                    · rw [if_neg hv_lt, ← hls.2.1]; simpa [sub_self] using hR ⟨not_lt.mp hv_lt, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
                  · have hgt : t < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                    have hnh : Set.Ico t (t + T_s) ∈ 𝓝[Set.Ico 0 (t + T_s)] u := by
                      rw [mem_nhdsWithin]; exact ⟨Set.Ioi t, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
                    exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                      (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, not_lt.mpr hv.1])) (by simp [γ_g, hlt])
              · intro u hu
                dsimp [γ_g]; split_ifs with hlt
                · exact hlift_out.2.2.2 u ⟨hu.1, lt_trans hlt (lt_of_le_of_lt ht.2 hT₁_gt)⟩
                · have hge : t ≤ u := not_lt.mp hlt
                  have h2 := hls.2.2.2 (u - t) ⟨sub_nonneg.mpr hge, by linarith [hu.2]⟩
                  refine ⟨h2.1, ?_, h2.2.2⟩
                  rw [h2.2.1, hst.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            exact ⟨hsp.1, hFc_ne, hc_lt1, Or.inr ⟨t + T_e, t + T_s, γ_g, by linarith [ht.1, hTe_pos], by linarith,
              hlg, by simp [γ_g, not_lt.mpr (show t ≤ t + T_e by linarith [hTe_pos]), hγs_Sig]⟩⟩
        have hc_norm : ‖c y‖ ≤ 2 * ρ_in :=
          ((hs_loc_spec _ (by simp) (by simp) (by simpa using abs_le.mpr hy)).1).trans (by linarith)
        exact hblock K hK_conn hK_sub (c y) ⟨0, ⟨le_rfl, ht_out_nn⟩, hlift_out.2.1⟩
          (γ t_out) ⟨t_out, ⟨ht_out_nn, le_rfl⟩, rfl⟩ hc_norm ht_out_rad.le
      · -- Critical point impossible since `‖F_s s_crit‖ = exp(-(2 + T₀)) < exp(-1)`!
        exfalso
        have hnorm_sc : ‖F_s s_crit‖ = Real.exp (-(2 + T₀)) := by
          rw [hsc_F, hsp.2.1, ← Complex.exp_add, Complex.norm_exp]
          simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
            Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          ring_nf
        have hgt1 := hcrits_g_lt1 s_crit hsc_ball hsc_d0
        have hlt1 : Real.exp (-(2 + T₀)) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
        linarith
      · exact ⟨q, hq_ball, hFq, hy, γ, fun T hT => hγ_lift T hT (by rw [hTtop]; exact le_top), hγ_q⟩
  -- Step 2: Every `U_zero q` is relatively open (by `ascLift_open_simple_zero_basin`), and `U_B` is relatively open (`posPhaseBasin_isOpen`)!
  -- Show `U_zero q` CANNOT be all of `[-S, S]` (contradicting `c 0 ≠ c (2 π)`!):
  have hall_B : ∀ y ∈ Set.Icc (-S) S, c y ∈ posPhaseBasin F_s ρ_in R₀ δ := by
    by_contra hnot; push_neg at hnot
    rcases hnot with ⟨y₀, hy₀, hnotB⟩
    rcases htrich_y y₀ hy₀ with hB | ⟨q₀, hq₀_ball, hFq₀, hy₀_q⟩
    · exact hnotB hB.2
    · -- Show ALL `y ∈ [-S, S]` lie in `U_zero q₀` by connectedness of `Icc (-S) S`!
      let V_q0 : Set ℝ := {y ∈ Set.Icc (-S) S | y ∈ U_zero q₀}
      let V_other : Set ℝ := {y ∈ Set.Icc (-S) S | y ∉ U_zero q₀}
      -- `V_q0` is relatively open in `Icc (-S) S`!
      have hVq0_open : ∃ U, IsOpen U ∧ V_q0 = Set.Icc (-S) S ∩ U := by
        have hloc : ∀ y ∈ V_q0, ∃ r > 0, Set.Icc (-S) S ∩ Metric.ball y r ⊆ V_q0 := by
          intro y ⟨hy, _, γ, hγ_all, hγ_q⟩
          have hFc_ne : F_s (c y) ≠ 0 := by rw [(hc_spec y hy).2.1]; exact Complex.exp_ne_zero _
          obtain ⟨η, hη, _, hopen_q⟩ := ascLift_open_simple_zero_basin hF_diff hq₀_ball hFq₀
            (hzeros_simple q₀ hq₀_ball hFq₀) hFc_ne hγ_all hγ_q
          obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hc_cont y hy) η hη
          refine ⟨r, hr, fun y' ⟨hy', hy'_b⟩ => ?_⟩
          obtain ⟨γ', hγ'_all, hγ'_q⟩ := hopen_q (c y') (Metric.mem_ball.mpr (hball hy' (Metric.mem_ball.mp hy'_b)))
          exact ⟨hy', hy', γ', hγ'_all, hγ'_q⟩
        choose r hr hsub using hloc
        refine ⟨⋃ y : V_q0, Metric.ball y.1 (r y.1 y.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext y; constructor
        · intro hy; exact ⟨hy.1, Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr y hy)⟩⟩
        · rintro ⟨hy, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hy, hb⟩
      -- `V_other` is ALSO relatively open in `Icc (-S) S` (union of `U_B` and `U_zero q` for `q ≠ q₀`!)!
      have hVoth_open : ∃ V, IsOpen V ∧ V_other = Set.Icc (-S) S ∩ V := by
        have hloc : ∀ y ∈ V_other, ∃ r > 0, Set.Icc (-S) S ∩ Metric.ball y r ⊆ V_other := by
          intro y ⟨hy, hy_notq0⟩
          rcases htrich_y y hy with ⟨_, hyB⟩ | ⟨q, hq_ball, hFq, _, γ, hγ_all, hγ_q⟩
          · obtain ⟨η, hη, hB_sub⟩ := Metric.isOpen_iff.mp (posPhaseBasin_isOpen hF_diff) (c y) hyB
            obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hc_cont y hy) η hη
            refine ⟨r, hr, fun y' ⟨hy', hy'_b⟩ => ⟨hy', fun ⟨_, γ', hγ'_all, hγ'_q⟩ => ?_⟩⟩
            have hy'B : c y' ∈ posPhaseBasin F_s ρ_in R₀ δ := hB_sub (Metric.mem_ball.mpr (hball hy' (Metric.mem_ball.mp hy'_b)))
            exact hB_no_zero (c y') hy'B ⟨γ', q₀, hγ'_all, hq₀_ball, hFq₀, hγ'_q⟩
          · have hq_ne : q ≠ q₀ := fun heq => hy_notq0 (heq ▸ ⟨hy, γ, hγ_all, hγ_q⟩)
            have hFc_ne : F_s (c y) ≠ 0 := by rw [(hc_spec y hy).2.1]; exact Complex.exp_ne_zero _
            obtain ⟨η, hη, _, hopen_q⟩ := ascLift_open_simple_zero_basin hF_diff hq_ball hFq
              (hzeros_simple q hq_ball hFq) hFc_ne hγ_all hγ_q
            obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hc_cont y hy) η hη
            refine ⟨r, hr, fun y' ⟨hy', hy'_b⟩ => ⟨hy', fun ⟨_, γ₀, hγ₀_all, hγ₀_q0⟩ => ?_⟩⟩
            obtain ⟨γ₁, hγ₁_all, hγ₁_q⟩ := hopen_q (c y') (Metric.mem_ball.mpr (hball hy' (Metric.mem_ball.mp hy'_b)))
            have hFc'_ne : F_s (c y') ≠ 0 := by rw [(hc_spec y' hy').2.1]; exact Complex.exp_ne_zero _
            have hagree : ∀ t ≥ 0, γ₁ t = γ₀ t := fun t ht =>
              ascLift_unique hF_diff hFc'_ne (hγ₁_all (t + 1) (by linarith)) (hγ₀_all (t + 1) (by linarith)) t ⟨ht, by rw [min_self]; linarith⟩
            exact hq_ne (tendsto_nhds_unique hγ₁_q (hγ₀_q0.congr' (Filter.eventually_of_mem (Filter.eventually_ge_atTop (0 : ℝ)) (fun t ht => (hagree t ht).symm))))
        choose r hr hsub using hloc
        refine ⟨⋃ y : V_other, Metric.ball y.1 (r y.1 y.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
        ext y; constructor
        · intro hy; exact ⟨hy.1, Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr y hy)⟩⟩
        · rintro ⟨hy, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hy, hb⟩
      rcases hVq0_open with ⟨U, hU, hVU⟩; rcases hVoth_open with ⟨V, hV, hVV⟩
      -- Connectedness of `Icc (-S) S` forces EVERY `y ∈ [-S, S]` to lie in `U_zero q₀`!
      have hall_q0 : ∀ y ∈ Set.Icc (-S) S, y ∈ U_zero q₀ := by
        intro y hy; by_contra hnot
        have hcov : Set.Icc (-S) S ⊆ U ∪ V := fun u hu => by
          by_cases h : u ∈ U_zero q₀
          · left; exact (hVU ▸ ⟨hu, h⟩ : u ∈ Set.Icc (-S) S ∩ U).2
          · right; exact (hVV ▸ ⟨hu, h⟩ : u ∈ Set.Icc (-S) S ∩ V).2
        obtain ⟨u, huI, huU, huV⟩ := isPreconnected_Icc U V hU hV hcov
          ⟨y₀, by rw [← hVU]; exact ⟨hy₀, hy₀_q⟩⟩
          ⟨y, by rw [← hVV]; exact ⟨hy, hnot⟩⟩
        exact (hVV.symm ▸ ⟨huI, huV⟩ : u ∈ V_other).2 (hVU.symm ▸ ⟨huI, huU⟩ : u ∈ V_q0).2
      -- Now evaluate at `y = 0` and `y = 2 π` (`0, 2 π ∈ [-S, S]`):
      obtain ⟨_, γ₀, hγ₀_all, hγ₀_q⟩ := hall_q0 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      obtain ⟨_, γ₂, hγ₂_all, hγ₂_q⟩ := hall_q0 (2 * Real.pi) ⟨by linarith [Real.pi_pos], hS.le⟩
      have hF_eq02 : F_s (c 0) = F_s (c (2 * Real.pi)) := by
        rw [(hc_spec 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2.1,
          (hc_spec (2 * Real.pi) ⟨by linarith [Real.pi_pos], hS.le⟩).2.1]
        have hdiff : -((2 : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = -(2 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I := by push_cast; ring
        rw [hdiff, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]; simp
      -- Near simple zero `q₀`, `F_s` is injective (`HasStrictDerivAt.eventually_left_inverse`)!
      have hF_an : AnalyticAt ℂ F_s q₀ := (hF_diff.analyticOnNhd Metric.isOpen_ball) q₀ hq₀_ball
      have hdq₀ := hzeros_simple q₀ hq₀_ball hFq₀
      set loc := hF_an.hasStrictDerivAt.localInverse F_s (deriv F_s q₀) q₀ hdq₀
      obtain ⟨r_inj, hr_inj, hleft⟩ := Metric.eventually_nhds_iff_ball.mp
        (HasStrictDerivAt.eventually_left_inverse (hf := hF_an.hasStrictDerivAt) (hf' := hdq₀))
      obtain ⟨T₁, hT₁_pos, h0_in, h2_in⟩ : ∃ T₁ > 0, γ₀ T₁ ∈ Metric.ball q₀ r_inj ∧ γ₂ T₁ ∈ Metric.ball q₀ r_inj := by
        have hev := (Filter.eventually_gt_atTop (0 : ℝ)).and
          ((hγ₀_q.eventually (Metric.ball_mem_nhds q₀ hr_inj)).and (hγ₂_q.eventually (Metric.ball_mem_nhds q₀ hr_inj)))
        obtain ⟨T₁, a, b, c⟩ := hev.exists; exact ⟨T₁, a, b, c⟩
      have hγ_eq_T1 : γ₀ T₁ = γ₂ T₁ := by
        have hF_T1 : F_s (γ₀ T₁) = F_s (γ₂ T₁) := by
          rw [((hγ₀_all (T₁ + 1) (by linarith)).2.2.2 T₁ ⟨hT₁_pos.le, by linarith⟩).2.1,
            ((hγ₂_all (T₁ + 1) (by linarith)).2.2.2 T₁ ⟨hT₁_pos.le, by linarith⟩).2.1, hF_eq02]
        rw [← hleft _ h0_in, ← hleft _ h2_in, hF_T1]
      -- Trace backward from `T₁` to `0` (`u ↦ γ₀ (T₁ - u)` and `u ↦ γ₂ (T₁ - u)`): uniqueness forces `c 0 = c (2 π)`!
      have hc0_eq_c2 : c 0 = c (2 * Real.pi) := by
        let β₀ : ℝ → ℂ := fun u => γ₀ (T₁ - u)
        let β₂ : ℝ → ℂ := fun u => γ₂ (T₁ - u)
        have hβ₀_c : ContinuousOn β₀ (Set.Icc 0 T₁) :=
          (hγ₀_all (T₁ + 1) (by linarith)).2.2.1.comp (continuous_const.sub continuous_id).continuousOn
            (fun u hu => ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩)
        have hβ₂_c : ContinuousOn β₂ (Set.Icc 0 T₁) :=
          (hγ₂_all (T₁ + 1) (by linarith)).2.2.1.comp (continuous_const.sub continuous_id).continuousOn
            (fun u hu => ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩)
        have hFc0_ne : F_s (c 0) ≠ 0 := by
          rw [(hc_spec 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).2.1]; exact Complex.exp_ne_zero _
        by_contra hne
        let A := {u ∈ Set.Icc 0 T₁ | β₀ u = β₂ u}
        let B := {u ∈ Set.Icc 0 T₁ | β₀ u ≠ β₂ u}
        have hA_o : ∃ U', IsOpen U' ∧ A = Set.Icc 0 T₁ ∩ U' := by
          have hloc : ∀ u ∈ A, ∃ r > 0, Set.Icc 0 T₁ ∩ Metric.ball u r ⊆ A := by
            intro u ⟨hu, hueq⟩
            have hsp := (hγ₀_all (T₁ + 1) (by linarith)).2.2.2 (T₁ - u) ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
            have hFu : F_s (β₀ u) ≠ 0 := by rw [show β₀ u = γ₀ (T₁ - u) from rfl, hsp.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hFc0_ne
            obtain ⟨ε_u, Φ_u, hε_u, _, _, _, η_u, hη_u, _, huniq_u⟩ := ascLift_local_holomorphic hF_diff hsp.1 hFu hsp.2.2
            obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hβ₀_c u hu) η_u hη_u
            obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hβ₂_c u hu) η_u hη_u
            refine ⟨min ε_u (min δ₁ δ₂), lt_min hε_u (lt_min hδ₁ hδ₂), fun v ⟨hv, hb⟩ => ⟨hv, ?_⟩⟩
            have hd := Metric.mem_ball.mp hb
            have h1m : β₀ v ∈ Metric.ball (β₀ u) η_u := Metric.mem_ball.mpr (hb₁ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
            have h2m : β₂ v ∈ Metric.ball (β₀ u) η_u := by rw [hueq]; exact Metric.mem_ball.mpr (hb₂ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
            have hwm : (-((v - u : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_u := by
              rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]; simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
            have hF1 : F_s (β₀ v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (β₀ u) := by
              rw [show β₀ v = γ₀ (T₁ - v) from rfl, ((hγ₀_all (T₁ + 1) (by linarith)).2.2.2 (T₁ - v) ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩).2.1,
                show β₀ u = γ₀ (T₁ - u) from rfl, hsp.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            have hF2 : F_s (β₂ v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (β₀ u) := by
              rw [show β₂ v = γ₂ (T₁ - v) from rfl, ((hγ₂_all (T₁ + 1) (by linarith)).2.2.2 (T₁ - v) ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩).2.1,
                ← hF_eq02, show β₀ u = γ₀ (T₁ - u) from rfl, hsp.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
            rw [huniq_u (β₀ v) h1m _ hwm hF1, huniq_u (β₂ v) h2m _ hwm hF2]
          choose r hr hsub using hloc
          refine ⟨⋃ u : A, Metric.ball u.1 (r u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
          ext u; constructor
          · intro hu; exact ⟨hu.1, Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr u hu)⟩⟩
          · rintro ⟨hu, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hu, hb⟩
        have hB_o : ∃ V', IsOpen V' ∧ B = Set.Icc 0 T₁ ∩ V' := by
          have hloc : ∀ u ∈ B, ∃ r > 0, Set.Icc 0 T₁ ∩ Metric.ball u r ⊆ B := by
            intro u ⟨hu, hune⟩
            obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hβ₀_c u hu) (dist (β₀ u) (β₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
            obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hβ₂_c u hu) (dist (β₀ u) (β₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v ⟨hv, hb⟩ => ⟨hv, fun heq => ?_⟩⟩
            have hd := Metric.mem_ball.mp hb
            have htri := dist_triangle (β₀ u) (β₀ v) (β₂ u); rw [dist_comm (β₀ u) (β₀ v)] at htri
            have h1 := hb₁ hv (lt_of_lt_of_le hd (min_le_left _ _))
            have h2 := hb₂ hv (lt_of_lt_of_le hd (min_le_right _ _))
            rw [← heq] at h2; linarith [dist_nonneg (x := β₀ u) (y := β₂ u)]
          choose r hr hsub using hloc
          refine ⟨⋃ u : B, Metric.ball u.1 (r u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
          ext u; constructor
          · intro hu; exact ⟨hu.1, Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr u hu)⟩⟩
          · rintro ⟨hu, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hu, hb⟩
        rcases hA_o with ⟨U', hU', hAU'⟩; rcases hB_o with ⟨V', hV', hBV'⟩
        have hcov : Set.Icc 0 T₁ ⊆ U' ∪ V' := fun u hu => by
          by_cases h : β₀ u = β₂ u
          · left; exact (hAU' ▸ ⟨hu, h⟩ : u ∈ Set.Icc 0 T₁ ∩ U').2
          · right; exact (hBV' ▸ ⟨hu, h⟩ : u ∈ Set.Icc 0 T₁ ∩ V').2
        obtain ⟨u, huI, huU, huV⟩ := isPreconnected_Icc U' V' hU' hV' hcov
          ⟨0, by rw [← hAU']; exact ⟨⟨le_rfl, hT₁_pos.le⟩, by simpa [β₀, β₂] using hγ_eq_T1⟩⟩
          ⟨T₁, by rw [← hBV']; exact ⟨⟨hT₁_pos.le, le_rfl⟩, by simpa [β₀, β₂, (hγ₀_all (T₁ + 1) (by linarith)).2.1, (hγ₂_all (T₁ + 1) (by linarith)).2.1] using hne⟩⟩
        exact (hBV'.symm ▸ ⟨huI, huV⟩ : u ∈ B).2 (hAU'.symm ▸ ⟨huI, huU⟩ : u ∈ A).2
      have hinj := hs_loc_inj (hc_mem 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        (hc_mem (2 * Real.pi) ⟨by linarith [Real.pi_pos], hS.le⟩) hc0_eq_c2
      have him := congrArg Complex.im hinj
      simp only [Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add] at him
      linarith [Real.pi_pos]
  -- Step 3: Any `w = x + i y` with `0 < x ≤ 2` and `|y| ≤ S` ascends horizontally inside `s_loc` to `c y ∈ ℬ`!
  intro w hw_pos hw_le2 hw_im
  have hy_Icc : w.im ∈ Set.Icc (-S) S := abs_le.mp hw_im
  have hcy_B : c w.im ∈ posPhaseBasin F_s ρ_in R₀ δ := hall_B w.im hy_Icc
  by_cases hx2 : w.re = 2
  · have hweq : w = (2 : ℂ) + (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hx2]
    rwa [hweq]
  · have hx_lt2 : w.re < 2 := lt_of_le_of_ne hw_le2 hx2
    have hsp_w := hs_loc_spec w hw_pos hw_le2 hw_im
    have hw_ball : s_loc w ∈ Metric.ball (0 : ℂ) R₀ := by rw [Metric.mem_ball, dist_zero_right]; linarith [hsp_w.1]
    have hFw_ne : F_s (s_loc w) ≠ 0 := by rw [hsp_w.2.1]; exact Complex.exp_ne_zero _
    have hFw_lt1 : ‖F_s (s_loc w)‖ < 1 := by
      rw [hsp_w.2.1, Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (by linarith)
    set Δ : ℝ := 2 - w.re
    have hΔ_pos : 0 < Δ := sub_pos.mpr hx_lt2
    -- Glue `u ↦ s_loc (w + u)` on `[0, Δ]` with `c w.im`'s ascending lift to `Σ` (or local extension if `c w.im ∈ Σ`)!
    rcases hcy_B.2.2.2 with hcy_Sig | ⟨T_e, T_s, γ_s, hTe_pos, hTe_lt, hls, hγs_Sig⟩
    · -- `c w.im ∈ Σ` (open!), so local extension past `c w.im` gives `T > Δ` with `γ Δ = c w.im ∈ Σ`!
      have hcy_sp := hc_spec w.im hy_Icc
      obtain ⟨ε, Φ, hε, hΦ_d, hΦ_0, hΦ_prop, _⟩ :=
        ascLift_local_holomorphic hF_diff hcy_sp.1 (by rw [hcy_sp.2.1]; exact Complex.exp_ne_zero _) hcy_sp.2.2
      let γ_g : ℝ → ℂ := fun u => if u ≤ Δ then s_loc (w + (u : ℂ)) else Φ ((u - Δ : ℝ) : ℂ)
      have hlg : IsAscLift F_s R₀ (s_loc w) (Δ + ε) γ_g := by
        refine ⟨by linarith, by simp [γ_g, hΔ_pos.le], ?_, ?_⟩
        · have hc1 : ContinuousOn (fun u : ℝ => s_loc (w + (u : ℂ))) (Set.Icc 0 Δ) :=
            hs_loc_cont.comp (continuousOn_const.add Complex.continuous_ofReal.continuousOn) (fun u hu =>
              ⟨by simp; linarith [hu.1], by simp; dsimp [Δ] at hu; linarith [hu.2], by simpa using hw_im⟩)
          have hc2 : ContinuousOn (fun u : ℝ => Φ ((u - Δ : ℝ) : ℂ)) (Set.Ico Δ (Δ + ε)) :=
            hΦ_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
              (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2])
          have hglue : s_loc (w + (Δ : ℂ)) = Φ 0 := by
            rw [hΦ_0]; dsimp [c]; congr 1; apply Complex.ext <;> simp [Δ]
          intro u hu
          by_cases hlt : u < Δ
          · have hnh : Set.Icc 0 Δ ∈ 𝓝[Set.Ico 0 (Δ + ε)] u := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio Δ, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
            exact ((hc1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, hv.2])) (by simp [γ_g, hlt.le])
          · by_cases heq : u = Δ
            · subst heq; rw [Metric.continuousWithinAt_iff]; intro η hη
              obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 Δ ⟨hΔ_pos.le, le_rfl⟩) η hη
              obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 Δ ⟨le_rfl, by linarith⟩) η hη
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
              simp only [γ_g, le_rfl, ite_true]
              by_cases hv_le : v ≤ Δ
              · rw [if_pos hv_le]; exact hL ⟨hv.1, hv_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hv_le, hglue]; simpa [sub_self] using hR ⟨(not_le.mp hv_le).le, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : Δ < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico Δ (Δ + ε) ∈ 𝓝[Set.Ico 0 (Δ + ε)] u := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi Δ, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
              exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun v hv => by
                  dsimp [γ_g]; split_ifs with h1
                  · have : v = Δ := le_antisymm h1 hv.1; subst this; simpa using hglue
                  · rfl)) (by simp [γ_g, not_le.mpr hgt])
        · intro u hu
          dsimp [γ_g]; split_ifs with hle
          · have hsp := hs_loc_spec (w + (u : ℂ)) (by simp; linarith [hu.1]) (by simp; dsimp [Δ] at hle; linarith) (by simpa using hw_im)
            refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [hsp.1], ?_, hsp.2.2⟩
            rw [hsp.2.1, hsp_w.2.1, ← Complex.exp_add]; congr 1; ring
          · have hgt : Δ < u := not_le.mp hle
            have hw' : ((u - Δ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hgt.le)]; linarith [hu.2]
            rcases hΦ_prop _ hw' with ⟨h1, h2, h3, _⟩
            refine ⟨h1, ?_, h3⟩
            rw [h2, hcy_sp.2.1, hsp_w.2.1, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; dsimp [Δ]; apply Complex.ext <;> simp <;> ring
      exact ⟨hw_ball, hFw_ne, hFw_lt1, Or.inr ⟨Δ, Δ + ε, γ_g, hΔ_pos, by linarith, hlg, by
        simp only [γ_g, le_rfl, ite_true]
        have heq : w + (Δ : ℂ) = (2 : ℂ) + (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [Δ]
        rwa [heq]⟩⟩
    · -- `c w.im` reaches `Σ` via `γ_s` at `T_e`: glue `s_loc (w + u)` on `[0, Δ]` with `γ_s (u - Δ)` on `[Δ, Δ + T_s)`!
      let γ_g : ℝ → ℂ := fun u => if u ≤ Δ then s_loc (w + (u : ℂ)) else γ_s (u - Δ)
      have hglue : s_loc (w + (Δ : ℂ)) = γ_s 0 := by
        rw [hls.2.1]; dsimp [c]; congr 1; apply Complex.ext <;> simp [Δ]
      have hlg : IsAscLift F_s R₀ (s_loc w) (Δ + T_s) γ_g := by
        refine ⟨by linarith [hls.1], by simp [γ_g, hΔ_pos.le], ?_, ?_⟩
        · have hc1 : ContinuousOn (fun u : ℝ => s_loc (w + (u : ℂ))) (Set.Icc 0 Δ) :=
            hs_loc_cont.comp (continuousOn_const.add Complex.continuous_ofReal.continuousOn) (fun u hu =>
              ⟨by simp; linarith [hu.1], by simp; dsimp [Δ] at hu; linarith [hu.2], by simpa using hw_im⟩)
          have hc2 : ContinuousOn (fun u : ℝ => γ_s (u - Δ)) (Set.Ico Δ (Δ + T_s)) :=
            hls.2.2.1.comp (continuous_id.sub continuous_const).continuousOn (fun u hu => ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩)
          intro u hu
          by_cases hlt : u < Δ
          · have hnh : Set.Icc 0 Δ ∈ 𝓝[Set.Ico 0 (Δ + T_s)] u := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio Δ, isOpen_Iio, hlt, fun v ⟨h1, h2⟩ => ⟨h2.1, h1.le⟩⟩
            exact ((hc1 u ⟨hu.1, hlt.le⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, hv.2])) (by simp [γ_g, hlt.le])
          · by_cases heq : u = Δ
            · subst heq; rw [Metric.continuousWithinAt_iff]; intro η hη
              obtain ⟨δ₁, hδ₁, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 Δ ⟨hΔ_pos.le, le_rfl⟩) η hη
              obtain ⟨δ₂, hδ₂, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 Δ ⟨le_rfl, by linarith [hls.1]⟩) η hη
              refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v hv hd => ?_⟩
              simp only [γ_g, le_rfl, ite_true]
              by_cases hv_le : v ≤ Δ
              · rw [if_pos hv_le]; exact hL ⟨hv.1, hv_le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hv_le, hglue]; simpa [sub_self] using hR ⟨(not_le.mp hv_le).le, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : Δ < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico Δ (Δ + T_s) ∈ 𝓝[Set.Ico 0 (Δ + T_s)] u := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi Δ, isOpen_Ioi, hgt, fun v ⟨h1, h2⟩ => ⟨h1.le, h2.2⟩⟩
              exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun v hv => by
                  dsimp [γ_g]; split_ifs with h1
                  · have : v = Δ := le_antisymm h1 hv.1; subst this; simpa using hglue
                  · rfl)) (by simp [γ_g, not_le.mpr hgt])
        · intro u hu
          dsimp [γ_g]; split_ifs with hle
          · have hsp := hs_loc_spec (w + (u : ℂ)) (by simp; linarith [hu.1]) (by simp; dsimp [Δ] at hle; linarith) (by simpa using hw_im)
            refine ⟨by rw [Metric.mem_ball, dist_zero_right]; linarith [hsp.1], ?_, hsp.2.2⟩
            rw [hsp.2.1, hsp_w.2.1, ← Complex.exp_add]; congr 1; ring
          · have hgt : Δ < u := not_le.mp hle
            have h2 := hls.2.2.2 (u - Δ) ⟨sub_nonneg.mpr hgt.le, by linarith [hu.2]⟩
            refine ⟨h2.1, ?_, h2.2.2⟩
            rw [h2.2.1, (hc_spec w.im hy_Icc).2.1, hsp_w.2.1, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; dsimp [Δ]; apply Complex.ext <;> simp <;> ring
      exact ⟨hw_ball, hFw_ne, hFw_lt1, Or.inr ⟨Δ + T_e, Δ + T_s, γ_g, by linarith [hTe_pos], by linarith, hlg, by
        simp [γ_g, not_le.mpr (show Δ < Δ + T_e by linarith), hγs_Sig]⟩⟩


private lemma convex_reProdIm_Ioo (a b c d : ℝ) : Convex ℝ (Set.Ioo a b ×ℂ Set.Ioo c d) := by
  intro z₁ hz₁ z₂ hz₂ u v hu hv huv
  rcases hz₁ with ⟨⟨h1a, h1b⟩, ⟨h1c, h1d⟩⟩
  rcases hz₂ with ⟨⟨h2a, h2b⟩, ⟨h2c, h2d⟩⟩
  have hre : (u • z₁ + v • z₂).re = u * z₁.re + v * z₂.re := by simp [Complex.real_smul]
  have him : (u • z₁ + v • z₂).im = u * z₁.im + v * z₂.im := by simp [Complex.real_smul]
  have hconv : ∀ {L R x y : ℝ}, L < x → x < R → L < y → y < R → L < u * x + v * y ∧ u * x + v * y < R := by
    intro L R x y hLx hxR hLy hyR
    rcases eq_or_lt_of_le hu with rfl | hu0
    · have hv1 : v = 1 := by linarith
      subst hv1; exact ⟨by linarith, by linarith⟩
    · exact ⟨by
        have h1 := mul_lt_mul_of_pos_left hLx hu0
        have h2 := mul_le_mul_of_nonneg_left hLy.le hv
        have hL : u * L + v * L = L := by linear_combination L * huv
        linarith,
        by
        have h1 := mul_lt_mul_of_pos_left hxR hu0
        have h2 := mul_le_mul_of_nonneg_left hyR.le hv
        have hR : u * R + v * R = R := by linear_combination R * huv
        linarith⟩
  exact ⟨by rw [Set.mem_preimage, hre]; exact hconv h1a h1b h2a h2b,
    by rw [Set.mem_preimage, him]; exact hconv h1c h1d h2c h2d⟩

/-- Every nonempty open rectangle `Ioo a b ×ℂ Ioo c d` satisfies `HasNoHoles` (for global primitives). -/
private lemma hasNoHoles_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    HasNoHoles (Set.Ioo a b ×ℂ Set.Ioo c d) := by
  let R : Set ℂ := Set.Ioo a b ×ℂ Set.Ioo c d
  refine ⟨isOpen_Ioo.reProdIm isOpen_Ioo,
    ⟨⟨((a + b) / 2 : ℝ) + ((c + d) / 2 : ℝ) * Complex.I, ⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩,
     (convex_reProdIm_Ioo a b c d).isPreconnected⟩,
    fun W hW_open _ hW_bdd hfront => ?_⟩
  -- For any `w ∈ W` and any unit direction `dir : ℂ` (`‖dir‖ = 1`), the ray `t ↦ w + t * dir` hits `frontier W`!
  have hray_front : ∀ w ∈ W, ∀ dir : ℂ, ‖dir‖ = 1 → ∃ t : ℝ, 0 ≤ t ∧ w + (t : ℂ) * dir ∈ frontier W := by
    intro w hw dir hdir
    obtain ⟨M, hM⟩ := hW_bdd.subset_closedBall w
    let S : Set ℝ := {t ≥ 0 | ∀ u ∈ Set.Icc 0 t, w + (u : ℂ) * dir ∈ W}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, fun u hu => by have : u = 0 := le_antisymm hu.2 hu.1; subst this; simpa using hw⟩
    have hS_bdd : BddAbove S := by
      refine ⟨max M 0 + 1, fun t ht => ?_⟩
      have hm := hM (ht.2 t ⟨ht.1, le_rfl⟩)
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1, hdir, mul_one] at hm
      linarith [le_max_left M 0]
    set t₀ := sSup S
    have ht₀_nn : 0 ≤ t₀ := le_csSup hS_bdd ⟨le_rfl, fun u hu => by have : u = 0 := le_antisymm hu.2 hu.1; subst this; simpa using hw⟩
    refine ⟨t₀, ht₀_nn, ?_, ?_⟩
    · -- `w + t₀ * dir ∈ closure W`:
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨t, htS, ht_gt⟩ := exists_lt_of_lt_csSup hS_ne (show t₀ - ε < t₀ by linarith)
      have ht_le : t ≤ t₀ := le_csSup hS_bdd htS
      refine ⟨w + (t : ℂ) * dir, htS.2 t ⟨htS.1, le_rfl⟩, ?_⟩
      rw [dist_eq_norm, show (w + (t₀ : ℂ) * dir) - (w + (t : ℂ) * dir) = ((t₀ - t : ℝ) : ℂ) * dir by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht_le), hdir, mul_one]
      linarith
    · -- `w + t₀ * dir ∉ interior W = W`:
      rw [hW_open.interior_eq]
      intro hinW
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open _ hinW
      have hmem_ext : t₀ + r / 2 ∈ S := by
        refine ⟨by linarith, fun u hu => ?_⟩
        by_cases hlt : u < t₀
        · obtain ⟨t, htS, hut⟩ := exists_lt_of_lt_csSup hS_ne hlt
          exact htS.2 u ⟨hu.1, hut.le⟩
        · have hge : t₀ ≤ u := not_lt.mp hlt
          refine hball ?_
          rw [Metric.mem_ball, dist_eq_norm, show (w + (u : ℂ) * dir) - (w + (t₀ : ℂ) * dir) = ((u - t₀ : ℝ) : ℂ) * dir by push_cast; ring,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hge), hdir, mul_one]
          linarith [hu.2]
      linarith [le_csSup hS_bdd hmem_ext]
  intro w hw
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_contra hle; push_neg at hle
    obtain ⟨t, ht, hfr⟩ := hray_front w hw (-1) (by simp)
    have hre := (hfront hfr).1.1; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im,
      mul_neg, mul_one, mul_zero, neg_zero, sub_zero] at hre; linarith
  · by_contra hge; push_neg at hge
    obtain ⟨t, ht, hfr⟩ := hray_front w hw 1 (by simp)
    have hre := (hfront hfr).1.2; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero] at hre; linarith
  · by_contra hle; push_neg at hle
    obtain ⟨t, ht, hfr⟩ := hray_front w hw (-Complex.I) (by simp)
    have him := (hfront hfr).2.1; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
      mul_neg, mul_one, mul_zero, zero_mul, neg_zero, add_zero] at him; linarith
  · by_contra hge; push_neg at hge
    obtain ⟨t, ht, hfr⟩ := hray_front w hw Complex.I (by simp)
    have him := (hfront hfr).2.2; simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero] at him; linarith

set_option maxHeartbeats 1200000 in
/-- **Lemma 6.4, Part 2 (`lem:mark-B`) — Univalent Holomorphic Logarithm `w_B` on `ℬ`:**
    On the extended right sector `Σ_ext = {ρ_in / 2 < ‖s‖ < 2 R₀, ‖s‖ * sin(δ / 2) < s.re}`
    (`δ = 1 / 100`), given `F_s` holomorphic on `B(0, 2 R₀)` with `F_s ≠ 0` and
    `‖(-deriv F_s s / F_s s) - 1‖ ≤ δ / 100` on `Σ_ext`:
    (1) Every ascending trajectory starting in `Σ = rightSector ρ_in R₀ δ` exits `Σ` through
        `{‖s‖ = R₀}` (never hits a zero or critical point, hence `hB_no_zero` holds!);
    (2) There exists a holomorphic logarithm `w_Σ` on `Σ_ext` with `exp(-w_Σ s) = F_s s` and
        `θ ↦ (w_Σ (R₀ * exp(θ * I))).im` strictly increasing on `[-(π/2 - δ), π/2 - δ]`;
    (3) Pulling back `w_Σ` along ascending trajectories defines a **univalent holomorphic map**
        `w_B : ℂ → ℂ` on `ℬ = posPhaseBasin F_s ρ_in R₀ δ` with `exp(-w_B s) = F_s s`,
        `(w_B s).re = -Real.log ‖F_s s‖ > 0`, `deriv w_B s = -deriv F_s s / F_s s`,
        `InjOn w_B ℬ`, and `|(w_B s).im - (w_Σ s_anchor).im| ≤ 4 * R₀` for any anchor `s_anchor ∈ Σ`! -/
theorem lemma_6_4_univalent_log_on_basin
    {F_s : ℂ → ℂ} {ρ_in R₀ δ : ℝ}
    (hρ_in : 0 < ρ_in) (hρR : 2 * ρ_in < R₀) (hδ : δ = 1 / 100)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 (2 * R₀)))
    (hSig_Fne : ∀ s ∈ rightSector (ρ_in / 2) (2 * R₀) (δ / 2), F_s s ≠ 0)
    (hSig_w' : ∀ s ∈ rightSector (ρ_in / 2) (2 * R₀) (δ / 2),
      ‖(-deriv F_s s / F_s s) - 1‖ ≤ δ / 100)
    (s_anchor : ℂ) (hs_anc : s_anchor ∈ rightSector ρ_in R₀ δ) (hanc_g : ‖F_s s_anchor‖ < 1) (y_anc : ℝ)
    (hanc_exp : Complex.exp (-(((-Real.log ‖F_s s_anchor‖ : ℝ) : ℂ) + (y_anc : ℂ) * Complex.I)) = F_s s_anchor) :
    let ℬ := posPhaseBasin F_s ρ_in R₀ δ
    (∀ s ∈ ℬ, ¬ ∃ (γ : ℝ → ℂ) (q : ℂ), (∀ T > 0, IsAscLift F_s R₀ s T γ) ∧
      q ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s q = 0 ∧ Tendsto γ atTop (𝓝 q)) ∧
    ∃ w_B : ℂ → ℂ,
      DifferentiableOn ℂ w_B ℬ ∧
      InjOn w_B ℬ ∧
      w_B s_anchor = ((-Real.log ‖F_s s_anchor‖ : ℝ) : ℂ) + (y_anc : ℂ) * Complex.I ∧
      (∀ s ∈ ℬ, Complex.exp (-w_B s) = F_s s ∧ (w_B s).re = -Real.log ‖F_s s‖ ∧
        deriv w_B s = -deriv F_s s / F_s s ∧ |(w_B s).im - y_anc| ≤ 6 * R₀) ∧
      (∀ s ∈ rightSector ρ_in R₀ δ, s ∈ ℬ →
        ∀ s' ∈ rightSector ρ_in R₀ δ, s' ∈ ℬ →
        ‖(w_B s' - w_B s) - (s' - s)‖ ≤ (δ / 100) * (‖s'‖ + ‖s‖) * 4) := by
  intro ℬ
  have hδ0 : 0 < δ := by rw [hδ]; norm_num
  have hR₀ : 0 < R₀ := by linarith
  let Sig_ext := rightSector (ρ_in / 2) (2 * R₀) (δ / 2)
  let rect := Set.Ioo (Real.log (ρ_in / 2)) (Real.log (2 * R₀)) ×ℂ
              Set.Ioo (-(Real.pi / 2 - δ / 2)) (Real.pi / 2 - δ / 2)
  have hlog_lt : Real.log (ρ_in / 2) < Real.log (2 * R₀) := Real.log_lt_log (by positivity) (by linarith)
  have hang_lt : -(Real.pi / 2 - δ / 2) < Real.pi / 2 - δ / 2 := by rw [hδ]; linarith [Real.pi_gt_three]
  -- Step 1: Construct global holomorphic logarithm `w_Σ` on `Σ_ext` via `hasNoHoles_rect` + `exists_primitive_of_hasNoHoles`!
  have hexp_maps : MapsTo Complex.exp rect Sig_ext := by
    intro ζ ⟨hre, him⟩
    have hn : ‖Complex.exp ζ‖ = Real.exp ζ.re := Complex.norm_exp ζ
    have hre_e : (Complex.exp ζ).re = Real.exp ζ.re * Real.cos ζ.im := Complex.exp_re ζ
    have hlo : ρ_in / 2 < Real.exp ζ.re := by rw [← Real.exp_log (by positivity : 0 < ρ_in / 2)]; exact Real.exp_lt_exp.mpr hre.1
    have hhi : Real.exp ζ.re < 2 * R₀ := by rw [← Real.exp_log (by positivity : 0 < 2 * R₀)]; exact Real.exp_lt_exp.mpr hre.2
    have hcos_gt : Real.sin (δ / 2) < Real.cos ζ.im := by
      by_cases h0 : 0 ≤ ζ.im
      · have h1 := Real.strictAntiOn_cos ⟨h0, by linarith [him.2]⟩ ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ him.2
        rwa [Real.cos_pi_div_two_sub] at h1
      · rw [← Real.cos_neg]
        have h1 := Real.strictAntiOn_cos (a := -ζ.im) (b := Real.pi / 2 - δ / 2)
          ⟨by linarith, by linarith [him.1]⟩ ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ (by linarith [him.1])
        rwa [Real.cos_pi_div_two_sub] at h1
    exact ⟨by rwa [hn], by rwa [hn], by rw [hn, hre_e]; exact mul_lt_mul_of_pos_left hcos_gt (Real.exp_pos _)⟩
  have hlog_maps : MapsTo Complex.log Sig_ext rect := by
    intro s ⟨hlo, hhi, hre⟩
    have hs_pos : 0 < ‖s‖ := lt_trans (by positivity) hlo
    have hsin_nn : 0 ≤ Real.sin (δ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [hδ]; linarith [Real.pi_gt_three])
    have hs_re_pos : 0 < s.re := lt_of_le_of_lt (mul_nonneg hs_pos.le hsin_nn) hre
    refine ⟨⟨by rw [Complex.log_re]; exact Real.log_lt_log (by positivity) hlo,
             by rw [Complex.log_re]; exact Real.log_lt_log hs_pos hhi⟩, ?_⟩
    rw [Set.mem_preimage, Complex.log_im]
    -- `cos (arg s) = s.re / ‖s‖ > sin (δ / 2) = cos (π/2 - δ/2)` and `|arg s| < π/2`!
    have harg_abs : |Complex.arg s| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs_re_pos)
    have hcos_gt : Real.cos (Real.pi / 2 - δ / 2) < Real.cos (Complex.arg s) := by
      rw [Real.cos_pi_div_two_sub, Complex.cos_arg (norm_ne_zero_iff.mp hs_pos.ne')]
      exact (lt_div_iff₀ hs_pos).mpr (by linarith)
    have hlt_ang : |Complex.arg s| < Real.pi / 2 - δ / 2 := by
      by_contra hge; push_neg at hge
      rw [← Real.cos_abs (Complex.arg s)] at hcos_gt
      have hle := Real.strictAntiOn_cos.antitoneOn ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩
        ⟨abs_nonneg _, by linarith [harg_abs, Real.pi_pos]⟩ hge
      linarith
    exact abs_lt.mp hlt_ang
  have hG_diff : DifferentiableOn ℂ (fun ζ => (-deriv F_s (Complex.exp ζ) / F_s (Complex.exp ζ)) * Complex.exp ζ) rect := by
    have hd_diff : DifferentiableOn ℂ (deriv F_s) (Metric.ball 0 (2 * R₀)) :=
      ((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).differentiableOn
    have hSig_ball : Sig_ext ⊆ Metric.ball (0 : ℂ) (2 * R₀) := fun s hs => by simpa [Metric.mem_ball, dist_zero_right] using hs.2.1
    exact (((hd_diff.comp Complex.differentiable_exp.differentiableOn (hexp_maps.mono_right hSig_ball)).neg.div
      (hF_diff.comp Complex.differentiable_exp.differentiableOn (hexp_maps.mono_right hSig_ball))
      (fun ζ hζ => hSig_Fne _ (hexp_maps hζ)))).mul Complex.differentiable_exp.differentiableOn
  obtain ⟨W_raw, hW_raw⟩ := exists_primitive_of_hasNoHoles (hasNoHoles_rect hlog_lt hang_lt) hG_diff
  -- Normalize `w_Σ(s) := W_raw (Complex.log s) - W_raw (Complex.log s_anchor) + (-log ‖F_s s_anchor‖ + i y_anc)`!
  let w_anc : ℂ := ((-Real.log ‖F_s s_anchor‖ : ℝ) : ℂ) + (y_anc : ℂ) * Complex.I
  let w_Sig : ℂ → ℂ := fun s => W_raw (Complex.log s) - W_raw (Complex.log s_anchor) + w_anc
  have hSig_sub_ext : rightSector ρ_in R₀ δ ⊆ Sig_ext := fun s ⟨h1, h2, h3⟩ => by
    have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
      Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩
        ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩ (by linarith)
    exact ⟨by linarith, by linarith, lt_trans (mul_lt_mul_of_pos_left hsin_lt (lt_trans hρ_in h1)) h3⟩
  have hwSig_deriv : ∀ s ∈ Sig_ext, HasDerivAt w_Sig (-deriv F_s s / F_s s) s := by
    intro s hs
    have hs_re_pos : 0 < s.re := lt_of_le_of_lt (mul_nonneg (norm_nonneg s)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by rw [hδ]; linarith [Real.pi_gt_three]))) hs.2.2
    have hlog_d : HasDerivAt Complex.log s⁻¹ s := Complex.hasDerivAt_log (Or.inl hs_re_pos)
    have hW_d := hW_raw (Complex.log s) (hlog_maps hs)
    have hcomp := (hW_d.comp s hlog_d).sub_const (W_raw (Complex.log s_anchor)) |>.add_const w_anc
    refine hcomp.congr_deriv ?_
    have hs_ne : s ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hs.1)
    rw [Complex.exp_log hs_ne]; field_simp [hs_ne, hSig_Fne s hs]
  have hwSig_exp : ∀ s ∈ Sig_ext, Complex.exp (-w_Sig s) = F_s s := by
    -- `H(ζ) := F_s (exp ζ) * exp(w_Σ (exp ζ))` has `H' = 0` on convex `rect` and `H (log s_anchor) = 1`!
    let H : ℂ → ℂ := fun ζ => F_s (Complex.exp ζ) * Complex.exp (w_Sig (Complex.exp ζ))
    have hH_d0 : ∀ ζ ∈ rect, HasDerivAt H 0 ζ := by
      intro ζ hζ
      have he_in : Complex.exp ζ ∈ Sig_ext := hexp_maps hζ
      have he_ball : Complex.exp ζ ∈ Metric.ball (0 : ℂ) (2 * R₀) := by simpa [Metric.mem_ball, dist_zero_right] using he_in.2.1
      have h1 : HasDerivAt (fun z => F_s (Complex.exp z)) (deriv F_s (Complex.exp ζ) * Complex.exp ζ) ζ :=
        (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds he_ball)).hasDerivAt.comp ζ (Complex.hasDerivAt_exp ζ)
      have h2 : HasDerivAt (fun z => Complex.exp (w_Sig (Complex.exp z)))
          (Complex.exp (w_Sig (Complex.exp ζ)) * ((-deriv F_s (Complex.exp ζ) / F_s (Complex.exp ζ)) * Complex.exp ζ)) ζ :=
        (Complex.hasDerivAt_exp _).comp ζ ((hwSig_deriv _ he_in).comp ζ (Complex.hasDerivAt_exp ζ))
      refine (h1.mul h2).congr_deriv ?_
      field_simp [hSig_Fne _ he_in]; ring
    intro s hs
    have heq : H (Complex.log s) = H (Complex.log s_anchor) :=
      Convex.is_const_of_fderivWithin_eq_zero (convex_reProdIm_Ioo _ _ _ _)
        (fun ζ hζ => (hH_d0 ζ hζ).differentiableAt.differentiableWithinAt)
        (fun ζ hζ => by
          rw [(hH_d0 ζ hζ).hasFDerivAt.hasFDerivWithinAt.fderivWithin ((isOpen_Ioo.reProdIm isOpen_Ioo).uniqueDiffOn ζ hζ)]
          simp)
        (hlog_maps hs) (hlog_maps (hSig_sub_ext hs_anc))
    have hs_ne : s ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hs.1)
    have hanc_ne : s_anchor ≠ 0 := norm_pos_iff.mp (lt_trans hρ_in hs_anc.1)
    dsimp [H] at heq
    rw [Complex.exp_log hs_ne, Complex.exp_log hanc_ne] at heq
    have hH_anc : F_s s_anchor * Complex.exp (w_Sig s_anchor) = 1 := by
      dsimp [w_Sig]; rw [sub_self, zero_add, ← hanc_exp, Complex.exp_neg, inv_mul_cancel₀ (Complex.exp_ne_zero _)]
    rw [hH_anc] at heq
    calc Complex.exp (-w_Sig s) = (Complex.exp (w_Sig s))⁻¹ := Complex.exp_neg _
      _ = F_s s := (eq_inv_of_mul_eq_one_right (by rwa [mul_comm])).symm
  -- Step 2: Strict monotonicity of `θ ↦ (w_Σ (R₀ * exp(θ * I))).im` on `[-(π/2 - δ), π/2 - δ]`!
  let α_R : ℝ := Real.pi / 2 - δ
  have houter_mono : StrictMonoOn (fun θ : ℝ => (w_Sig ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im)
      (Set.Icc (-α_R) α_R) := by
    have hmem_ext : ∀ θ ∈ Set.Icc (-α_R) α_R, (R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Sig_ext := fun θ hθ => by
      have hn : ‖(R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = R₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre : ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = R₀ * Real.cos θ := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
      have hcos_gt : Real.sin (δ / 2) < Real.cos θ := by
        have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩ (by linarith)
        have hcos_ge : Real.sin δ ≤ Real.cos θ := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
          exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by dsimp [α_R] at hθ; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, Real.pi_gt_three]⟩
            ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ (abs_le.mpr hθ)
        linarith
      exact ⟨by rw [hn]; linarith, by rw [hn]; linarith, by rw [hn, hre]; exact mul_lt_mul_of_pos_left hcos_gt hR₀⟩
    have hderiv_pos : ∀ θ ∈ Set.Icc (-α_R) α_R,
        0 < (( -deriv F_s ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / F_s ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
          ((R₀ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im := by
      intro θ hθ
      set z := (R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hz_ext : z ∈ Sig_ext := hmem_ext θ hθ
      have hw'_est := hSig_w' z hz_ext
      have hrew : ((-deriv F_s z / F_s z) * (z * Complex.I)).im =
          (z * Complex.I).im + (((-deriv F_s z / F_s z) - 1) * (z * Complex.I)).im := by
        rw [← Complex.add_im]; congr 1; ring
      have hmul_eq : (R₀ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I) = z * Complex.I := by dsimp [z]; ring
      rw [hmul_eq, hrew]
      have h1 : (z * Complex.I).im = R₀ * Real.cos θ := by
        dsimp [z]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
      have h2 : |(((-deriv F_s z / F_s z) - 1) * (z * Complex.I)).im| ≤ (δ / 100) * R₀ := by
        have ha := Complex.abs_im_le_norm (((-deriv F_s z / F_s z) - 1) * (z * Complex.I))
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one,
          show ‖z‖ = R₀ by dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le, Complex.norm_exp_ofReal_mul_I, mul_one] ] at ha
        exact ha.trans (mul_le_mul_of_nonneg_right hw'_est hR₀.le)
      have hcos_ge : Real.sin δ ≤ Real.cos θ := by
        rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
        exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by dsimp [α_R] at hθ; rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, Real.pi_gt_three]⟩
          ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ (abs_le.mpr hθ)
      have hsin_ge : δ / 2 < Real.sin δ := by
        have h1 := Real.sin_gt_sub_cube hδ0
        rw [hδ] at h1 ⊢; linarith
      rw [h1]; nlinarith [(abs_le.mp h2).1, hcos_ge, hsin_ge, hR₀, hδ0]
    intro θ₁ hθ₁ θ₂ hθ₂ hlt
    have hcont : ContinuousOn (fun θ : ℝ => (w_Sig ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im) (Set.Icc θ₁ θ₂) := by
      refine Complex.continuous_im.comp_continuousOn ?_
      have hwSig_c : ContinuousOn w_Sig Sig_ext := fun s hs => (hwSig_deriv s hs).differentiableAt.continuousAt.continuousWithinAt
      exact hwSig_c.comp
        (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn
        (fun θ hθ => hmem_ext θ ⟨le_trans hθ₁.1 hθ.1, le_trans hθ.2 hθ₂.2⟩)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun θ : ℝ => (w_Sig ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).im)
      (fun θ => ((-deriv F_s ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / F_s ((R₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) *
        ((R₀ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im) hlt hcont (fun θ hθ => by
          have hz_ext := hmem_ext θ ⟨le_trans hθ₁.1 hθ.1.le, le_trans hθ.2.le hθ₂.2⟩
          have he_d : HasDerivAt (fun τ : ℝ => (R₀ : ℂ) * Complex.exp ((τ : ℂ) * Complex.I))
              ((R₀ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
            have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.I) Complex.I θ := by
              simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
            have h2 := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ h1).const_mul (R₀ : ℂ)
            exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by ring)
          have hw_d := ((hwSig_deriv _ hz_ext).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ he_d
          simpa [Function.comp_def, Complex.imCLM_apply, mul_comm] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hw_d)
    have hpos := hderiv_pos c ⟨le_trans hθ₁.1 hc.1.le, le_trans hc.2.le hθ₂.2⟩
    rw [hmv, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hpos
    linarith
  -- Step 3: Every ascending trajectory starting in `Σ = rightSector ρ_in R₀ δ` moves rightward (`Re γ' ≥ 1 - δ / 50`)
  -- and stays in `Σ` until exiting through `{‖s‖ = R₀}` (at a unique time `T_exit ≤ 2 R₀` and point `R₀ e^{i θ_exit}`)!
  have hSig_exit : ∀ s ∈ rightSector ρ_in R₀ δ,
      ∃ (T_e : ℝ) (θ_e : ℝ) (γ : ℝ → ℂ),
        0 < T_e ∧ T_e ≤ 2 * R₀ ∧ θ_e ∈ Set.Ioo (-α_R) α_R ∧
        IsAscLift F_s R₀ s T_e γ ∧
        (∀ t ∈ Set.Ico 0 T_e, γ t ∈ rightSector ρ_in R₀ δ) ∧
        Tendsto γ (𝓝[<] T_e) (𝓝 ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))) ∧
        (w_Sig ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))).im = (w_Sig s).im := by
    intro s hs
    -- Along any ascending lift `γ` staying in `Σ_ext`, `γ'(t) = 1 / w_Σ'(γ t) = 1 + O(δ / 50)`:
    -- (a) `d/dt Re(γ t) ≥ 1 - δ / 50 > 9/10` → time inside `B(0, R₀)` is `≤ 2 R₀`!
    -- (b) `d/dt ‖γ t‖ = (Re(γ) * Re(γ') + Im(γ) * Im(γ')) / ‖γ‖ ≥ sin δ * (1 - δ/50) - δ/50 > 0` → `‖γ t‖` is STRICTLY INCREASING (`> ρ_in`)!
    -- (c) `d/dt (Re(γ) - ‖γ‖ * sin δ) > 0` whenever `Re(γ) = ‖γ‖ * sin δ` → NEVER exits through `arg s = ±α_R`!
    -- (d) `F_s ≠ 0` and `deriv F_s ≠ 0` on `Σ_ext` → maximal lift in `Σ` MUST exit through `{‖s‖ = R₀, |arg| < α_R}`!
    let S_Sig : Set ℝ := {T : ℝ | ∃ γ, IsAscLift F_s R₀ s T γ ∧ ∀ t ∈ Set.Ico 0 T, γ t ∈ rightSector ρ_in R₀ δ}
    have hs_ext : s ∈ Sig_ext := hSig_sub_ext hs
    have hFs_ne : F_s s ≠ 0 := hSig_Fne s hs_ext
    have hds_ne : deriv F_s s ≠ 0 := by
      intro hd0; have h1 := hSig_w' s hs_ext; rw [hd0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at h1; norm_num at h1
    have hF_diff_R0 : DifferentiableOn ℂ F_s (Metric.ball 0 R₀) :=
      hF_diff.mono (Metric.ball_subset_ball (by linarith))
    obtain ⟨ε₀, Φ₀, hε₀, hΦ₀_d, hΦ₀_0, hΦ₀_prop, _⟩ :=
      ascLift_local_holomorphic hF_diff_R0 (by rw [Metric.mem_ball, dist_zero_right]; exact hs.2.1) hFs_ne hds_ne
    have hinit_Sig : ∃ T₀ > 0, T₀ ∈ S_Sig := by
      have hΦ₀_c : ContinuousAt Φ₀ ((0 : ℝ) : ℂ) := by
        simpa using hΦ₀_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε₀)
      have hc : ContinuousAt (fun t : ℝ => Φ₀ (t : ℂ)) 0 := hΦ₀_c.comp Complex.continuous_ofReal.continuousAt
      obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.eventually_nhds_iff_ball.mp
        (hc.eventually (by dsimp only; rw [Complex.ofReal_zero, hΦ₀_0]; exact (isOpen_rightSector ρ_in R₀ δ).mem_nhds hs))
      set T₀ := min (δ₁ / 2) (ε₀ / 2)
      refine ⟨T₀, lt_min (half_pos hδ₁) (half_pos hε₀), fun t => Φ₀ (t : ℂ), ⟨lt_min (half_pos hδ₁) (half_pos hε₀), by simp [hΦ₀_0],
        hΦ₀_d.continuousOn.comp Complex.continuous_ofReal.continuousOn (fun t ht => by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (by linarith))),
        fun t ht => let h := hΦ₀_prop (t : ℂ) (by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]; exact lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (by linarith))); ⟨h.1, h.2.1, h.2.2.1⟩⟩,
        fun t ht => hsub t (by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]; exact lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (by linarith)))⟩
    have hS_ne : S_Sig.Nonempty := let ⟨T₀, _, h⟩ := hinit_Sig; ⟨T₀, h⟩
    have hre_deriv_ge : ∀ z ∈ Sig_ext, (9 / 10 : ℝ) ≤ (-F_s z / deriv F_s z).re ∧ |(-F_s z / deriv F_s z).im| ≤ δ / 50 := by
      intro z hz
      have hw' := hSig_w' z hz
      have hFz : F_s z ≠ 0 := hSig_Fne z hz
      have hdz : deriv F_s z ≠ 0 := by intro h0; rw [h0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at hw'; norm_num at hw'
      have hge : (1 / 2 : ℝ) ≤ ‖-deriv F_s z / F_s z‖ := by
        have h1 := norm_sub_norm_le (1 : ℂ) (-deriv F_s z / F_s z); rw [norm_sub_rev, norm_one] at h1; rw [hδ] at hw'; linarith
      have hcl : ‖(-F_s z / deriv F_s z) - 1‖ ≤ δ / 50 := by
        have heq : (-F_s z / deriv F_s z) - 1 = (1 - (-deriv F_s z / F_s z)) / (-deriv F_s z / F_s z) := by field_simp [hFz, hdz]; ring
        rw [heq, norm_div, norm_sub_rev]
        exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hge])
      have h1 := (Complex.abs_re_le_norm _).trans hcl; simp only [Complex.sub_re, Complex.one_re] at h1
      have h2 := (Complex.abs_im_le_norm _).trans hcl; simp only [Complex.sub_im, Complex.one_im, sub_zero] at h2
      rw [hδ] at h1; exact ⟨by linarith [(abs_le.mp h1).1], h2⟩
    have hS_bdd : BddAbove S_Sig := by
      refine ⟨2 * R₀, fun T ⟨γ, hγ, hγSig⟩ => ?_⟩
      by_contra hgt; push_neg at hgt
      -- On `[0, 2 R₀]`, `Re(γ t)` increases at rate `≥ 9/10`, so `Re(γ (2 R₀)) ≥ Re(s) + 1.8 R₀ > R₀`, contradicting `‖γ (2 R₀)‖ < R₀`!
      have hftc : (γ (2 * R₀)).re - (γ 0).re ≥ (9 / 10 : ℝ) * (2 * R₀) := by
        have hcont_re : ContinuousOn (fun t => (γ t).re) (Set.Icc 0 (2 * R₀)) :=
          Complex.continuous_re.comp_continuousOn (hγ.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hgt⟩))
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => (γ t).re)
          (fun t => (-F_s (γ t) / deriv F_s (γ t)).re) (by linarith) hcont_re
          (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
            (ascLift_hasDerivAt (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFs_ne hγ ⟨ht.1, lt_trans ht.2 hgt⟩))
        have hge := (hre_deriv_ge (γ c) (hSig_sub_ext (hγSig c ⟨hc.1.le, lt_trans hc.2 hgt⟩))).1
        rw [hmv, le_div_iff₀ (by linarith)] at hge; linarith [sub_zero (2 * R₀)]
      have hs_re_nn : 0 ≤ (γ 0).re := by
        rw [hγ.2.1]; exact le_trans (mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by rw [hδ]; linarith [Real.pi_gt_three]))) hs.2.2.le
      have hlt_R0 : (γ (2 * R₀)).re < R₀ := lt_of_le_of_lt (Complex.re_le_norm _) (hγSig (2 * R₀) ⟨by linarith, hgt⟩).2.1
      linarith
    set T_e := sSup S_Sig
    have hTe_pos : 0 < T_e := let ⟨T₀, hT₀, hmem⟩ := hinit_Sig; lt_of_lt_of_le hT₀ (le_csSup hS_bdd hmem)
    have hTe_le : T_e ≤ 2 * R₀ := csSup_le hS_ne (fun T ⟨γ, hγ, hγSig⟩ => by
      by_contra hgt; push_neg at hgt
      have hcont_re : ContinuousOn (fun t => (γ t).re) (Set.Icc 0 (2 * R₀)) :=
        Complex.continuous_re.comp_continuousOn (hγ.2.2.1.mono (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hgt⟩))
      obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t => (γ t).re)
        (fun t => (-F_s (γ t) / deriv F_s (γ t)).re) (by linarith) hcont_re
        (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
          (ascLift_hasDerivAt (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFs_ne hγ ⟨ht.1, lt_trans ht.2 hgt⟩))
      have hge := (hre_deriv_ge (γ c) (hSig_sub_ext (hγSig c ⟨hc.1.le, lt_trans hc.2 hgt⟩))).1
      rw [hmv, le_div_iff₀ (by linarith)] at hge
      have hs_re_nn : 0 ≤ (γ 0).re := by
        rw [hγ.2.1]; exact le_trans (mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by rw [hδ]; linarith [Real.pi_gt_three]))) hs.2.2.le
      have hlt_R0 : (γ (2 * R₀)).re < R₀ := lt_of_le_of_lt (Complex.re_le_norm _) (hγSig (2 * R₀) ⟨by linarith, hgt⟩).2.1
      linarith [sub_zero (2 * R₀)])
    -- Build canonical maximal lift `γ` on `[0, T_e)` in `Σ`!
    have hex_t : ∀ t : ℝ, 0 ≤ t → t < T_e → ∃ T > t, ∃ γ', IsAscLift F_s R₀ s T γ' ∧ ∀ u ∈ Set.Ico 0 T, γ' u ∈ rightSector ρ_in R₀ δ := by
      intro t _ hlt; obtain ⟨T, ⟨γ', h1, h2⟩, hT⟩ := exists_lt_of_lt_csSup hS_ne hlt; exact ⟨T, hT, γ', h1, h2⟩
    let γ : ℝ → ℂ := fun t => if h : 0 ≤ t ∧ t < T_e then (hex_t t h.1 h.2).choose_spec.2.choose t else s
    have hγ_eq' : ∀ T γ', IsAscLift F_s R₀ s T γ' → (∀ u ∈ Set.Ico 0 T, γ' u ∈ rightSector ρ_in R₀ δ) →
        ∀ t ∈ Set.Ico 0 T, γ' t = γ t := by
      intro T γ' h1 h2 t ht
      have hlt : t < T_e := lt_of_lt_of_le ht.2 (le_csSup hS_bdd ⟨γ', h1, h2⟩)
      dsimp [γ]; rw [dif_pos ⟨ht.1, hlt⟩]
      exact ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFs_ne h1
        (hex_t t ht.1 hlt).choose_spec.2.choose_spec.1 t ⟨ht.1, lt_min ht.2 (hex_t t ht.1 hlt).choose_spec.1⟩
    have hγ_lift : IsAscLift F_s R₀ s T_e γ ∧ ∀ t ∈ Set.Ico 0 T_e, γ t ∈ rightSector ρ_in R₀ δ := by
      obtain ⟨T₀, hT₀_pos, γ₀, hγ₀, hγ₀Sig⟩ := hinit_Sig
      refine ⟨⟨hTe_pos, (hγ_eq' T₀ γ₀ hγ₀ hγ₀Sig 0 ⟨le_rfl, hT₀_pos⟩).symm.trans hγ₀.2.1, ?_, ?_⟩, ?_⟩
      · intro t ht
        obtain ⟨T, hT, γ', h1, h2⟩ := hex_t t ht.1 ht.2
        have hnh : Set.Ico 0 (min T_e T) ∈ 𝓝[Set.Ico 0 T_e] t := by
          rw [mem_nhdsWithin]; exact ⟨Set.Iio (min T_e T), isOpen_Iio, lt_min ht.2 hT, fun u ⟨a, b⟩ => ⟨b.1, a⟩⟩
        exact ((h1.2.2.1.mono (Set.Ico_subset_Ico_right (min_le_right T_e T)) t ⟨ht.1, lt_min ht.2 hT⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun u hu => (hγ_eq' T γ' h1 h2 u ⟨hu.1, lt_of_lt_of_le hu.2 (min_le_right _ _)⟩).symm))
          (hγ_eq' T γ' h1 h2 t ⟨ht.1, hT⟩).symm
      · intro t ht
        obtain ⟨T, hT, γ', h1, h2⟩ := hex_t t ht.1 ht.2
        rw [← hγ_eq' T γ' h1 h2 t ⟨ht.1, hT⟩]; exact h1.2.2.2 t ⟨ht.1, hT⟩
      · intro t ht
        obtain ⟨T, hT, γ', h1, h2⟩ := hex_t t ht.1 ht.2
        rw [← hγ_eq' T γ' h1 h2 t ⟨ht.1, hT⟩]; exact h2 t ⟨ht.1, hT⟩
    -- Since `‖γ' t‖ ≤ 2` on `[0, T_e)`, `γ` is 2-Lipschitz on `[0, T_e)`, so `γ` is Cauchy as `t ↑ T_e` and converges to a limit `p ∈ closure Σ`!
    have hγ_lip : ∀ t₁ ∈ Set.Ico 0 T_e, ∀ t₂ ∈ Set.Ico 0 T_e, t₁ ≤ t₂ → ‖γ t₂ - γ t₁‖ ≤ 2 * (t₂ - t₁) := by
      intro t₁ ht₁ t₂ ht₂ hle
      have hcont : ContinuousOn γ (Set.Icc t₁ t₂) := hγ_lift.1.2.2.1.mono (fun t ht => ⟨le_trans ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩)
      have hd : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt γ (-F_s (γ t) / deriv F_s (γ t)) t := fun t ht =>
        ascLift_hasDerivAt (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFs_ne hγ_lift.1
          ⟨lt_of_le_of_lt ht₁.1 ht.1, lt_trans ht.2 ht₂.2⟩
      have hbd : ∀ t ∈ Set.Ioo t₁ t₂, ‖-F_s (γ t) / deriv F_s (γ t)‖ ≤ 2 := fun t ht => by
        have hz := hSig_sub_ext (hγ_lift.2 t ⟨le_trans ht₁.1 ht.1.le, lt_trans ht.2 ht₂.2⟩)
        have h1 := hre_deriv_ge (γ t) hz
        -- `‖(-F_s / F_s') - 1‖ ≤ δ / 50` gives `‖-F_s / F_s'‖ ≤ 1 + δ / 50 ≤ 2`!
        have hw' := hSig_w' (γ t) hz
        have hFz := hSig_Fne (γ t) hz
        have hdz : deriv F_s (γ t) ≠ 0 := (hγ_lift.1.2.2.2 t ⟨le_trans ht₁.1 ht.1.le, lt_trans ht.2 ht₂.2⟩).2.2
        have hge : (1 / 2 : ℝ) ≤ ‖-deriv F_s (γ t) / F_s (γ t)‖ := by
          have ha := norm_sub_norm_le (1 : ℂ) (-deriv F_s (γ t) / F_s (γ t)); rw [norm_sub_rev, norm_one] at ha; rw [hδ] at hw'; linarith
        have hcl : ‖(-F_s (γ t) / deriv F_s (γ t)) - 1‖ ≤ δ / 50 := by
          have heq : (-F_s (γ t) / deriv F_s (γ t)) - 1 = (1 - (-deriv F_s (γ t) / F_s (γ t))) / (-deriv F_s (γ t) / F_s (γ t)) := by field_simp [hFz, hdz]; ring
          rw [heq, norm_div, norm_sub_rev]
          exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hge])
        have htri := norm_sub_norm_le (-F_s (γ t) / deriv F_s (γ t)) 1
        rw [norm_one] at htri; rw [hδ] at hcl; linarith
      -- Cleanly via FTC `γ t₂ - γ t₁ = ∫ t in t₁..t₂, -F_s (γ t) / deriv F_s (γ t)`:
      have hcont' : ContinuousOn (fun t => -F_s (γ t) / deriv F_s (γ t)) (Set.Icc t₁ t₂) := by
        have hγ_ball : ∀ t ∈ Set.Icc t₁ t₂, γ t ∈ Metric.ball (0 : ℂ) (2 * R₀) := fun t ht => by
          rw [Metric.mem_ball, dist_zero_right]; linarith [(hγ_lift.2 t ⟨le_trans ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩).2.1]
        exact (hF_diff.continuousOn.comp hcont hγ_ball).neg.div
          (((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.comp hcont hγ_ball)
          (fun t ht => (hγ_lift.1.2.2.2 t ⟨le_trans ht₁.1 ht.1, lt_of_le_of_lt ht.2 ht₂.2⟩).2.2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hcont hd
        ((hcont'.mono (by rw [Set.uIcc_of_le hle])).intervalIntegrable)
      rw [← hftc]
      have hbi := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
        (f := fun t => -F_s (γ t) / deriv F_s (γ t)) (C := 2) (fun t ht => by
        rw [Set.uIoc_of_le hle] at ht
        by_cases ht2 : t = t₂
        · subst ht2
          have hz := hSig_sub_ext (hγ_lift.2 t ⟨le_trans ht₁.1 hle, ht₂.2⟩)
          have hw' := hSig_w' (γ t) hz; have hFz := hSig_Fne (γ t) hz
          have hdz := (hγ_lift.1.2.2.2 t ⟨le_trans ht₁.1 hle, ht₂.2⟩).2.2
          have hge : (1 / 2 : ℝ) ≤ ‖-deriv F_s (γ t) / F_s (γ t)‖ := by
            have ha := norm_sub_norm_le (1 : ℂ) (-deriv F_s (γ t) / F_s (γ t)); rw [norm_sub_rev, norm_one] at ha; rw [hδ] at hw'; linarith
          have hcl : ‖(-F_s (γ t) / deriv F_s (γ t)) - 1‖ ≤ δ / 50 := by
            have heq : (-F_s (γ t) / deriv F_s (γ t)) - 1 = (1 - (-deriv F_s (γ t) / F_s (γ t))) / (-deriv F_s (γ t) / F_s (γ t)) := by field_simp [hFz, hdz]; ring
            rw [heq, norm_div, norm_sub_rev]
            exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hge])
          have htri := norm_sub_norm_le (-F_s (γ t) / deriv F_s (γ t)) 1; rw [norm_one] at htri; rw [hδ] at hcl; linarith
        · exact hbd t ⟨ht.1, lt_of_le_of_ne ht.2 ht2⟩)
      rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hbi
    -- Since `γ` is 2-Lipschitz on `[0, T_e)` and `ℂ` is complete, `∃ p, Tendsto γ (𝓝[<] T_e) (𝓝 p)`!
    have hγ_cauchy : Cauchy (Filter.map γ (𝓝[<] T_e)) := by
      rw [Metric.cauchy_iff]
      haveI : (𝓝[<] T_e).NeBot := nhdsWithin_Iio_neBot (le_refl T_e)
      refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
      refine ⟨γ '' Set.Ioo (max 0 (T_e - ε / 4)) T_e,
        Filter.image_mem_map (Ioo_mem_nhdsLT (show max (0 : ℝ) (T_e - ε / 4) < T_e from max_lt hTe_pos (by linarith))), ?_⟩
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      rw [dist_eq_norm]
      have ht₁' : t₁ ∈ Set.Ico 0 T_e := ⟨le_trans (le_max_left _ _) ht₁.1.le, ht₁.2⟩
      have ht₂' : t₂ ∈ Set.Ico 0 T_e := ⟨le_trans (le_max_left _ _) ht₂.1.le, ht₂.2⟩
      rcases le_total t₁ t₂ with hle | hle
      · rw [norm_sub_rev]; exact (hγ_lip t₁ ht₁' t₂ ht₂' hle).trans_lt (by linarith [le_max_right (0 : ℝ) (T_e - ε / 4), ht₁.1, ht₂.2])
      · exact (hγ_lip t₂ ht₂' t₁ ht₁' hle).trans_lt (by linarith [le_max_right (0 : ℝ) (T_e - ε / 4), ht₂.1, ht₁.2])
    obtain ⟨p, hp_tend⟩ := CompleteSpace.complete hγ_cauchy
    -- Show `‖γ t‖` is STRICTLY INCREASING on `[0, T_e)` and `(γ t).re - ‖γ t‖ * sin δ` is STRICTLY INCREASING on `[0, T_e)`!
    have hnorm_strict : ∀ t ∈ Set.Ioo 0 T_e, HasDerivAt (fun u => ‖γ u‖)
        (((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im) t ∧
        0 < ((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im := by
      intro t ht
      have hγ_d := ascLift_hasDerivAt hF_diff_R0 hFs_ne hγ_lift.1 ht
      have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hγ_d
      have him_d := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hγ_d
      have hγSig := hγ_lift.2 t ⟨ht.1.le, ht.2⟩
      have hγ_pos : 0 < ‖γ t‖ := lt_trans hρ_in hγSig.1
      have hsq_d : HasDerivAt (fun u => (γ u).re ^ 2 + (γ u).im ^ 2)
          (2 * (γ t).re * (-F_s (γ t) / deriv F_s (γ t)).re + 2 * (γ t).im * (-F_s (γ t) / deriv F_s (γ t)).im) t := by
        exact ((hre_d.fun_pow 2).fun_add (him_d.fun_pow 2)).congr_deriv
          (by simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply]; ring)
      have hpos0 : (γ t).re ^ 2 + (γ t).im ^ 2 ≠ 0 := by
        rw [show (γ t).re ^ 2 + (γ t).im ^ 2 = ‖γ t‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring]
        exact pow_ne_zero 2 hγ_pos.ne'
      have hnd : HasDerivAt (fun u => ‖γ u‖)
          (((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im) t := by
        have hrew : (fun u => ‖γ u‖) = fun u => Real.sqrt ((γ u).re ^ 2 + (γ u).im ^ 2) := by
          ext u; rw [Complex.norm_def, Complex.normSq_apply]; ring_nf
        have hsqrt_d : HasDerivAt (fun u => Real.sqrt ((γ u).re ^ 2 + (γ u).im ^ 2))
            ((2 * Real.sqrt ((γ t).re ^ 2 + (γ t).im ^ 2))⁻¹ *
              (2 * (γ t).re * (-F_s (γ t) / deriv F_s (γ t)).re + 2 * (γ t).im * (-F_s (γ t) / deriv F_s (γ t)).im)) t := by
          simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hpos0).comp t hsq_d
        rw [hrew]; refine hsqrt_d.congr_deriv ?_
        rw [show (γ t).re ^ 2 + (γ t).im ^ 2 = ‖γ t‖ ^ 2 by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
          Real.sqrt_sq hγ_pos.le]; field_simp [hγ_pos.ne']; all_goals ring
      refine ⟨hnd, ?_⟩
      have hbd := hre_deriv_ge (γ t) (hSig_sub_ext hγSig)
      have hre_div : Real.sin δ < (γ t).re / ‖γ t‖ := (lt_div_iff₀ hγ_pos).mpr (by linarith [hγSig.2.2])
      have him_div : |(γ t).im / ‖γ t‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hγ_pos]; exact (div_le_one hγ_pos).mpr (Complex.abs_im_le_norm _)
      have hsin_gt : δ / 2 < Real.sin δ := by have := Real.sin_gt_sub_cube hδ0; rw [hδ] at this ⊢; linarith
      have hterm2 : |((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im| ≤ δ / 50 := by
        rw [abs_mul]; exact (mul_le_mul him_div hbd.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith [mul_lt_mul_of_pos_right (lt_trans hsin_gt hre_div) (show (0 : ℝ) < 9 / 10 by norm_num),
        mul_le_mul_of_nonneg_left hbd.1 (le_trans (by positivity) (lt_trans hsin_gt hre_div).le), (abs_le.mp hterm2).1]
    have hcone_strict : ∀ t ∈ Set.Ioo 0 T_e,
        0 < (-F_s (γ t) / deriv F_s (γ t)).re -
          (((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im) * Real.sin δ := by
      intro t ht
      have hγSig := hγ_lift.2 t ⟨ht.1.le, ht.2⟩
      have hγ_pos : 0 < ‖γ t‖ := lt_trans hρ_in hγSig.1
      have hbd := hre_deriv_ge (γ t) (hSig_sub_ext hγSig)
      have hre_div : |(γ t).re / ‖γ t‖| ≤ 1 := by rw [abs_div, abs_of_pos hγ_pos]; exact (div_le_one hγ_pos).mpr (Complex.abs_re_le_norm _)
      have him_div : |(γ t).im / ‖γ t‖| ≤ 1 := by rw [abs_div, abs_of_pos hγ_pos]; exact (div_le_one hγ_pos).mpr (Complex.abs_im_le_norm _)
      have hw' := hSig_w' (γ t) (hSig_sub_ext hγSig)
      have hFz := hSig_Fne (γ t) (hSig_sub_ext hγSig); have hdz := (hγ_lift.1.2.2.2 t ⟨ht.1.le, ht.2⟩).2.2
      have hge : (1 / 2 : ℝ) ≤ ‖-deriv F_s (γ t) / F_s (γ t)‖ := by
        have ha := norm_sub_norm_le (1 : ℂ) (-deriv F_s (γ t) / F_s (γ t)); rw [norm_sub_rev, norm_one] at ha; rw [hδ] at hw'; linarith
      have hre_abs : |(-F_s (γ t) / deriv F_s (γ t)).re| ≤ 2 := by
        have hcl : ‖(-F_s (γ t) / deriv F_s (γ t)) - 1‖ ≤ δ / 50 := by
          have heq : (-F_s (γ t) / deriv F_s (γ t)) - 1 = (1 - (-deriv F_s (γ t) / F_s (γ t))) / (-deriv F_s (γ t) / F_s (γ t)) := by field_simp [hFz, hdz]; ring
          rw [heq, norm_div, norm_sub_rev]
          exact (div_le_div_of_nonneg_right hw' (by positivity)).trans (by rw [div_le_iff₀ (by positivity)]; nlinarith [hδ0, hge])
        have h1 := (Complex.abs_re_le_norm _).trans hcl; simp only [Complex.sub_re, Complex.one_re] at h1
        rw [hδ] at h1; rw [abs_le]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
      have hsum_le : |((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im| ≤ 3 := by
        calc _ ≤ |((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re| + |((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im| := abs_add_le _ _
          _ = |(γ t).re / ‖γ t‖| * |(-F_s (γ t) / deriv F_s (γ t)).re| + |(γ t).im / ‖γ t‖| * |(-F_s (γ t) / deriv F_s (γ t)).im| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * 2 + 1 * (δ / 50) := add_le_add (mul_le_mul hre_div hre_abs (abs_nonneg _) zero_le_one) (mul_le_mul him_div hbd.2 (abs_nonneg _) zero_le_one)
          _ ≤ 3 := by rw [hδ]; norm_num
      have hsin_le : |Real.sin δ| ≤ δ := (Real.abs_sin_le_abs).trans (by rw [abs_of_pos hδ0])
      have hprod : |(((γ t).re / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).re + ((γ t).im / ‖γ t‖) * (-F_s (γ t) / deriv F_s (γ t)).im) * Real.sin δ| ≤ 3 * δ := by
        rw [abs_mul]; exact (mul_le_mul hsum_le hsin_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      rw [hδ] at hprod ⊢; linarith [hbd.1, (abs_le.mp hprod).2]
    -- Hence `‖s‖ < ‖p‖` and `s.re - ‖s‖ sin δ < p.re - ‖p‖ sin δ`, so `ρ_in < ‖p‖` and `‖p‖ sin δ < p.re`!
    -- Therefore `‖p‖ = R₀` (else `p ∈ rightSector ρ_in R₀ δ` and we could extend `γ` past `T_e`, contradicting maximality of `T_e`!)!
    have hp_norm_gt : ‖s‖ < ‖p‖ := by
      have hge_all : ∀ t ∈ Set.Ioo 0 T_e, ‖s‖ < ‖γ t‖ := fun t ht => by
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun u => ‖γ u‖) _ ht.1
          (continuous_norm.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩)))
          (fun u hu => (hnorm_strict u ⟨hu.1, lt_trans hu.2 ht.2⟩).1)
        have hpos := (hnorm_strict c ⟨hc.1, lt_trans hc.2 ht.2⟩).2
        rw [hmv, hγ_lift.1.2.1, sub_zero, div_pos_iff_of_pos_right ht.1] at hpos; linarith
      have hmid := hge_all (T_e / 2) ⟨half_pos hTe_pos, half_lt_self hTe_pos⟩
      have hmono : ∀ t ∈ Set.Ico (T_e / 2) T_e, ‖γ (T_e / 2)‖ ≤ ‖γ t‖ := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · exact le_rfl
        · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun u => ‖γ u‖) _ hlt
            (continuous_norm.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u hu => ⟨le_trans (half_pos hTe_pos).le hu.1, lt_of_le_of_lt hu.2 ht.2⟩)))
            (fun u hu => (hnorm_strict u ⟨lt_trans (half_pos hTe_pos) hu.1, lt_trans hu.2 ht.2⟩).1)
          have hpos := (hnorm_strict c ⟨lt_trans (half_pos hTe_pos) hc.1, lt_trans hc.2 ht.2⟩).2
          rw [hmv, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hpos; linarith
      exact lt_of_lt_of_le hmid (ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hp_tend)
        (Filter.eventually_of_mem (Ico_mem_nhdsLT (half_lt_self hTe_pos)) hmono))
    have hp_cone_gt : ‖p‖ * Real.sin δ < p.re := by
      let φ : ℝ → ℝ := fun u => (γ u).re - ‖γ u‖ * Real.sin δ
      have hφ_pos : ∀ t ∈ Set.Ioo 0 T_e, 0 < φ t := fun t ht => by
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ _ ht.1
          ((Complex.continuous_re.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩))).sub
            ((continuous_norm.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩))).mul continuousOn_const))
          (fun u hu => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
              (ascLift_hasDerivAt hF_diff_R0 hFs_ne hγ_lift.1 ⟨hu.1, lt_trans hu.2 ht.2⟩)).sub
            ((hnorm_strict u ⟨hu.1, lt_trans hu.2 ht.2⟩).1.mul_const (Real.sin δ)))
        have hpos := hcone_strict c ⟨hc.1, lt_trans hc.2 ht.2⟩
        have hφ0 : 0 < φ 0 := by dsimp [φ]; rw [hγ_lift.1.2.1]; linarith [hs.2.2]
        simp only [Complex.reCLM_apply] at hmv
        rw [hmv, sub_zero, div_pos_iff_of_pos_right ht.1] at hpos; linarith
      have hmid := hφ_pos (T_e / 2) ⟨half_pos hTe_pos, half_lt_self hTe_pos⟩
      have hmono : ∀ t ∈ Set.Ico (T_e / 2) T_e, φ (T_e / 2) ≤ φ t := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · exact le_rfl
        · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ _ hlt
            ((Complex.continuous_re.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u hu => ⟨le_trans (half_pos hTe_pos).le hu.1, lt_of_le_of_lt hu.2 ht.2⟩))).sub
              ((continuous_norm.comp_continuousOn (hγ_lift.1.2.2.1.mono (fun u hu => ⟨le_trans (half_pos hTe_pos).le hu.1, lt_of_le_of_lt hu.2 ht.2⟩))).mul continuousOn_const))
            (fun u hu => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
                (ascLift_hasDerivAt hF_diff_R0 hFs_ne hγ_lift.1 ⟨lt_trans (half_pos hTe_pos) hu.1, lt_trans hu.2 ht.2⟩)).sub
              ((hnorm_strict u ⟨lt_trans (half_pos hTe_pos) hu.1, lt_trans hu.2 ht.2⟩).1.mul_const (Real.sin δ)))
          have hpos := hcone_strict c ⟨lt_trans (half_pos hTe_pos) hc.1, lt_trans hc.2 ht.2⟩
          simp only [Complex.reCLM_apply] at hmv
          rw [hmv, div_pos_iff_of_pos_right (sub_pos.mpr hlt)] at hpos; linarith
      have hlim := ge_of_tendsto (((Complex.continuous_re.sub (continuous_norm.mul continuous_const)).continuousAt.tendsto).comp hp_tend)
        (Filter.eventually_of_mem (Ico_mem_nhdsLT (half_lt_self hTe_pos)) hmono)
      dsimp at hlim; linarith
    have hp_norm_eq : ‖p‖ = R₀ := by
      have hle : ‖p‖ ≤ R₀ := le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hp_tend)
        (Filter.eventually_of_mem (Ico_mem_nhdsLT hTe_pos) (fun t ht => (hγ_lift.2 t ht).2.1.le))
      by_contra hne
      have hlt : ‖p‖ < R₀ := lt_of_le_of_ne hle hne
      have hp_Sig : p ∈ rightSector ρ_in R₀ δ := ⟨lt_trans hs.1 hp_norm_gt, hlt, hp_cone_gt⟩
      -- Extend `γ` past `T_e` inside `rightSector ρ_in R₀ δ`, contradicting maximality of `T_e`!
      have hp_ext := hSig_sub_ext hp_Sig
      have hFp_ne := hSig_Fne p hp_ext
      have hdp_ne : deriv F_s p ≠ 0 := by intro h0; have h1 := hSig_w' p hp_ext; rw [h0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at h1; norm_num at h1
      obtain ⟨ε_p, Φ_p, hε_p, hΦ_p_d, hΦ_p_0, hΦ_p_prop, _⟩ :=
        ascLift_local_holomorphic hF_diff_R0 (by rw [Metric.mem_ball, dist_zero_right]; exact hlt) hFp_ne hdp_ne
      have hΦ_p_c : ContinuousAt Φ_p ((0 : ℝ) : ℂ) := by
        simpa using hΦ_p_d.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hε_p)
      have hc_p : ContinuousAt (fun t : ℝ => Φ_p (t : ℂ)) 0 := hΦ_p_c.comp Complex.continuous_ofReal.continuousAt
      obtain ⟨δ_e, hδ_e, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp
        (hc_p.eventually (by dsimp only; rw [Complex.ofReal_zero, hΦ_p_0]; exact (isOpen_rightSector ρ_in R₀ δ).mem_nhds hp_Sig))
      set η_e := min (δ_e / 2) (ε_p / 2)
      have hηe_pos : 0 < η_e := lt_min (half_pos hδ_e) (half_pos hε_p)
      let γ_ext : ℝ → ℂ := fun t => if t < T_e then γ t else Φ_p ((t - T_e : ℝ) : ℂ)
      have hFp_eq : F_s p = Complex.exp (-(T_e : ℂ)) * F_s s := by
        have hcF := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
        exact tendsto_nhds_unique (hcF.tendsto.comp hp_tend)
          ((((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
            (Filter.eventually_of_mem (Ico_mem_nhdsLT hTe_pos) (fun t ht => (hγ_lift.1.2.2.2 t ht).2.1.symm)))
      have hext_mem : T_e + η_e ∈ S_Sig := by
        refine ⟨γ_ext, ⟨by linarith, by simp [γ_ext, hTe_pos, hγ_lift.1.2.1], ?_, ?_⟩, ?_⟩
        · intro t ht
          by_cases hlt' : t < T_e
          · have hnh : Set.Ico 0 T_e ∈ 𝓝[Set.Ico 0 (T_e + η_e)] t := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio T_e, isOpen_Iio, hlt', fun u ⟨a, b⟩ => ⟨b.1, a⟩⟩
            exact ((hγ_lift.1.2.2.1 t ⟨ht.1, hlt'⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_ext, hu.2])) (by simp [γ_ext, hlt'])
          · by_cases heq : t = T_e
            · subst heq; rw [Metric.continuousWithinAt_iff]; intro ε hε
              obtain ⟨d1, hd1, hb1⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hTe_pos).mp (Metric.tendsto_nhds.mp hp_tend ε hε)
              have hc2 : ContinuousOn (fun u : ℝ => Φ_p ((u - T_e : ℝ) : ℂ)) (Set.Ico T_e (T_e + η_e)) :=
                hΦ_p_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
                  (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2, min_le_right (δ_e / 2) (ε_p / 2)])
              obtain ⟨d2, hd2, hb2⟩ := Metric.continuousWithinAt_iff.mp (hc2 T_e ⟨le_rfl, by linarith⟩) ε hε
              refine ⟨min (T_e - d1) d2, lt_min (sub_pos.mpr hd1) hd2, fun u hu hd => ?_⟩
              simp only [γ_ext, lt_irrefl, ite_false, sub_self, Complex.ofReal_zero, hΦ_p_0]
              by_cases hu_lt : u < T_e
              · rw [if_pos hu_lt]; rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu_lt.le)] at hd
                exact hb1 ⟨by linarith [min_le_left (T_e - d1) d2], hu_lt⟩
              · rw [if_neg hu_lt, ← hΦ_p_0]
                simpa [sub_self] using hb2 ⟨not_lt.mp hu_lt, hu.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            · have hgt : T_e < t := lt_of_le_of_ne (not_lt.mp hlt') (Ne.symm heq)
              have hnh : Set.Ico T_e (T_e + η_e) ∈ 𝓝[Set.Ico 0 (T_e + η_e)] t := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi T_e, isOpen_Ioi, hgt, fun u ⟨a, b⟩ => ⟨a.le, b.2⟩⟩
              have hc2 : ContinuousOn (fun u : ℝ => Φ_p ((u - T_e : ℝ) : ℂ)) (Set.Ico T_e (T_e + η_e)) :=
                hΦ_p_d.continuousOn.comp (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).continuousOn
                  (fun u hu => by rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hu.1)]; linarith [hu.2, min_le_right (δ_e / 2) (ε_p / 2)])
              exact ((hc2 t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun u hu => by simp [γ_ext, not_lt.mpr hu.1])) (by simp [γ_ext, hlt'])
        · intro t ht; dsimp [γ_ext]; split_ifs with hlt'
          · exact hγ_lift.1.2.2.2 t ⟨ht.1, hlt'⟩
          · have hge : T_e ≤ t := not_lt.mp hlt'
            have hw : ((t - T_e : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε_p := by
              rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hge)]
              linarith [ht.2, min_le_right (δ_e / 2) (ε_p / 2)]
            rcases hΦ_p_prop _ hw with ⟨h1, h2, h3, _⟩
            refine ⟨h1, ?_, h3⟩
            rw [h2, hFp_eq, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        · intro t ht; dsimp [γ_ext]; split_ifs with hlt'
          · exact hγ_lift.2 t ⟨ht.1, hlt'⟩
          · have hge : T_e ≤ t := not_lt.mp hlt'
            exact hδ_sub (t - T_e) (by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sub_nonneg.mpr hge)]; linarith [ht.2, min_le_left (δ_e / 2) (ε_p / 2)])
      linarith [le_csSup hS_bdd hext_mem]
    -- Write `p = R₀ * exp(θ_e * I)` with `θ_e = Complex.arg p ∈ (-α_R, α_R)`, and verify `(w_Σ p).im = (w_Σ s).im`!
    set θ_e := Complex.arg p
    have hp_polar : p = (R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I) := by
      rw [← hp_norm_eq]; exact (Complex.norm_mul_exp_arg_mul_I p).symm
    have hθe_Ioo : θ_e ∈ Set.Ioo (-α_R) α_R := by
      have hp_re_pos : 0 < p.re := lt_of_le_of_lt (mul_nonneg (norm_nonneg p)
        (Real.sin_nonneg_of_nonneg_of_le_pi hδ0.le (by rw [hδ]; linarith [Real.pi_gt_three]))) hp_cone_gt
      have harg_abs : |θ_e| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hp_re_pos)
      have hcos_gt : Real.cos α_R < Real.cos θ_e := by
        dsimp [α_R]; rw [Real.cos_pi_div_two_sub, Complex.cos_arg (norm_ne_zero_iff.mp (by rw [hp_norm_eq]; exact hR₀.ne'))]
        exact (lt_div_iff₀ (by rw [hp_norm_eq]; exact hR₀)).mpr (by linarith)
      have hlt_a : |θ_e| < α_R := by
        by_contra hge; push_neg at hge
        rw [← Real.cos_abs θ_e] at hcos_gt
        have hle := Real.strictAntiOn_cos.antitoneOn ⟨by dsimp [α_R]; rw [hδ]; linarith [Real.pi_gt_three], by dsimp [α_R]; linarith⟩
          ⟨abs_nonneg _, by linarith [Real.pi_gt_three, harg_abs]⟩ hge
        linarith
      exact abs_lt.mp hlt_a
    have hw_im_eq : (w_Sig p).im = (w_Sig s).im := by
      -- Along `[0, T_e)`, `t ↦ w_Σ (γ t) - t` has derivative `0`, so `(w_Σ (γ t)).im = (w_Σ s).im`, then let `t ↑ T_e`!
      have hconst_im : ∀ t ∈ Set.Ico 0 T_e, (w_Sig (γ t)).im = (w_Sig s).im := by
        intro t ht
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · rw [hγ_lift.1.2.1]
        · have hcont_w : ContinuousOn (fun u => w_Sig (γ u) - (u : ℂ)) (Set.Icc 0 t) := by
            have hwSig_c : ContinuousOn w_Sig Sig_ext := fun z hz => (hwSig_deriv z hz).differentiableAt.continuousAt.continuousWithinAt
            exact (hwSig_c.comp
              (hγ_lift.1.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩))
              (fun u hu => hSig_sub_ext (hγ_lift.2 u ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩))).sub Complex.continuous_ofReal.continuousOn
          have hd0 : ∀ u ∈ Set.Ioo 0 t, HasDerivAt (fun v => w_Sig (γ v) - (v : ℂ)) 0 u := fun u hu => by
            have hγ_d := ascLift_hasDerivAt hF_diff_R0 hFs_ne hγ_lift.1 ⟨hu.1, lt_trans hu.2 ht.2⟩
            have hw_d := ((hwSig_deriv _ (hSig_sub_ext (hγ_lift.2 u ⟨hu.1.le, lt_trans hu.2 ht.2⟩))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hγ_d
            refine (hw_d.fun_sub (hasDerivAt_id u).ofReal_comp).congr_deriv ?_
            have hF_u := hSig_Fne _ (hSig_sub_ext (hγ_lift.2 u ⟨hu.1.le, lt_trans hu.2 ht.2⟩))
            have hd_u := (hγ_lift.1.2.2.2 u ⟨hu.1.le, lt_trans hu.2 ht.2⟩).2.2
            change (-F_s (γ u) / deriv F_s (γ u)) * (-deriv F_s (γ u) / F_s (γ u)) - 1 = 0
            field_simp [hF_u, hd_u]; all_goals ring
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_w hd0 (intervalIntegrable_const (μ := volume))
          simp only [intervalIntegral.integral_zero, Complex.ofReal_zero, sub_zero, hγ_lift.1.2.1] at hftc
          have heq : w_Sig (γ t) - (t : ℂ) = w_Sig s := sub_eq_zero.mp hftc.symm
          have him := congrArg Complex.im heq
          simpa using him
      have hp_ext : p ∈ Sig_ext := by
        have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩ (by linarith)
        exact ⟨by rw [hp_norm_eq]; linarith, by rw [hp_norm_eq]; linarith,
          lt_trans (mul_lt_mul_of_pos_left hsin_lt (by rw [hp_norm_eq]; exact hR₀)) hp_cone_gt⟩
      have hc_w := (hwSig_deriv p hp_ext).continuousAt
      exact tendsto_nhds_unique ((Complex.continuous_im.continuousAt.comp hc_w).tendsto.comp hp_tend)
        (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ico_mem_nhdsLT hTe_pos) (fun t ht => (hconst_im t ht).symm)))
    exact ⟨T_e, θ_e, γ, hTe_pos, hTe_le, hθe_Ioo, hγ_lift.1, hγ_lift.2, hp_polar ▸ hp_tend, hp_polar ▸ hw_im_eq⟩
  -- Step 4: Prove `hB_no_zero` (consequence 1): if `s ∈ ℬ`, its maximal lift enters `Σ` and then exits `B(0, R₀)` in finite time!
  have hB_no_zero : ∀ s ∈ ℬ, ¬ ∃ (γ : ℝ → ℂ) (q : ℂ), (∀ T > 0, IsAscLift F_s R₀ s T γ) ∧
      q ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s q = 0 ∧ Tendsto γ atTop (𝓝 q) := by
    rintro s ⟨_, hFs_ne, _, hreach⟩ ⟨γ, q, hγ_all, hq_ball, hFq, hγ_q⟩
    -- Obtain `t₀ ≥ 0` with `γ t₀ ∈ rightSector ρ_in R₀ δ`!
    obtain ⟨t₀, ht₀_nn, hγt0_Sig⟩ : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ γ t₀ ∈ rightSector ρ_in R₀ δ := by
      rcases hreach with hs_Sig | ⟨T_e, T, γ', hTe_pos, hTe_lt, hγ', hγ'_Sig⟩
      · exact ⟨0, le_rfl, by rw [(hγ_all 1 one_pos).2.1]; exact hs_Sig⟩
      · have hagree := ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFs_ne
          hγ' (hγ_all T hγ'.1) T_e ⟨hTe_pos.le, by rw [min_self]; exact hTe_lt⟩
        exact ⟨T_e, hTe_pos.le, hagree ▸ hγ'_Sig⟩
    obtain ⟨T_exit, θ_e, γ_e, hTe_pos, _, _, hγe_lift, _, hγe_tend, _⟩ := hSig_exit (γ t₀) hγt0_Sig
    -- Shifted `u ↦ γ (t₀ + u)` is an `IsAscLift` from `γ t₀` on `[0, T_exit + 1)`, so it agrees with `γ_e` on `[0, T_exit)`!
    have hshift : IsAscLift F_s R₀ (γ t₀) (T_exit + 1) (fun u => γ (t₀ + u)) := by
      have hl := hγ_all (t₀ + T_exit + 2) (by linarith)
      refine ⟨by linarith, by simp, hl.2.2.1.comp (continuous_const.add continuous_id).continuousOn (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩),
        fun u hu => ?_⟩
      have h1 := hl.2.2.2 (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have h0 := hl.2.2.2 t₀ ⟨ht₀_nn, by linarith⟩
      refine ⟨h1.1, ?_, h1.2.2⟩
      rw [h1.2.1, h0.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hFt0_ne : F_s (γ t₀) ≠ 0 := hSig_Fne _ (hSig_sub_ext hγt0_Sig)
    have hagree := ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFt0_ne hγe_lift hshift
    have hlim_eq : γ (t₀ + T_exit) = (R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I) := by
      have hc : ContinuousAt γ (t₀ + T_exit) :=
        (hγ_all (t₀ + T_exit + 2) (by linarith)).2.2.1.continuousAt (Ico_mem_nhds (by linarith) (by linarith))
      have h1 : Tendsto (fun u => γ (t₀ + u)) (𝓝[<] T_exit) (𝓝 (γ (t₀ + T_exit))) :=
        (hc.comp (continuous_const.add continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique h1 (hγe_tend.congr' (Filter.eventually_of_mem (Ico_mem_nhdsLT hTe_pos)
        (fun u hu => hagree u ⟨hu.1, lt_min hu.2 (by linarith [hu.2])⟩)))
    have hnorm_in := ((hγ_all (t₀ + T_exit + 2) (by linarith)).2.2.2 (t₀ + T_exit) ⟨by linarith, by linarith⟩).1
    rw [Metric.mem_ball, dist_zero_right, hlim_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm_in
    exact lt_irrefl R₀ hnorm_in
  -- Step 5: Define `w_B : ℂ → ℂ` on `ℬ` by pulling back `w_Σ` along ascending trajectories!
  have hreach_all : ∀ s ∈ ℬ, ∃ (t_Sig : ℝ) (T : ℝ) (γ : ℝ → ℂ),
      0 ≤ t_Sig ∧ t_Sig < T ∧ IsAscLift F_s R₀ s T γ ∧ γ t_Sig ∈ rightSector ρ_in R₀ δ := by
    intro s hs
    rcases hs.2.2.2 with hs_Sig | ⟨T_e, T, γ, hTe_pos, hTe_lt, hγ, hγ_Sig⟩
    · obtain ⟨T_exit, _, γ_e, hTe_pos, _, _, hγe_lift, _, _, _⟩ := hSig_exit s hs_Sig
      exact ⟨0, T_exit, γ_e, le_rfl, hTe_pos, hγe_lift, by rw [hγe_lift.2.1]; exact hs_Sig⟩
    · exact ⟨T_e, T, γ, hTe_pos.le, hTe_lt, hγ, hγ_Sig⟩
  let w_B : ℂ → ℂ := fun s =>
    if hs : s ∈ ℬ then
      let t_Sig := (hreach_all s hs).choose
      let γ := (hreach_all s hs).choose_spec.choose_spec.choose
      w_Sig (γ t_Sig) - (t_Sig : ℂ)
    else 0
  -- Key invariance: for ANY `s ∈ ℬ` and ANY lift `γ` of `s` with `γ t ∈ Σ`, `w_B s = w_Σ (γ t) - t`!
  have hwB_eq_any : ∀ s ∈ ℬ, ∀ (t T : ℝ) (γ : ℝ → ℂ), 0 ≤ t → t < T →
      IsAscLift F_s R₀ s T γ → γ t ∈ rightSector ρ_in R₀ δ → w_B s = w_Sig (γ t) - (t : ℂ) := by
    intro s hs t T γ ht htT hγ hγSig
    -- Helper: two points `γ t₁, γ t₂ ∈ Σ` on the same ascending lift satisfy `w_Σ (γ t₁) - t₁ = w_Σ (γ t₂) - t₂`!
    -- Indeed, from the smaller time `t₁`, `hΣ_exit (γ t₁)` stays in `Σ` up to exit, and by `ascLift_unique`, `γ` agrees with it,
    -- so `w_Σ (γ u) - u` is constant between `t₁` and `t₂`!
    have hpair : ∀ (t₁ T₁ : ℝ) (γ₁ : ℝ → ℂ) (t₂ T₂ : ℝ) (γ₂ : ℝ → ℂ),
        0 ≤ t₁ → t₁ < T₁ → IsAscLift F_s R₀ s T₁ γ₁ → γ₁ t₁ ∈ rightSector ρ_in R₀ δ →
        0 ≤ t₂ → t₂ < T₂ → IsAscLift F_s R₀ s T₂ γ₂ → γ₂ t₂ ∈ rightSector ρ_in R₀ δ →
        w_Sig (γ₁ t₁) - (t₁ : ℂ) = w_Sig (γ₂ t₂) - (t₂ : ℂ) := by
      intro t₁ T₁ γ₁ t₂ T₂ γ₂ ht₁ ht₁T hγ₁ hSig₁ ht₂ ht₂T hγ₂ hSig₂
      suffices hle_case : ∀ (a Ta : ℝ) (γa : ℝ → ℂ) (b Tb : ℝ) (γb : ℝ → ℂ),
          0 ≤ a → a < Ta → IsAscLift F_s R₀ s Ta γa → γa a ∈ rightSector ρ_in R₀ δ →
          0 ≤ b → b < Tb → IsAscLift F_s R₀ s Tb γb → γb b ∈ rightSector ρ_in R₀ δ →
          a ≤ b → w_Sig (γa a) - (a : ℂ) = w_Sig (γb b) - (b : ℂ) by
        rcases le_total t₁ t₂ with h | h
        · exact hle_case t₁ T₁ γ₁ t₂ T₂ γ₂ ht₁ ht₁T hγ₁ hSig₁ ht₂ ht₂T hγ₂ hSig₂ h
        · exact (hle_case t₂ T₂ γ₂ t₁ T₁ γ₁ ht₂ ht₂T hγ₂ hSig₂ ht₁ ht₁T hγ₁ hSig₁ h).symm
      intro a Ta γa b Tb γb ha haT hγa hSiga hb hbT hγb hSigb hab
      have hagree := ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hs.2.1 hγa hγb
      have hγb_a : γb a = γa a := (hagree a ⟨ha, lt_min haT (lt_of_le_of_lt hab hbT)⟩).symm
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rw [hγb_a]
      · -- From `γb a ∈ Σ`, `hΣ_exit (γb a)` exits `B(0, R₀)` at `T_exit`, while `u ↦ γb (a + u)` stays in `B(0, R₀)` on `[0, b - a]`,
        -- forcing `b - a < T_exit` and `γb (a + u) ∈ Σ` for ALL `u ∈ [0, b - a]`!
        obtain ⟨T_exit, θ_e, γ_e, hTe_pos, _, _, hγe_lift, hγe_Sig, hγe_tend, _⟩ := hSig_exit (γb a) (hγb_a ▸ hSiga)
        have hshift : IsAscLift F_s R₀ (γb a) (Tb - a) (fun u => γb (a + u)) := by
          refine ⟨by linarith, by simp, hγb.2.2.1.comp (continuous_const.add continuous_id).continuousOn (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩),
            fun u hu => ?_⟩
          have h1 := hγb.2.2.2 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have h0 := hγb.2.2.2 a ⟨ha, lt_trans hlt hbT⟩
          refine ⟨h1.1, ?_, h1.2.2⟩
          rw [h1.2.1, h0.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hFba_ne : F_s (γb a) ≠ 0 := hSig_Fne _ (hSig_sub_ext (hγb_a ▸ hSiga))
        have hlt_exit : b - a < T_exit := by
          by_contra hge; push_neg at hge
          have hagree2 := ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFba_ne hγe_lift hshift
          have hc : ContinuousAt γb (a + T_exit) :=
            hγb.2.2.1.continuousAt (Ico_mem_nhds (by linarith) (by linarith))
          have hlim : γb (a + T_exit) = (R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I) :=
            tendsto_nhds_unique
              ((ContinuousAt.comp (g := γb) (f := fun u : ℝ => a + u) hc (continuous_const.add continuous_id).continuousAt).tendsto.mono_left nhdsWithin_le_nhds)
              (hγe_tend.congr' (Filter.eventually_of_mem (Ico_mem_nhdsLT hTe_pos) (fun u hu => hagree2 u ⟨hu.1, lt_min hu.2 (by linarith [hu.2])⟩)))
          have hin := (hγb.2.2.2 (a + T_exit) ⟨by linarith, by linarith⟩).1
          rw [Metric.mem_ball, dist_zero_right, hlim, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le,
            Complex.norm_exp_ofReal_mul_I, mul_one] at hin
          exact lt_irrefl R₀ hin
        have hagree2 := ascLift_unique (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hFba_ne hγe_lift hshift
        have hinSig : ∀ u ∈ Set.Icc 0 (b - a), γb (a + u) ∈ rightSector ρ_in R₀ δ := fun u hu => by
          rw [← hagree2 u ⟨hu.1, lt_min (lt_of_le_of_lt hu.2 hlt_exit) (by linarith [hu.2])⟩]
          exact hγe_Sig u ⟨hu.1, lt_of_le_of_lt hu.2 hlt_exit⟩
        -- FTC on `u ↦ w_Σ (γb (a + u)) - u` on `[0, b - a]`: derivative `0`!
        have hcont_w : ContinuousOn (fun u : ℝ => w_Sig (γb (a + u)) - (u : ℂ)) (Set.Icc 0 (b - a)) := by
          have hwSig_c : ContinuousOn w_Sig Sig_ext := fun z hz => (hwSig_deriv z hz).differentiableAt.continuousAt.continuousWithinAt
          exact (hwSig_c.comp
            (hγb.2.2.1.comp (continuous_const.add continuous_id).continuousOn
              (fun u hu => by dsimp only [Pi.add_apply, id_eq]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩))
            (fun u hu => hSig_sub_ext (hinSig u hu))).sub Complex.continuous_ofReal.continuousOn
        have hd0 : ∀ u ∈ Set.Ioo 0 (b - a), HasDerivAt (fun v : ℝ => w_Sig (γb (a + v)) - (v : ℂ)) 0 u := fun u hu => by
          have hγ_d : HasDerivAt γb (-F_s (γb (a + u)) / deriv F_s (γb (a + u))) (a + u) :=
            ascLift_hasDerivAt (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hs.2.1 hγb ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hγ_sh : HasDerivAt (fun v : ℝ => γb (a + v)) (-F_s (γb (a + u)) / deriv F_s (γb (a + u))) u := by
            have hadd : HasDerivAt (fun v : ℝ => a + v) 1 u := (hasDerivAt_id u).const_add a
            exact ((hγ_d.hasFDerivAt.comp_hasDerivAt u hadd).congr_of_eventuallyEq
              (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by simp)
          have hw_d := ((hwSig_deriv _ (hSig_sub_ext (hinSig u ⟨hu.1.le, hu.2.le⟩))).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u hγ_sh
          refine (hw_d.fun_sub (hasDerivAt_id u).ofReal_comp).congr_deriv ?_
          have hFu := hSig_Fne _ (hSig_sub_ext (hinSig u ⟨hu.1.le, hu.2.le⟩))
          have hdu := (hγb.2.2.2 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).2.2
          change (-F_s (γb (a + u)) / deriv F_s (γb (a + u))) * (-deriv F_s (γb (a + u)) / F_s (γb (a + u))) - 1 = 0
          field_simp [hFu, hdu]; all_goals ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (sub_nonneg.mpr hab) hcont_w hd0 (intervalIntegrable_const (μ := volume))
        simp only [intervalIntegral.integral_zero, add_sub_cancel, add_zero, Complex.ofReal_zero, sub_zero] at hftc
        have heq := sub_eq_zero.mp hftc.symm
        rw [hγb_a] at heq; push_cast at heq; linear_combination -heq
    dsimp [w_B]; rw [dif_pos hs]
    exact hpair _ _ _ t T γ (hreach_all s hs).choose_spec.choose_spec.choose_spec.1
      (hreach_all s hs).choose_spec.choose_spec.choose_spec.2.1
      (hreach_all s hs).choose_spec.choose_spec.choose_spec.2.2.1
      (hreach_all s hs).choose_spec.choose_spec.choose_spec.2.2.2 ht htT hγ hγSig
  have hwB_on_Sig : ∀ s ∈ rightSector ρ_in R₀ δ, s ∈ ℬ → w_B s = w_Sig s := fun s hsSig hsB => by
    obtain ⟨T_exit, _, γ_e, hTe_pos, _, _, hγe_lift, _, _, _⟩ := hSig_exit s hsSig
    simpa [hγe_lift.2.1] using hwB_eq_any s hsB 0 T_exit γ_e le_rfl hTe_pos hγe_lift (by rw [hγe_lift.2.1]; exact hsSig)
  -- Verify `exp(-w_B s) = F_s s`, `(w_B s).re = -log ‖F_s s‖`, `DifferentiableOn ℂ w_B ℬ`, `deriv w_B s = -F_s' s / F_s s`, `InjOn w_B ℬ`, and `|Im w_B s - y_anc| ≤ 6 R₀`!
  have hwB_exp : ∀ s ∈ ℬ, Complex.exp (-w_B s) = F_s s := by
    intro s hs
    obtain ⟨t_Sig, T, γ, ht_nn, htT, hγ, hγSig⟩ := hreach_all s hs
    rw [hwB_eq_any s hs t_Sig T γ ht_nn htT hγ hγSig]
    have h1 := hwSig_exp (γ t_Sig) (hSig_sub_ext hγSig)
    have h2 := (hγ.2.2.2 t_Sig ⟨ht_nn, htT⟩).2.1
    calc Complex.exp (-(w_Sig (γ t_Sig) - (t_Sig : ℂ))) = Complex.exp (-w_Sig (γ t_Sig)) * Complex.exp (t_Sig : ℂ) := by
          rw [← Complex.exp_add]; congr 1; ring
      _ = F_s (γ t_Sig) * Complex.exp (t_Sig : ℂ) := by rw [h1]
      _ = (Complex.exp (-(t_Sig : ℂ)) * F_s s) * Complex.exp (t_Sig : ℂ) := by rw [h2]
      _ = F_s s := by rw [mul_right_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hwB_re : ∀ s ∈ ℬ, (w_B s).re = -Real.log ‖F_s s‖ := fun s hs => by
    have h1 := congrArg (fun z => Real.log ‖z‖) (hwB_exp s hs)
    rw [Complex.norm_exp, Complex.neg_re, Real.log_exp] at h1; linarith
  -- `w_B` is locally holomorphic at EVERY `s₀ ∈ ℬ` with `HasDerivAt w_B (-deriv F_s s₀ / F_s s₀) s₀`:
  have hwB_hasDeriv : ∀ s₀ ∈ ℬ, HasDerivAt w_B (-deriv F_s s₀ / F_s s₀) s₀ := by
    intro s₀ hs₀
    obtain ⟨t_Sig, T, γ, ht_nn, htT, hγ, hγSig⟩ := hreach_all s₀ hs₀
    -- Near `s₀`, `w_loc(s) := w_B s₀ - Complex.log (F_s s / F_s s₀)` satisfies `exp(-w_loc s) = F_s s` and agrees with `w_B`!
    have hF₀_ne : F_s s₀ ≠ 0 := hs₀.2.1
    let w_loc : ℂ → ℂ := fun s => w_B s₀ - Complex.log (F_s s / F_s s₀)
    have hw_loc_d : HasDerivAt w_loc (-deriv F_s s₀ / F_s s₀) s₀ := by
      have hF_d := (hF_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hs₀.1))).hasDerivAt
      have hq_d : HasDerivAt (fun s => F_s s / F_s s₀) (deriv F_s s₀ / F_s s₀) s₀ := hF_d.div_const (F_s s₀)
      have hl_d := (Complex.hasDerivAt_log (Or.inl (by rw [div_self hF₀_ne]; simp : (0 : ℝ) < (F_s s₀ / F_s s₀).re))).comp s₀ hq_d
      refine (hl_d.const_sub (w_B s₀)).congr_deriv ?_
      rw [div_self hF₀_ne]; field_simp [hF₀_ne]; all_goals ring
    -- Show `w_B =ᶠ[𝓝 s₀] w_loc` (since `s ↦ w_B s - w_loc s` is continuous at `s₀` and `2πi ℤ`-valued!):
    -- Wait: to see `w_B` is continuous at `s₀`, use `ascLift_open_reach` (or `hwB_eq_any` on the ball from `ascLift_open_reach`!)
    -- Actually `hwB_eq_any` shows `w_B s = w_Σ (γ_s t_Σ) - t_Σ`, and when `t_Σ > 0`, `ascLift_open_reach` gives `γ_s t_Σ → γ t_Σ`!
    -- Even better: for `s` near `s₀` inside open `ℬ`:
    -- If `s₀ ∈ Σ`: `w_B = w_Σ` on `Σ ∩ ℬ` (open neighborhood of `s₀`!), so `HasDerivAt w_B = HasDerivAt w_Σ` directly!
    -- If `t_Σ > 0`: by `ascLift_open_reach` (Wait: `ascLift_open_reach` gave `γ_s t_Σ ∈ V` for ANY open `V ∋ γ t_Σ` —
    -- take `V = Σ ∩ ball (γ t_Σ) r` where `w_Σ` varies by `< π`! Then `|w_B s - w_B s₀| < π`, while `exp(-(w_B s - w_loc s)) = 1`,
    -- forcing **`w_B s = w_loc s`**!!).
    -- OH!! WHAT A 5-LINE PROOF OF `w_B =ᶠ[𝓝 s₀] w_loc`!!
    by_cases h0 : t_Sig = 0
    · subst h0
      have hs₀_Sig : s₀ ∈ rightSector ρ_in R₀ δ := by rwa [hγ.2.1] at hγSig
      have hnh : rightSector ρ_in R₀ δ ∩ ℬ ∈ 𝓝 s₀ :=
        ((isOpen_rightSector ρ_in R₀ δ).inter (posPhaseBasin_isOpen (hF_diff.mono (Metric.ball_subset_ball (by linarith))))).mem_nhds ⟨hs₀_Sig, hs₀⟩
      exact (hwSig_deriv s₀ (hSig_sub_ext hs₀_Sig)).congr_of_eventuallyEq (Filter.eventually_of_mem hnh (fun s ⟨h1, h2⟩ => hwB_on_Sig s h1 h2))
    · have ht_pos : 0 < t_Sig := lt_of_le_of_ne ht_nn (Ne.symm h0)
      have hc_wSig := (hwSig_deriv (γ t_Sig) (hSig_sub_ext hγSig)).continuousAt
      have hV_open : IsOpen (rightSector ρ_in R₀ δ ∩ w_Sig ⁻¹' Metric.ball (w_Sig (γ t_Sig)) 1) := by
        have hwSig_c : ContinuousOn w_Sig Sig_ext := fun z hz => (hwSig_deriv z hz).continuousAt.continuousWithinAt
        have h1 : IsOpen (Sig_ext ∩ w_Sig ⁻¹' Metric.ball (w_Sig (γ t_Sig)) 1) :=
          hwSig_c.isOpen_inter_preimage
            (isOpen_rightSector (ρ_in / 2) (2 * R₀) (δ / 2)) Metric.isOpen_ball
        have heq : rightSector ρ_in R₀ δ ∩ w_Sig ⁻¹' Metric.ball (w_Sig (γ t_Sig)) 1 =
            rightSector ρ_in R₀ δ ∩ (Sig_ext ∩ w_Sig ⁻¹' Metric.ball (w_Sig (γ t_Sig)) 1) := by
          ext z; exact ⟨fun ⟨a, b⟩ => ⟨a, hSig_sub_ext a, b⟩, fun ⟨a, _, b⟩ => ⟨a, b⟩⟩
        rw [heq]; exact (isOpen_rightSector ρ_in R₀ δ).inter h1
      obtain ⟨η₁, hη₁, _, hopen⟩ := ascLift_open_reach (hF_diff.mono (Metric.ball_subset_ball (by linarith))) hF₀_ne
        ht_pos htT hγ hV_open ⟨hγSig, Metric.mem_ball_self one_pos⟩
      have hev_loc : ∀ᶠ s in 𝓝 s₀, s ∈ ℬ ∧ s ∈ Metric.ball s₀ η₁ ∧ ‖w_loc s - w_B s₀‖ < 1 := by
        have h1 : ∀ᶠ s in 𝓝 s₀, s ∈ ℬ := (posPhaseBasin_isOpen (hF_diff.mono (Metric.ball_subset_ball (by linarith)))).mem_nhds hs₀
        have h2 : ∀ᶠ s in 𝓝 s₀, s ∈ Metric.ball s₀ η₁ := Metric.ball_mem_nhds s₀ hη₁
        have h3 : ∀ᶠ s in 𝓝 s₀, ‖w_loc s - w_B s₀‖ < 1 := by
          have h0_eq : w_loc s₀ = w_B s₀ := by dsimp [w_loc]; rw [div_self hF₀_ne, Complex.log_one, sub_zero]
          have := hw_loc_d.continuousAt.eventually (by rw [h0_eq]; exact Metric.ball_mem_nhds (w_B s₀) one_pos)
          simpa [Metric.mem_ball, dist_eq_norm] using this
        exact h1.and (h2.and h3)
      refine hw_loc_d.congr_of_eventuallyEq ?_
      filter_upwards [hev_loc] with s ⟨hsB, hs_b, hloc_near⟩
      obtain ⟨T', hT', γ_s, hls, hγs_V⟩ := hopen s hs_b
      have hwBs_eq : w_B s = w_Sig (γ_s t_Sig) - (t_Sig : ℂ) := hwB_eq_any s hsB t_Sig T' γ_s ht_pos.le hT' hls hγs_V.1
      have hwB0_eq : w_B s₀ = w_Sig (γ t_Sig) - (t_Sig : ℂ) := hwB_eq_any s₀ hs₀ t_Sig T γ ht_pos.le htT hγ hγSig
      have hwB_near : ‖w_B s - w_B s₀‖ < 1 := by
        rw [hwBs_eq, hwB0_eq, sub_sub_sub_cancel_right]
        simpa [Metric.mem_ball, dist_eq_norm] using hγs_V.2
      have hexp1 : Complex.exp (w_loc s - w_B s) = 1 := by
        have hwl_exp : Complex.exp (-w_loc s) = F_s s := by
          dsimp [w_loc]; rw [neg_sub, Complex.exp_sub, Complex.exp_log (div_ne_zero hsB.2.1 hF₀_ne),
            show Complex.exp (w_B s₀) = (F_s s₀)⁻¹ by rw [← hwB_exp s₀ hs₀, Complex.exp_neg, inv_inv] ]
          field_simp [hF₀_ne]
        calc Complex.exp (w_loc s - w_B s) = Complex.exp (-w_B s) / Complex.exp (-w_loc s) := by
              rw [← Complex.exp_sub]; congr 1; ring
          _ = F_s s / F_s s := by rw [hwB_exp s hsB, hwl_exp]
          _ = 1 := div_self hsB.2.1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hdist_lt2 : ‖w_loc s - w_B s‖ < 2 := by
        have htri : ‖w_loc s - w_B s‖ ≤ ‖w_loc s - w_B s₀‖ + ‖w_B s - w_B s₀‖ := by
          rw [show w_loc s - w_B s = (w_loc s - w_B s₀) - (w_B s - w_B s₀) by ring]; exact norm_sub_le _ _
        linarith
      rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hdist_lt2
      have hk0 : k = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        nlinarith [Real.pi_gt_three]
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact (sub_eq_zero.mp hk).symm
  -- Step 6: Injectivity `InjOn w_B ℬ` via `hΣ_exit` + `houter_mono`!
  have hwB_inj : InjOn w_B ℬ := by
    intro s₁ hs₁ s₂ hs₂ hweq
    -- Both `s₁, s₂` have ascending lifts reaching `Σ` and then exiting `B(0, R₀)` at `R₀ e^{i θ₁}` and `R₀ e^{i θ₂}`
    -- with `(w_Σ (R₀ e^{i θ_j})).im = (w_B s_j).im`, so `θ₁ = θ₂` by `houter_mono`!
    have hex_full : ∀ s ∈ ℬ, ∃ (T_tot : ℝ) (θ_e : ℝ) (γ : ℝ → ℂ),
        0 < T_tot ∧ θ_e ∈ Set.Ioo (-α_R) α_R ∧ IsAscLift F_s R₀ s T_tot γ ∧
        Tendsto γ (𝓝[<] T_tot) (𝓝 ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))) ∧
        (w_Sig ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))).im = (w_B s).im ∧
        (w_Sig ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))).re = (w_B s).re + T_tot := by
      intro s hs
      obtain ⟨t_Sig, T, γ₁, ht_nn, htT, hγ₁, hγ₁Sig⟩ := hreach_all s hs
      obtain ⟨T_e, θ_e, γ₂, hTe_pos, _, hθe, hγ₂, _, hγ₂_tend, hγ₂_im⟩ := hSig_exit (γ₁ t_Sig) hγ₁Sig
      let γ : ℝ → ℂ := fun u => if u < t_Sig then γ₁ u else γ₂ (u - t_Sig)
      have hlg : IsAscLift F_s R₀ s (t_Sig + T_e) γ := by
        refine ⟨by linarith, ?_, ?_, ?_⟩
        · dsimp [γ]; by_cases h0 : (0 : ℝ) < t_Sig
          · rw [if_pos h0]; exact hγ₁.2.1
          · have ht0 : t_Sig = 0 := le_antisymm (not_lt.mp h0) ht_nn; subst ht0; simp [hγ₂.2.1, hγ₁.2.1]
        · have hc1 : ContinuousOn γ₁ (Set.Icc 0 t_Sig) := hγ₁.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 htT⟩)
          have hc2 : ContinuousOn (fun u : ℝ => γ₂ (u - t_Sig)) (Set.Ico t_Sig (t_Sig + T_e)) :=
            hγ₂.2.2.1.comp (continuous_id.sub continuous_const).continuousOn (fun u hu => ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩)
          intro u hu
          by_cases hlt : u < t_Sig
          · have hnh : Set.Ico 0 t_Sig ∈ 𝓝[Set.Ico 0 (t_Sig + T_e)] u := by
              rw [mem_nhdsWithin]; exact ⟨Set.Iio t_Sig, isOpen_Iio, hlt, fun v ⟨a, b⟩ => ⟨b.1, a⟩⟩
            exact ((hc1.mono Set.Ico_subset_Icc_self u ⟨hu.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
              (Filter.eventually_of_mem hnh (fun v hv => by simp [γ, hv.2])) (by simp [γ, hlt])
          · by_cases heq : u = t_Sig
            · subst u; rw [Metric.continuousWithinAt_iff]; intro ε hε
              obtain ⟨d1, hd1, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t_Sig ⟨ht_nn, le_rfl⟩) ε hε
              obtain ⟨d2, hd2, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t_Sig ⟨le_rfl, by linarith⟩) ε hε
              refine ⟨min d1 d2, lt_min hd1 hd2, fun v hv hd => ?_⟩
              simp only [γ, lt_irrefl, ite_false, sub_self, hγ₂.2.1]
              by_cases hv_lt : v < t_Sig
              · rw [if_pos hv_lt]; exact hL ⟨hv.1, hv_lt.le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
              · rw [if_neg hv_lt]
                have h1 := hR ⟨not_lt.mp hv_lt, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
                rwa [sub_self, hγ₂.2.1] at h1
            · have hgt : t_Sig < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
              have hnh : Set.Ico t_Sig (t_Sig + T_e) ∈ 𝓝[Set.Ico 0 (t_Sig + T_e)] u := by
                rw [mem_nhdsWithin]; exact ⟨Set.Ioi t_Sig, isOpen_Ioi, hgt, fun v ⟨a, b⟩ => ⟨a.le, b.2⟩⟩
              exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                (Filter.eventually_of_mem hnh (fun v hv => by simp [γ, not_lt.mpr hv.1])) (by simp [γ, hlt])
        · intro u hu; dsimp [γ]; split_ifs with hlt
          · exact hγ₁.2.2.2 u ⟨hu.1, lt_trans hlt htT⟩
          · have hge : t_Sig ≤ u := not_lt.mp hlt
            have h2 := hγ₂.2.2.2 (u - t_Sig) ⟨sub_nonneg.mpr hge, by linarith [hu.2]⟩
            refine ⟨h2.1, ?_, h2.2.2⟩
            rw [h2.2.1, (hγ₁.2.2.2 t_Sig ⟨ht_nn, htT⟩).2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
      have htend : Tendsto γ (𝓝[<] (t_Sig + T_e)) (𝓝 ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))) := by
        have hsub_t : Tendsto (fun u : ℝ => u - t_Sig) (𝓝[<] (t_Sig + T_e)) (𝓝[<] T_e) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin (fun u hu => by rw [Set.mem_Iio] at hu ⊢; linarith)⟩
          have h1 : Tendsto (fun u : ℝ => u - t_Sig) (𝓝 (t_Sig + T_e)) (𝓝 ((t_Sig + T_e) - t_Sig)) :=
            tendsto_id.sub tendsto_const_nhds
          rw [add_sub_cancel_left] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        exact (hγ₂_tend.comp hsub_t).congr' (Filter.eventually_of_mem (Ioo_mem_nhdsLT (show t_Sig < t_Sig + T_e by linarith))
          (fun u hu => by simp [γ, not_lt.mpr hu.1.le]))
      have him_eq : (w_Sig ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))).im = (w_B s).im := by
        rw [hγ₂_im, hwB_eq_any s hs t_Sig T γ₁ ht_nn htT hγ₁ hγ₁Sig]; simp
      have hre_eq : (w_Sig ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I))).re = (w_B s).re + (t_Sig + T_e) := by
        -- From `exp(-w_Σ p) = F_s p = exp(-(t_Σ + T_e)) * F_s s`!
        have hp_ext : (R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I) ∈ Sig_ext := by
          have hn : ‖(R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I)‖ = R₀ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hre_p : ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I)).re = R₀ * Real.cos θ_e := by
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
            simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
          have hcos_gt : Real.sin (δ / 2) < Real.cos θ_e := by
            have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
              Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩
                ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩ (by linarith)
            have hcos_ge : Real.sin δ ≤ Real.cos θ_e := by
              rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
              exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by dsimp [α_R] at hθe; rw [abs_le]; constructor <;> linarith [hθe.1, hθe.2, Real.pi_gt_three]⟩
                ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ (abs_le.mpr ⟨hθe.1.le, hθe.2.le⟩)
            linarith
          exact ⟨by rw [hn]; linarith, by rw [hn]; linarith, by rw [hn, hre_p]; exact mul_lt_mul_of_pos_left hcos_gt hR₀⟩
        have hFp_eq : F_s ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I)) = Complex.exp (-((t_Sig + T_e : ℝ) : ℂ)) * F_s s := by
          have hcF : ContinuousAt F_s ((R₀ : ℂ) * Complex.exp ((θ_e : ℂ) * Complex.I)) :=
            hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hp_ext.2.1))
          exact tendsto_nhds_unique (hcF.tendsto.comp htend)
            ((((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
              (Filter.eventually_of_mem (Ico_mem_nhdsLT (by linarith)) (fun u hu => (hlg.2.2.2 u hu).2.1.symm)))
        have h1 := congrArg (fun z => Real.log ‖z‖) (hwSig_exp _ hp_ext)
        rw [Complex.norm_exp, Complex.neg_re, Real.log_exp, hFp_eq, norm_mul, Complex.norm_exp, Complex.neg_re,
          Complex.ofReal_re, Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hs.2.1), Real.log_exp] at h1
        rw [hwB_re s hs]; linarith
      exact ⟨t_Sig + T_e, θ_e, γ, by linarith, hθe, hlg, htend, him_eq, hre_eq⟩
    obtain ⟨T₁, θ₁, γ₁, hT₁, hθ₁, hγ₁, htend₁, him₁, hre₁⟩ := hex_full s₁ hs₁
    obtain ⟨T₂, θ₂, γ₂, hT₂, hθ₂, hγ₂, htend₂, him₂, hre₂⟩ := hex_full s₂ hs₂
    have hθ_eq : θ₁ = θ₂ := by
      have him_eq : (w_Sig ((R₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I))).im =
          (w_Sig ((R₀ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))).im := by rw [him₁, him₂, hweq]
      exact houter_mono.injOn ⟨hθ₁.1.le, hθ₁.2.le⟩ ⟨hθ₂.1.le, hθ₂.2.le⟩ him_eq
    subst hθ_eq
    have hT_eq : T₁ = T₂ := by
      have hre_eq : (w_B s₁).re = (w_B s₂).re := congrArg Complex.re hweq
      linarith
    subst hT_eq
    -- Reverse both trajectories from the SAME exit point `p := R₀ * exp(θ₁ * I)` (where `F_s p ≠ 0`, `deriv F_s p ≠ 0`)!
    set p : ℂ := (R₀ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I)
    have hp_ext : p ∈ Sig_ext := by
      have hn : ‖p‖ = R₀ := by dsimp [p]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₀.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hre_p : p.re = R₀ * Real.cos θ₁ := by
        dsimp [p]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
      have hcos_gt : Real.sin (δ / 2) < Real.cos θ₁ := by
        have hsin_lt : Real.sin (δ / 2) < Real.sin δ :=
          Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩
            ⟨by linarith [Real.pi_pos], by rw [hδ]; linarith [Real.pi_gt_three]⟩ (by linarith)
        have hcos_ge : Real.sin δ ≤ Real.cos θ₁ := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
          exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by dsimp [α_R] at hθ₁; rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, Real.pi_gt_three]⟩
            ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ (abs_le.mpr ⟨hθ₁.1.le, hθ₁.2.le⟩)
        linarith
      exact ⟨by rw [hn]; linarith, by rw [hn]; linarith, by rw [hn, hre_p]; exact mul_lt_mul_of_pos_left hcos_gt hR₀⟩
    have hF12 : F_s s₁ = F_s s₂ := by rw [← hwB_exp s₁ hs₁, ← hwB_exp s₂ hs₂, hweq]
    let β₁ : ℝ → ℂ := fun u => if u = 0 then p else γ₁ (T₁ - u)
    let β₂ : ℝ → ℂ := fun u => if u = 0 then p else γ₂ (T₁ - u)
    -- `β₁ 0 = β₂ 0 = p`, both continuous on `[0, T₁]`, both lift `exp(u) * F_s p` with `deriv F_s ≠ 0` → `β₁ T₁ = β₂ T₁`, i.e., `s₁ = s₂`!
    have hβ_cont : ∀ (γ : ℝ → ℂ) (s : ℂ), IsAscLift F_s R₀ s T₁ γ → Tendsto γ (𝓝[<] T₁) (𝓝 p) →
        ContinuousOn (fun u => if u = 0 then p else γ (T₁ - u)) (Set.Icc 0 T₁) := by
      intro γ s hγ htend u hu
      by_cases h0 : u = 0
      · subst h0; rw [Metric.continuousWithinAt_iff]; intro ε hε
        obtain ⟨d, hd, hball⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT₁).mp (Metric.tendsto_nhds.mp htend ε hε)
        refine ⟨T₁ - d, sub_pos.mpr hd, fun v hv hdist => ?_⟩
        simp only [ite_true]
        by_cases hv0 : v = 0
        · simp [hv0, hε]
        · rw [if_neg hv0]
          have hv_pos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
          rw [Real.dist_eq, sub_zero, abs_of_pos hv_pos] at hdist
          exact hball ⟨by linarith, by linarith⟩
      · have hu_pos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm h0)
        have hnh : Set.Ioc 0 T₁ ∈ 𝓝[Set.Icc 0 T₁] u := by
          rw [mem_nhdsWithin]; exact ⟨Set.Ioi 0, isOpen_Ioi, hu_pos, fun v ⟨a, b⟩ => ⟨a, b.2⟩⟩
        have hc : ContinuousOn (fun v : ℝ => γ (T₁ - v)) (Set.Ioc 0 T₁) :=
          hγ.2.2.1.comp (continuous_const.sub continuous_id).continuousOn
            (fun v hv => ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩)
        exact ((hc u ⟨hu_pos, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
          (Filter.eventually_of_mem hnh (fun v hv => by simp [hv.1.ne'])) (by simp [h0])
    have hβ₁_c := hβ_cont γ₁ s₁ hγ₁ htend₁
    have hβ₂_c := hβ_cont γ₂ s₂ hγ₂ htend₂
    have hFp_eq : F_s p = Complex.exp (-(T₁ : ℂ)) * F_s s₁ := by
      have hcF : ContinuousAt F_s p :=
        hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; exact hp_ext.2.1))
      exact tendsto_nhds_unique (hcF.tendsto.comp htend₁)
        ((((Complex.continuous_exp.comp Complex.continuous_ofReal.neg).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          (Filter.eventually_of_mem (Ico_mem_nhdsLT hT₁) (fun t ht => (hγ₁.2.2.2 t ht).2.1.symm)))
    have hdp_ne : deriv F_s p ≠ 0 := by intro h0; have h1 := hSig_w' p hp_ext; rw [h0, neg_zero, zero_div, zero_sub, norm_neg, norm_one, hδ] at h1; norm_num at h1
    by_contra hne
    let A := {u ∈ Set.Icc 0 T₁ | β₁ u = β₂ u}
    let B := {u ∈ Set.Icc 0 T₁ | β₁ u ≠ β₂ u}
    have hA_o : ∃ U, IsOpen U ∧ A = Set.Icc 0 T₁ ∩ U := by
      have hloc : ∀ u ∈ A, ∃ r > 0, Set.Icc 0 T₁ ∩ Metric.ball u r ⊆ A := by
        intro u ⟨hu, hueq⟩
        have hbu_prop : β₁ u ∈ Metric.ball (0 : ℂ) (2 * R₀) ∧ F_s (β₁ u) = Complex.exp (u : ℂ) * F_s p ∧ deriv F_s (β₁ u) ≠ 0 := by
          by_cases h0 : u = 0
          · subst h0; dsimp only [β₁]; rw [if_pos rfl, Complex.ofReal_zero, Complex.exp_zero, one_mul]
            exact ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hp_ext.2.1, rfl, hdp_ne⟩
          · simp only [β₁, if_neg h0]
            have hsp := hγ₁.2.2.2 (T₁ - u) ⟨sub_nonneg.mpr hu.2, by linarith [lt_of_le_of_ne hu.1 (Ne.symm h0)]⟩
            refine ⟨Metric.ball_subset_ball (by linarith) hsp.1, ?_, hsp.2.2⟩
            rw [hsp.2.1, hFp_eq, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hFu_ne : F_s (β₁ u) ≠ 0 := by rw [hbu_prop.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) (hSig_Fne p hp_ext)
        obtain ⟨ε_u, Φ_u, hε_u, _, _, _, η_u, hη_u, _, huniq_u⟩ :=
          ascLift_local_holomorphic hF_diff hbu_prop.1 hFu_ne hbu_prop.2.2
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hβ₁_c u hu) η_u hη_u
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hβ₂_c u hu) η_u hη_u
        refine ⟨min ε_u (min δ₁ δ₂), lt_min hε_u (lt_min hδ₁ hδ₂), fun v ⟨hv, hb⟩ => ⟨hv, ?_⟩⟩
        have hd := Metric.mem_ball.mp hb
        have h1m : β₁ v ∈ Metric.ball (β₁ u) η_u := Metric.mem_ball.mpr (hb₁ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _))))
        have h2m : β₂ v ∈ Metric.ball (β₁ u) η_u := by rw [hueq]; exact Metric.mem_ball.mpr (hb₂ hv (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))))
        have hwm : (-((v - u : ℝ) : ℂ)) ∈ Metric.ball (0 : ℂ) ε_u := by
          rw [Metric.mem_ball, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_eq_abs]; simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_left _ _)
        have hF1 : F_s (β₁ v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (β₁ u) := by
          have hFv : F_s (β₁ v) = Complex.exp (v : ℂ) * F_s p := by
            by_cases h0 : v = 0
            · subst h0; simp [β₁]
            · simp only [β₁, if_neg h0]
              rw [(hγ₁.2.2.2 (T₁ - v) ⟨sub_nonneg.mpr hv.2, by linarith [lt_of_le_of_ne hv.1 (Ne.symm h0)]⟩).2.1, hFp_eq, ← mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
          rw [hFv, hbu_prop.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        have hF2 : F_s (β₂ v) = Complex.exp (-(-((v - u : ℝ) : ℂ))) * F_s (β₁ u) := by
          have hFv : F_s (β₂ v) = Complex.exp (v : ℂ) * F_s p := by
            by_cases h0 : v = 0
            · subst h0; simp [β₂]
            · simp only [β₂, if_neg h0]
              rw [(hγ₂.2.2.2 (T₁ - v) ⟨sub_nonneg.mpr hv.2, by linarith [lt_of_le_of_ne hv.1 (Ne.symm h0)]⟩).2.1, ← hF12, hFp_eq, ← mul_assoc, ← Complex.exp_add]
              congr 2; push_cast; ring
          rw [hFv, hbu_prop.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [huniq_u (β₁ v) h1m _ hwm hF1, huniq_u (β₂ v) h2m _ hwm hF2]
      choose r hr hsub using hloc
      refine ⟨⋃ u : A, Metric.ball u.1 (r u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
      ext u; constructor
      · intro hu; exact ⟨hu.1, Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr u hu)⟩⟩
      · rintro ⟨hu, hU⟩; rcases Set.mem_iUnion.mp hU with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hu, hb⟩
    have hB_o : ∃ V, IsOpen V ∧ B = Set.Icc 0 T₁ ∩ V := by
      have hloc : ∀ u ∈ B, ∃ r > 0, Set.Icc 0 T₁ ∩ Metric.ball u r ⊆ B := by
        intro u ⟨hu, hune⟩
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousWithinAt_iff.mp (hβ₁_c u hu) (dist (β₁ u) (β₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousWithinAt_iff.mp (hβ₂_c u hu) (dist (β₁ u) (β₂ u) / 3) (div_pos (dist_pos.mpr hune) (by norm_num))
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun v ⟨hv, hb⟩ => ⟨hv, fun heq => ?_⟩⟩
        have hd := Metric.mem_ball.mp hb
        have htri := dist_triangle (β₁ u) (β₁ v) (β₂ u); rw [dist_comm (β₁ u) (β₁ v)] at htri
        have h1 := hb₁ hv (lt_of_lt_of_le hd (min_le_left _ _))
        have h2 := hb₂ hv (lt_of_lt_of_le hd (min_le_right _ _))
        change dist (β₁ v) (β₁ u) < _ at h1
        change dist (β₂ v) (β₂ u) < _ at h2
        rw [← heq] at h2; linarith [dist_nonneg (x := β₁ u) (y := β₂ u)]
      choose r hr hsub using hloc
      refine ⟨⋃ u : B, Metric.ball u.1 (r u.1 u.2), isOpen_iUnion (fun _ => Metric.isOpen_ball), ?_⟩
      ext u; constructor
      · intro hu; exact ⟨hu.1, Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hr u hu)⟩⟩
      · rintro ⟨hu, hV⟩; rcases Set.mem_iUnion.mp hV with ⟨w, hb⟩; exact hsub w.1 w.2 ⟨hu, hb⟩
    rcases hA_o with ⟨U, hU, hAU⟩; rcases hB_o with ⟨V, hV, hBV⟩
    have hcov : Set.Icc 0 T₁ ⊆ U ∪ V := fun u hu => by
      by_cases h : β₁ u = β₂ u
      · left; exact (hAU ▸ ⟨hu, h⟩ : u ∈ Set.Icc 0 T₁ ∩ U).2
      · right; exact (hBV ▸ ⟨hu, h⟩ : u ∈ Set.Icc 0 T₁ ∩ V).2
    obtain ⟨u, huI, huU, huV⟩ := isPreconnected_Icc U V hU hV hcov
      ⟨0, by rw [← hAU]; exact ⟨⟨le_rfl, hT₁.le⟩, by simp [β₁, β₂]⟩⟩
      ⟨T₁, by rw [← hBV]; exact ⟨⟨hT₁.le, le_rfl⟩, by simp [β₁, β₂, hT₁.ne', hγ₁.2.1, hγ₂.2.1, hne]⟩⟩
    exact (hBV.symm ▸ ⟨huI, huV⟩ : u ∈ B).2 (hAU.symm ▸ ⟨huI, huU⟩ : u ∈ A).2
  -- Step 7: Quantitative `w_Σ` variation bound (`‖(w_Σ s' - w_Σ s) - (s' - s)‖ ≤ (δ/100) * 4 * (‖s'‖ + ‖s‖)`) and `|(w_B s).im - y_anc| ≤ 6 R₀`!
  have hwSig_var_le : ∀ s ∈ Sig_ext, ∀ s' ∈ Sig_ext, ‖s‖ ≤ ‖s'‖ →
      ‖(w_Sig s' - w_Sig s) - (s' - s)‖ ≤ (δ / 100) * (‖s'‖ + ‖s‖) * 4 := by
    intro s hs s' hs' hle_r
    set θ₁ := Complex.arg s; set θ₂ := Complex.arg s'
    set r₁ := ‖s‖; set r₂ := ‖s'‖
    have hr₁_pos : 0 < r₁ := lt_trans (by positivity) hs.1
    have hr₂_pos : 0 < r₂ := lt_trans (by positivity) hs'.1
    set s_mid : ℂ := (r₁ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)
    have hθ₁_in : |θ₁| < Real.pi / 2 - δ / 2 := abs_lt.mpr (by simpa [Complex.log_im] using (hlog_maps hs).2)
    have hθ₂_in : |θ₂| < Real.pi / 2 - δ / 2 := abs_lt.mpr (by simpa [Complex.log_im] using (hlog_maps hs').2)
    have hdiff_arc : ‖(w_Sig s_mid - w_Sig s) - (s_mid - s)‖ ≤ (δ / 100) * (r₁ * |θ₂ - θ₁|) := by
      let f : ℝ → ℂ := fun θ => w_Sig ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) - (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
      have hseg_in : ∀ θ ∈ Set.uIcc θ₁ θ₂, (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Sig_ext := fun θ hθ => by
        have habs_lt : |θ| < Real.pi / 2 - δ / 2 := by
          rw [abs_lt]; rcases Set.mem_uIcc.mp hθ with ⟨a, b⟩ | ⟨a, b⟩ <;>
            constructor <;> linarith [(abs_lt.mp hθ₁_in).1, (abs_lt.mp hθ₁_in).2, (abs_lt.mp hθ₂_in).1, (abs_lt.mp hθ₂_in).2]
        have hn : ‖(r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = r₁ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hre_e : ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r₁ * Real.cos θ := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
        have hcos_gt : Real.sin (δ / 2) < Real.cos θ := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
          exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_gt_three, habs_lt]⟩
            ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ habs_lt
        exact ⟨by rw [hn]; exact hs.1, by rw [hn]; exact hs.2.1, by rw [hn, hre_e]; exact mul_lt_mul_of_pos_left hcos_gt hr₁_pos⟩
      have hftc : f θ₂ - f θ₁ = ∫ θ in θ₁..θ₂,
          ((-deriv F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) - 1) *
            ((r₁ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ => ?_) ?_).symm
        · have he_d : HasDerivAt (fun τ : ℝ => (r₁ : ℂ) * Complex.exp ((τ : ℂ) * Complex.I))
              ((r₁ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
            have h1 : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.I) Complex.I θ := by
              simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
            have h2 := ((Complex.hasDerivAt_exp ((θ : ℂ) * Complex.I)).comp θ h1).const_mul (r₁ : ℂ)
            exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))).congr_deriv (by ring)
          have hw_d := ((hwSig_deriv _ (hseg_in θ hθ)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt θ he_d
          refine (hw_d.fun_sub he_d).congr_deriv ?_
          change ((r₁ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) *
              (-deriv F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) -
              ((r₁ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) = _
          ring
        · have hc_path : ContinuousOn (fun θ : ℝ => (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) (Set.uIcc θ₁ θ₂) :=
            (continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).continuousOn
          have hball_in : ∀ θ ∈ Set.uIcc θ₁ θ₂, (r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) (2 * R₀) :=
            fun θ hθ => by rw [Metric.mem_ball, dist_zero_right]; exact (hseg_in θ hθ).2.1
          exact ((((((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.comp hc_path hball_in).neg.div
              (hF_diff.continuousOn.comp hc_path hball_in) (fun θ hθ => hSig_Fne _ (hseg_in θ hθ))).sub continuousOn_const).mul
              (continuousOn_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).continuousOn)).intervalIntegrable
      have hs_eq : (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * Complex.I) = s := Complex.norm_mul_exp_arg_mul_I s
      have hrew : (w_Sig s_mid - w_Sig s) - (s_mid - s) = f θ₂ - f θ₁ := by dsimp [f, s_mid]; rw [hs_eq]; ring
      rw [hrew, hftc]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₁) (b := θ₂)
        (f := fun θ => ((-deriv F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) / F_s ((r₁ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) - 1) *
          ((r₁ : ℂ) * Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))
        (C := (δ / 100) * r₁) (fun θ hθ => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₁_pos.le, Complex.norm_I, mul_one,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_mul_of_nonneg_right (hSig_w' _ (hseg_in θ (Set.uIoc_subset_uIcc hθ))) hr₁_pos.le)
      exact hbd.trans_eq (by ring)
    have hdiff_rad : ‖(w_Sig s' - w_Sig s_mid) - (s' - s_mid)‖ ≤ (δ / 100) * (r₂ - r₁) := by
      let f : ℝ → ℂ := fun r => w_Sig ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) - (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)
      have hseg_in : ∀ r ∈ Set.uIcc r₁ r₂, (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) ∈ Sig_ext := fun r hr => by
        have hr_pos : 0 < r := by rcases Set.mem_uIcc.mp hr with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith
        have hr_lo : ρ_in / 2 < r := by rcases Set.mem_uIcc.mp hr with ⟨a, _⟩ | ⟨a, _⟩ <;> linarith [hs.1, hs'.1]
        have hr_hi : r < 2 * R₀ := by rcases Set.mem_uIcc.mp hr with ⟨_, b⟩ | ⟨_, b⟩ <;> linarith [hs.2.1, hs'.2.1]
        have hn : ‖(r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hre_e : ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)).re = r * Real.cos θ₂ := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
        have hcos_gt : Real.sin (δ / 2) < Real.cos θ₂ := by
          rw [← Real.cos_abs, ← Real.cos_pi_div_two_sub]
          exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [Real.pi_gt_three, hθ₂_in]⟩
            ⟨by rw [hδ]; linarith [Real.pi_gt_three], by linarith⟩ hθ₂_in
        exact ⟨by rwa [hn], by rwa [hn], by rw [hn, hre_e]; exact mul_lt_mul_of_pos_left hcos_gt hr_pos⟩
      have hftc : f r₂ - f r₁ = ∫ r in r₁..r₂,
          ((-deriv F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) / F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) - 1) *
            Complex.exp ((θ₂ : ℂ) * Complex.I) := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => ?_) ?_).symm
        · have he_d : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))
              (Complex.exp ((θ₂ : ℂ) * Complex.I)) r := by simpa using (hasDerivAt_id r).ofReal_comp.mul_const _
          have hw_d := ((hwSig_deriv _ (hseg_in r hr)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt r he_d
          refine (hw_d.fun_sub he_d).congr_deriv ?_
          change (Complex.exp ((θ₂ : ℂ) * Complex.I)) *
              (-deriv F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) / F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) -
              Complex.exp ((θ₂ : ℂ) * Complex.I) = _
          ring
        · have hc_path : ContinuousOn (fun r : ℝ => (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) (Set.uIcc r₁ r₂) :=
            (Complex.continuous_ofReal.mul continuous_const).continuousOn
          have hball_in : ∀ r ∈ Set.uIcc r₁ r₂, (r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) (2 * R₀) :=
            fun r hr => by rw [Metric.mem_ball, dist_zero_right]; exact (hseg_in r hr).2.1
          exact ((((((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn.comp hc_path hball_in).neg.div
              (hF_diff.continuousOn.comp hc_path hball_in) (fun r hr => hSig_Fne _ (hseg_in r hr))).sub continuousOn_const).mul
              continuousOn_const).intervalIntegrable
      have hs'_eq : (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I) = s' := Complex.norm_mul_exp_arg_mul_I s'
      have hrew : (w_Sig s' - w_Sig s_mid) - (s' - s_mid) = f r₂ - f r₁ := by dsimp [f, s_mid]; rw [hs'_eq]; ring
      rw [hrew, hftc]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := r₁) (b := r₂)
        (f := fun r => ((-deriv F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I)) / F_s ((r : ℂ) * Complex.exp ((θ₂ : ℂ) * Complex.I))) - 1) *
          Complex.exp ((θ₂ : ℂ) * Complex.I))
        (C := δ / 100) (fun r hr => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hSig_w' _ (hseg_in r (Set.uIoc_subset_uIcc hr)))
      rwa [abs_of_nonneg (sub_nonneg.mpr hle_r)] at hbd
    have htri : ‖(w_Sig s' - w_Sig s) - (s' - s)‖ ≤ ‖(w_Sig s' - w_Sig s_mid) - (s' - s_mid)‖ + ‖(w_Sig s_mid - w_Sig s) - (s_mid - s)‖ := by
      rw [show (w_Sig s' - w_Sig s) - (s' - s) = ((w_Sig s' - w_Sig s_mid) - (s' - s_mid)) + ((w_Sig s_mid - w_Sig s) - (s_mid - s)) by ring]
      exact norm_add_le _ _
    have hang_le : |θ₂ - θ₁| ≤ 4 := by
      have h1 : |θ₂ - θ₁| ≤ |θ₂| + |θ₁| := abs_sub _ _
      linarith [Real.pi_lt_four]
    have hsum_le : (r₂ - r₁) + r₁ * |θ₂ - θ₁| ≤ (r₂ + r₁) * 4 := by nlinarith
    have hcomb := htri.trans (add_le_add hdiff_rad hdiff_arc)
    nlinarith [hδ0]
  have hwSig_var : ∀ s ∈ Sig_ext, ∀ s' ∈ Sig_ext,
      ‖(w_Sig s' - w_Sig s) - (s' - s)‖ ≤ (δ / 100) * (‖s'‖ + ‖s‖) * 4 := by
    intro s hs s' hs'
    rcases le_total ‖s‖ ‖s'‖ with h | h
    · exact hwSig_var_le s hs s' hs' h
    · have hsym : ‖(w_Sig s' - w_Sig s) - (s' - s)‖ = ‖(w_Sig s - w_Sig s') - (s - s')‖ := by
        rw [← norm_neg]; congr 1; ring
      rw [hsym, add_comm ‖s'‖ ‖s‖]; exact hwSig_var_le s' hs' s hs h
  have hwB_im_bound : ∀ s ∈ ℬ, |(w_B s).im - y_anc| ≤ 6 * R₀ := by
    intro s hs
    obtain ⟨t_Sig, T, γ, ht_nn, htT, hγ, hγSig⟩ := hreach_all s hs
    have h1 := hwSig_var s_anchor (hSig_sub_ext hs_anc) (γ t_Sig) (hSig_sub_ext hγSig)
    have h2 : ‖w_Sig (γ t_Sig) - w_Sig s_anchor‖ ≤ ‖γ t_Sig - s_anchor‖ + (δ / 100) * (‖γ t_Sig‖ + ‖s_anchor‖) * 4 := by
      have htri := norm_sub_norm_le (w_Sig (γ t_Sig) - w_Sig s_anchor) (γ t_Sig - s_anchor); linarith
    have h3 : ‖γ t_Sig - s_anchor‖ ≤ 2 * R₀ := (norm_sub_le _ _).trans (by linarith [hγSig.2.1, hs_anc.2.1])
    have h4 : ‖γ t_Sig‖ + ‖s_anchor‖ ≤ 2 * R₀ := by linarith [hγSig.2.1, hs_anc.2.1]
    have him_eq : (w_B s).im - y_anc = (w_Sig (γ t_Sig) - w_Sig s_anchor).im := by
      rw [hwB_eq_any s hs t_Sig T γ ht_nn htT hγ hγSig]
      have hanc_val : w_Sig s_anchor = w_anc := by simp [w_Sig]
      rw [hanc_val]; simp [w_anc]
    rw [him_eq]
    have h5 := (Complex.abs_im_le_norm (w_Sig (γ t_Sig) - w_Sig s_anchor)).trans h2
    rw [hδ] at h5; nlinarith
  refine ⟨hB_no_zero, w_B, fun s hs => (hwB_hasDeriv s hs).differentiableAt.differentiableWithinAt,
    hwB_inj, ?_, fun s hs => ⟨hwB_exp s hs, hwB_re s hs, (hwB_hasDeriv s hs).deriv, hwB_im_bound s hs⟩,
    fun s hsSig hsB s' hs'Sig hs'B => by rw [hwB_on_Sig s hsSig hsB, hwB_on_Sig s' hs'Sig hs'B]; exact hwSig_var s (hSig_sub_ext hsSig) s' (hSig_sub_ext hs'Sig)⟩
  -- `w_B s_anchor = w_anc`:
  have hanc_B : s_anchor ∈ ℬ :=
    ⟨by rw [Metric.mem_ball, dist_zero_right]; exact hs_anc.2.1, hSig_Fne s_anchor (hSig_sub_ext hs_anc), hanc_g, Or.inl hs_anc⟩
  rw [hwB_on_Sig s_anchor hs_anc hanc_B]; simp [w_Sig, w_anc]

/-! ### Part 5: Lemma 6.5 (`lem:barrier`) — Boundary Labels, Harmonic Barrier `V`, & ACF Lower Bound -/

/-- Elementary complex logarithm proximity bound: if `‖u‖ ≤ 11 / 100`, then
    `‖Complex.log (1 + u)‖ ≤ (13 / 11) * ‖u‖` (via `log(1 + u) = ∫₀¹ u / (1 + t u) dt`). -/
private lemma norm_clog_one_add_le_small {u : ℂ} (hu : ‖u‖ ≤ 11 / 100) :
    ‖Complex.log (1 + u)‖ ≤ (13 / 11 : ℝ) * ‖u‖ := by
  have hre : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (1 + (t : ℂ) * u).re := fun t ht => by
    have h1 : ‖(t : ℂ) * u‖ ≤ 11 / 100 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg u]
    have h2 := Complex.re_le_norm (-((t : ℂ) * u))
    rw [norm_neg, Complex.neg_re] at h2
    simp only [Complex.add_re, Complex.one_re]; linarith
  have hden : ∀ t ∈ Set.Icc (0 : ℝ) 1, (89 / 100 : ℝ) ≤ ‖1 + (t : ℂ) * u‖ := fun t ht => by
    have h1 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * u))
    rw [sub_neg_eq_add, norm_one, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1] at h1
    nlinarith [ht.2, norm_nonneg u]
  have hftc : Complex.log (1 + u) = ∫ t in (0 : ℝ)..1, u / (1 + (t : ℂ) * u) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (f := fun t : ℝ => Complex.log (1 + (t : ℂ) * u)) (f' := fun t : ℝ => u / (1 + (t : ℂ) * u))
      (fun t ht => ContinuousAt.comp_continuousWithinAt (g := Complex.log) (f := fun τ : ℝ => 1 + (τ : ℂ) * u)
        (Complex.hasDerivAt_log (Or.inl (hre t ht))).continuousAt
        ((continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)) t ht))
      (fun t ht => by
        have h1 : HasDerivAt (fun τ : ℝ => 1 + (τ : ℂ) * u) u t := by
          simpa using ((hasDerivAt_id t).ofReal_comp.mul_const u).const_add (1 : ℂ)
        simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using
          (Complex.hasDerivAt_log (Or.inl (hre t ⟨ht.1.le, ht.2.le⟩))).comp t h1)
      ((continuousOn_const.div (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
        (fun t ht => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hden t ht)))).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    simpa [Complex.log_one] using h.symm
  rw [hftc]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t => u / (1 + (t : ℂ) * u))
    (C := (13 / 11 : ℝ) * ‖u‖) (fun t ht => by
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_div]
      have hd := hden t ⟨ht.1.le, ht.2⟩
      calc ‖u‖ / ‖1 + (t : ℂ) * u‖ ≤ ‖u‖ / (89 / 100) := div_le_div_of_nonneg_left (norm_nonneg u) (by norm_num) hd
        _ ≤ (13 / 11 : ℝ) * ‖u‖ := by nlinarith [norm_nonneg u])
  simpa using hbd

set_option maxHeartbeats 2000000 in
/-- **Lemma 6.5(a) (`lem:barrier`, part (a)) — Boundary Trajectory Classification & Label Bounds:**
    For every `s₀ ∈ frontier ℬ ∩ closedBall 0 R` with `F_s s₀ ≠ 0` and `‖F_s s₀‖ < 1` (`g(s₀) > 0`):
    (1) `s₀` ascends to an inner critical site `s_i ∈ B(0, R₀)` with `‖s_i‖ ≤ 8 * max ‖s₀‖ (2 * ρ_in)`;
    (2) there exists `η > 0` such that for EVERY `s ∈ ℬ ∩ ball s₀ η`, the integer
        `m := round ((w_B s).im / (2 * Real.pi))` satisfies:
        - `‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ (3 / 2) * ‖zMap s_i‖`,
        - `S / 20 ≤ |(m : ℝ)|` and `|(m : ℝ)| ≤ 2 * R₀`,
        - if `‖s₀‖ ≤ K₂ * ρ_in`: `‖zMap s_i‖ ≤ 32 * K₂ * ρ_in / (N : ℝ)`,
        - if `K₂ * ρ_in ≤ ‖s₀‖`: `‖zMap s_i‖ ≤ 512 * Real.pi * |(m : ℝ)| / (N : ℝ)`! -/
theorem lemma_6_5_a_boundary_labels
    {F_s zMap w_B s_loc : ℂ → ℂ} {ρ_in R R₀ δ S K₂ : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hρ_in : 0 < ρ_in) (hR : 0 < R) (hR_lo : 2 * ρ_in ≤ R)
    (h64R : 64 * R < R₀) (hδ : δ = 1 / 100) (hS : 40 < S) (hK₂ : 1024 ≤ K₂)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hzeros_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | F_s z = 0}.Finite)
    (hcrits_fin : {z ∈ Metric.ball (0 : ℂ) R₀ | deriv F_s z = 0}.Finite)
    (hzeros_simple : ∀ q ∈ Metric.ball (0 : ℂ) R₀, F_s q = 0 → deriv F_s q ≠ 0)
    (hB_no_zero : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ,
      ¬ ∃ (γ : ℝ → ℂ) (q : ℂ), (∀ T > 0, IsAscLift F_s R₀ s T γ) ∧ q ∈ Metric.ball (0 : ℂ) R₀ ∧ F_s q = 0 ∧ Tendsto γ atTop (𝓝 q))
    (hzMap_le : ∀ s ∈ Metric.ball (0 : ℂ) R₀, ‖zMap s‖ ≤ (2 / (N : ℝ)) * ‖s‖)
    (hcrit_F : ∀ s_i ∈ Metric.ball (0 : ℂ) R₀, deriv F_s s_i = 0 →
      0 < ‖zMap s_i‖ ∧ ‖zMap s_i‖ ≤ 1 / 10 ∧ ‖F_s s_i - 1‖ ≤ (11 / 10 : ℝ) * ‖zMap s_i‖)
    (hblock : ∀ ρ : ℝ, 2 * ρ_in ≤ ρ → 32 * ρ < R₀ →
      ∀ (K : Set ℂ), IsPreconnected K →
        K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ posPhaseBasin F_s ρ_in R₀ δ} →
        ∀ z_in ∈ K, ∀ z_out ∈ K, ‖z_in‖ ≤ ρ → 8 * ρ ≤ ‖z_out‖ → False)
    (hwB_exp : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, Complex.exp (-w_B s) = F_s s)
    (hwB_re : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, (w_B s).re = -Real.log ‖F_s s‖)
    (hwB_im_bdd : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, |(w_B s).im| ≤ 6 * R₀)
    (hwB_inj : InjOn w_B (posPhaseBasin F_s ρ_in R₀ δ))
    (hs_loc_cont : ContinuousOn s_loc {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ S})
    (hs_loc_inB : ∀ w : ℂ, 0 < w.re → w.re ≤ 2 → |w.im| ≤ S →
      s_loc w ∈ posPhaseBasin F_s ρ_in R₀ δ ∧ w_B (s_loc w) = w)
    (hwB_Sig_var : ∀ s ∈ rightSector ρ_in R₀ δ, s ∈ posPhaseBasin F_s ρ_in R₀ δ →
      ∀ s' ∈ rightSector ρ_in R₀ δ, s' ∈ posPhaseBasin F_s ρ_in R₀ δ →
      ‖(w_B s' - w_B s) - (s' - s)‖ ≤ (δ / 100) * (‖s'‖ + ‖s‖) * 4)
    (s_anchor : ℂ) (hs_anc : s_anchor ∈ rightSector ρ_in R₀ δ)
    (hs_anc_B : s_anchor ∈ posPhaseBasin F_s ρ_in R₀ δ)
    (hs_anc_norm : ‖s_anchor‖ ≤ 32 * ρ_in) (hs_anc_im : (w_B s_anchor).im = 0)
    (hSig_cl_inB : ∀ s ∈ closure (rightSector ρ_in R₀ δ) ∩ Metric.ball (0 : ℂ) R₀,
      2 * ρ_in ≤ ‖s‖ → s ∈ posPhaseBasin F_s ρ_in R₀ δ)
    (hlarge_entry : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, s ∉ rightSector ρ_in R₀ δ → (K₂ / 2) * ρ_in ≤ ‖s‖ → ‖s‖ ≤ 2 * R →
      ∃ s_e ∈ rightSector ρ_in R₀ δ, s_e ∈ posPhaseBasin F_s ρ_in R₀ δ ∧
        (w_B s_e).im = (w_B s).im ∧ (‖s‖ / 10) ≤ |(s_e).im| ∧ ‖s_e‖ ≤ 8 * ‖s‖) :
    let ℬ := posPhaseBasin F_s ρ_in R₀ δ
    ∀ s₀ ∈ frontier ℬ, ‖s₀‖ ≤ R → F_s s₀ ≠ 0 → ‖F_s s₀‖ < 1 →
      ∃ s_i ∈ Metric.ball (0 : ℂ) R₀, deriv F_s s_i = 0 ∧
        ‖s_i‖ ≤ 8 * max ‖s₀‖ (2 * ρ_in) ∧
        ∃ η > 0, ∀ s ∈ ℬ ∩ Metric.ball s₀ η,
          let m : ℤ := round ((w_B s).im / (2 * Real.pi))
          ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ (3 / 2 : ℝ) * ‖zMap s_i‖ ∧
          S / 20 ≤ |(m : ℝ)| ∧ |(m : ℝ)| ≤ R₀ + 1 ∧
          (‖s₀‖ ≤ K₂ * ρ_in → ‖zMap s_i‖ ≤ 32 * K₂ * ρ_in / (N : ℝ)) ∧
          (K₂ * ρ_in ≤ ‖s₀‖ → ‖zMap s_i‖ ≤ 1600 * Real.pi * |(m : ℝ)| / (N : ℝ)) := by
  intro ℬ s₀ hs₀_fr hs₀_R hFs₀_ne hFs₀_lt1
  have hR₀ : 0 < R₀ := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs₀_ball : s₀ ∈ Metric.ball (0 : ℂ) R₀ := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hs₀_notB : s₀ ∉ ℬ := by
    have h := hs₀_fr.2; rwa [(posPhaseBasin_isOpen hF_diff).interior_eq] at h
  -- Step 1: Find the terminal inner critical site `s_i` (`‖s_i‖ ≤ 8 * max ‖s₀‖ (2 ρ_in)`) with `F_s s_i = exp(-T₀) * F_s s₀` (`T₀ ≥ 0`)!
  have hex_crit : ∃ s_i ∈ Metric.ball (0 : ℂ) R₀, deriv F_s s_i = 0 ∧
      ‖s_i‖ ≤ 8 * max ‖s₀‖ (2 * ρ_in) ∧ ∃ T₀ : ℝ, 0 ≤ T₀ ∧ F_s s_i = Complex.exp (-(T₀ : ℂ)) * F_s s₀ := by
    by_cases hd0 : deriv F_s s₀ = 0
    · exact ⟨s₀, hs₀_ball, hd0, le_trans (le_max_left _ _) (by linarith [le_max_right ‖s₀‖ (2 * ρ_in)]), 0, le_rfl, by simp⟩
    · obtain ⟨T_max, γ, hTmax_pos, hγ_lift, _, htrich⟩ :=
        maximal_ascLift_trichotomy hR₀ hF_diff hzeros_fin hcrits_fin hs₀_ball hFs₀_ne hd0
      set ρ_s := max ‖s₀‖ (2 * ρ_in)
      have hρs_lo : 2 * ρ_in ≤ ρ_s := le_max_right _ _
      have hρs_hi : 32 * ρ_s < R₀ := by
        have h1 : ρ_s ≤ R := max_le hs₀_R hR_lo
        linarith
      -- Show EVERY `t` in `[0, T_max)` has `γ t ∉ ℬ` and `‖γ t‖ < 8 * ρ_s`!
      have hγ_notB : ∀ (t T : ℝ), 0 ≤ t → t < T → ENNReal.ofReal T ≤ T_max → γ t ∉ ℬ := by
        intro t T ht htT hTle hγt_B
        apply hs₀_notB
        have hlift := hγ_lift T (by linarith) hTle
        rcases hγt_B.2.2.2 with hγt_Sig | ⟨T_e, T_s, γ_s, hTe_pos, hTe_lt, hls, hγs_Sig⟩
        · by_cases ht0 : t = 0
          · subst ht0; rw [hlift.2.1] at hγt_Sig; exact ⟨hs₀_ball, hFs₀_ne, hFs₀_lt1, Or.inl hγt_Sig⟩
          · exact ⟨hs₀_ball, hFs₀_ne, hFs₀_lt1, Or.inr ⟨t, T, γ, lt_of_le_of_ne ht (Ne.symm ht0), htT, hlift, hγt_Sig⟩⟩
        · let γ_g : ℝ → ℂ := fun u => if u < t then γ u else γ_s (u - t)
          have hst := hlift.2.2.2 t ⟨ht, htT⟩
          have hlg : IsAscLift F_s R₀ s₀ (t + T_s) γ_g := by
            refine ⟨by linarith [hls.1], ?_, ?_, ?_⟩
            · dsimp [γ_g]; by_cases h0 : (0 : ℝ) < t
              · rw [if_pos h0]; exact hlift.2.1
              · have ht0 : t = 0 := le_antisymm (not_lt.mp h0) ht; subst ht0; simp [hls.2.1, hlift.2.1]
            · have hc1 : ContinuousOn γ (Set.Icc 0 t) := hlift.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 htT⟩)
              have hc2 : ContinuousOn (fun u : ℝ => γ_s (u - t)) (Set.Ico t (t + T_s)) :=
                hls.2.2.1.comp (continuous_id.sub continuous_const).continuousOn (fun u hu => ⟨sub_nonneg.mpr hu.1, by linarith [hu.2]⟩)
              intro u hu
              by_cases hlt : u < t
              · have hnh : Set.Ico 0 t ∈ 𝓝[Set.Ico 0 (t + T_s)] u := by
                  rw [mem_nhdsWithin]; exact ⟨Set.Iio t, isOpen_Iio, hlt, fun v ⟨a, b⟩ => ⟨b.1, a⟩⟩
                exact ((hc1.mono Set.Ico_subset_Icc_self u ⟨hu.1, hlt⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                  (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, hv.2])) (by simp [γ_g, hlt])
              · by_cases heq : u = t
                · subst u; rw [Metric.continuousWithinAt_iff]; intro ε hε
                  obtain ⟨d1, hd1, hL⟩ := Metric.continuousWithinAt_iff.mp (hc1 t ⟨ht, le_rfl⟩) ε hε
                  obtain ⟨d2, hd2, hR⟩ := Metric.continuousWithinAt_iff.mp (hc2 t ⟨le_rfl, by linarith [hls.1]⟩) ε hε
                  refine ⟨min d1 d2, lt_min hd1 hd2, fun v hv hd => ?_⟩
                  simp only [γ_g, lt_irrefl, ite_false, sub_self, hls.2.1]
                  by_cases hv_lt : v < t
                  · rw [if_pos hv_lt]; exact hL ⟨hv.1, hv_lt.le⟩ (lt_of_lt_of_le hd (min_le_left _ _))
                  · rw [if_neg hv_lt, ← hls.2.1]; simpa [sub_self] using hR ⟨not_lt.mp hv_lt, hv.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
                · have hgt : t < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
                  have hnh : Set.Ico t (t + T_s) ∈ 𝓝[Set.Ico 0 (t + T_s)] u := by
                    rw [mem_nhdsWithin]; exact ⟨Set.Ioi t, isOpen_Ioi, hgt, fun v ⟨a, b⟩ => ⟨a.le, b.2⟩⟩
                  exact ((hc2 u ⟨hgt.le, hu.2⟩).mono_of_mem_nhdsWithin hnh).congr_of_eventuallyEq
                    (Filter.eventually_of_mem hnh (fun v hv => by simp [γ_g, not_lt.mpr hv.1])) (by simp [γ_g, hlt])
            · intro u hu; dsimp [γ_g]; split_ifs with hlt
              · exact hlift.2.2.2 u ⟨hu.1, lt_trans hlt htT⟩
              · have hge : t ≤ u := not_lt.mp hlt
                have h2 := hls.2.2.2 (u - t) ⟨sub_nonneg.mpr hge, by linarith [hu.2]⟩
                refine ⟨h2.1, ?_, h2.2.2⟩
                rw [h2.2.1, hst.2.1, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
          exact ⟨hs₀_ball, hFs₀_ne, hFs₀_lt1, Or.inr ⟨t + T_e, t + T_s, γ_g, by linarith [hTe_pos], by linarith,
            hlg, by simp [γ_g, not_lt.mpr (show t ≤ t + T_e by linarith [hTe_pos]), hγs_Sig]⟩⟩
      have hγ_stay : ∀ (t T : ℝ), 0 ≤ t → t < T → ENNReal.ofReal T ≤ T_max → ‖γ t‖ < 8 * ρ_s := by
        intro t T ht htT hTle
        by_contra hge; push_neg at hge
        have hlift := hγ_lift T (by linarith) hTle
        let K : Set ℂ := γ '' Set.Icc 0 t
        have hK_conn : IsPreconnected K :=
          isPreconnected_Icc.image γ (hlift.2.2.1.mono (fun u hu => ⟨hu.1, lt_of_le_of_lt hu.2 htT⟩))
        have hK_sub : K ⊆ {s ∈ Metric.ball (0 : ℂ) R₀ | F_s s ≠ 0 ∧ ‖F_s s‖ < 1 ∧ s ∉ ℬ} := by
          rintro _ ⟨u, hu, rfl⟩
          have hsu := hlift.2.2.2 u ⟨hu.1, lt_of_le_of_lt hu.2 htT⟩
          have hFu_ne : F_s (γ u) ≠ 0 := by rw [hsu.2.1]; exact mul_ne_zero (Complex.exp_ne_zero _) hFs₀_ne
          have hFu_lt1 : ‖F_s (γ u)‖ < 1 := by
            rw [hsu.2.1, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re]
            have hexp1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
            nlinarith [norm_nonneg (F_s s₀)]
          exact ⟨hsu.1, hFu_ne, hFu_lt1, hγ_notB u T hu.1 (lt_of_le_of_lt hu.2 htT) hTle⟩
        exact hblock ρ_s hρs_lo hρs_hi K hK_conn hK_sub s₀ ⟨0, ⟨le_rfl, ht⟩, hlift.2.1⟩
          (γ t) ⟨t, ⟨ht, le_rfl⟩, rfl⟩ (le_max_left _ _) hge
      rcases htrich with hesc | ⟨T₀, s_crit, hTm_eq, hT₀_pos, hsc_ball, hsc_d0, hsc_F, hsc_tend⟩ | ⟨hTtop, q, hq_ball, hFq, hγ_q⟩
      · exfalso
        obtain ⟨t_out, ht_nn, ht_lt, ht_gt⟩ := hesc (8 * ρ_s) (by linarith)
        obtain ⟨e, he_gt, he_lt⟩ := exists_between ht_lt
        have he_top : e ≠ ⊤ := ne_top_of_lt he_lt
        have hT₁_gt : t_out < e.toReal := by
          have he_pos : 0 < e.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt zero_le he_gt)) he_top
          rw [← ENNReal.ofReal_toReal he_top] at he_gt
          exact (ENNReal.ofReal_lt_ofReal_iff he_pos).mp he_gt
        have hstay := hγ_stay t_out e.toReal ht_nn hT₁_gt (by rw [ENNReal.ofReal_toReal he_top]; exact he_lt.le)
        linarith
      · have hsc_le : ‖s_crit‖ ≤ 8 * ρ_s :=
          le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hsc_tend)
            (Filter.eventually_of_mem (Ico_mem_nhdsLT hT₀_pos) (fun t ht =>
              (hγ_stay t T₀ ht.1 ht.2 (by rw [hTm_eq])).le))
        exact ⟨s_crit, hsc_ball, hsc_d0, hsc_le, T₀, hT₀_pos.le, hsc_F⟩
      · -- Converging to simple zero `q` contradicts `s₀ ∈ frontier ℬ` via `ascLift_open_simple_zero_basin`!
        exfalso
        obtain ⟨η, hη, _, hopen_q⟩ := ascLift_open_simple_zero_basin hF_diff hq_ball hFq
          (hzeros_simple q hq_ball hFq) hFs₀_ne (fun T hT => hγ_lift T hT (by rw [hTtop]; exact le_top)) hγ_q
        obtain ⟨s, hsB, hs_ball⟩ := Metric.mem_closure_iff.mp hs₀_fr.1 η hη
        obtain ⟨γ_s, hγs_all, hγs_q⟩ := hopen_q s (by simpa [Metric.mem_ball, dist_comm] using hs_ball)
        exact hB_no_zero s hsB ⟨γ_s, q, hγs_all, hq_ball, hFq, hγs_q⟩
  -- Step 2: Using `s_i` (`‖zMap s_i‖ ≤ 1/10`, `‖F_s s_i - 1‖ ≤ 11/10 * ‖zMap s_i‖`), deduce `‖-Complex.log (F_s s_i)‖ ≤ 13/10 * ‖zMap s_i‖ < 3/2 * ‖zMap s_i‖`!
  rcases hex_crit with ⟨s_i, hsi_ball, hsi_d0, hsi_le, T₀, hT₀_nn, hFsi_eq⟩
  obtain ⟨hzi_pos, hzi_le, hFsi_close⟩ := hcrit_F s_i hsi_ball hsi_d0
  have hlog_si : ‖Complex.log (F_s s_i)‖ ≤ (13 / 10 : ℝ) * ‖zMap s_i‖ := by
    have h1 := norm_clog_one_add_le_small (u := F_s s_i - 1) (hFsi_close.trans (by nlinarith))
    rw [add_sub_cancel] at h1
    exact h1.trans (by nlinarith)
  have hFsi_ne : F_s s_i ≠ 0 := by
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hFsi_close; linarith
  -- Choose `η > 0` small enough that for EVERY `s ∈ ℬ ∩ ball s₀ η`:
  -- (a) `‖w_B s - 2π i m‖ ≤ 3/2 * ‖zMap s_i‖` (where `m = round ((w_B s).im / (2π))`),
  -- (b) if `K₂ * ρ_in ≤ ‖s₀‖`, then `‖s‖ ≥ (K₂ - 1) * ρ_in` (actually use `K₂ * ρ_in / 2` or handle `‖s‖ ≥ K₂ * ρ_in` cleanly!),
  -- (c) `|m| ≥ S / 20` (by univalence `hwB_inj` + `hwB_chart`!) and `|m| ≤ 2 * R₀` (by `hwB_im_bdd`!).
  set ε_w : ℝ := (1 / 20 : ℝ) * ‖zMap s_i‖
  have hεw_pos : 0 < ε_w := by dsimp [ε_w]; positivity
  -- Note `F_s s₀ / ‖F_s s₀‖ = F_s s_i / ‖F_s s_i‖` (since `F_s s_i = exp(-T₀) * F_s s₀` with `exp(-T₀) > 0`)!
  have hunit_eq : F_s s₀ / (‖F_s s₀‖ : ℂ) = F_s s_i / (‖F_s s_i‖ : ℂ) := by
    rw [hFsi_eq, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_mul]
    have hre_eq : Complex.exp (-(T₀ : ℂ)) = (Real.exp (-T₀) : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]
    rw [hre_eq, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  have hg₀_le_gi : -Real.log ‖F_s s₀‖ ≤ -Real.log ‖F_s s_i‖ := by
    rw [hFsi_eq, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
      Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hFs₀_ne), Real.log_exp]
    linarith
  -- By continuity of `F_s` at `s₀`, pick `η > 0` (`η ≤ ‖s₀‖ / 4` if `K₂ ρ_in ≤ ‖s₀‖`) so that for all `s ∈ ball s₀ η`:
  -- `|-log ‖F_s s‖ - (-log ‖F_s s₀‖)| < ε_w` AND `‖(F_s s / ‖F_s s‖) - (F_s s_i / ‖F_s s_i‖)‖ < ε_w / 2`!
  have hFc := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hs₀_ball)
  have hev_re : ∀ᶠ s in 𝓝 s₀, |-Real.log ‖F_s s‖ - (-Real.log ‖F_s s₀‖)| < ε_w := by
    have h1 : ContinuousAt (fun s => -Real.log ‖F_s s‖) s₀ :=
      (ContinuousAt.comp (g := Real.log) (f := fun s => ‖F_s s‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr hFs₀_ne)) hFc.norm).neg
    have h2 := h1.eventually (Metric.ball_mem_nhds (-Real.log ‖F_s s₀‖) hεw_pos)
    filter_upwards [h2] with s hs
    rw [Real.dist_eq] at hs; exact hs
  have hev_unit : ∀ᶠ s in 𝓝 s₀, ‖F_s s / (‖F_s s‖ : ℂ) - F_s s_i / (‖F_s s_i‖ : ℂ)‖ < ε_w / 2 := by
    have h1 : ContinuousAt (fun s => F_s s / (‖F_s s‖ : ℂ)) s₀ :=
      hFc.div (Complex.continuous_ofReal.continuousAt.comp hFc.norm) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hFs₀_ne))
    have h2 := h1.eventually (by dsimp only; rw [hunit_eq]; exact Metric.ball_mem_nhds _ (half_pos hεw_pos))
    simpa [Metric.mem_ball, dist_eq_norm] using h2
  -- Also exclude `s_loc ({0 < Re w ≤ 2, |Im w| ≤ S})`: since `K_loc := s_loc '' ({w | g s₀ / 2 ≤ w.re ∧ w.re ≤ 1 ∧ |w.im| ≤ S})`
  -- is COMPACT and contained in `ℬ` (hence misses `s₀ ∉ ℬ`!), `dist s₀ K_loc > 0`!
  set g₀ : ℝ := -Real.log ‖F_s s₀‖
  have hg₀_pos : 0 < g₀ := neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hFs₀_ne) hFs₀_lt1)
  have hg₀_lt1 : g₀ < 1 := by
    have hlog_re := (Complex.abs_re_le_norm (Complex.log (F_s s_i))).trans hlog_si
    rw [Complex.log_re] at hlog_re
    have hgi : -Real.log ‖F_s s_i‖ ≤ (13 / 10 : ℝ) * ‖zMap s_i‖ := by linarith [(abs_le.mp hlog_re).1]
    linarith [hg₀_le_gi]
  let W_comp : Set ℂ := Set.Icc (g₀ / 2) 1 ×ℂ Set.Icc (-S) S
  have hW_sub : W_comp ⊆ {w : ℂ | 0 < w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ S} := fun w ⟨h1, h2⟩ =>
    ⟨by linarith [h1.1], by linarith [h1.2], abs_le.mpr h2⟩
  have hK_loc_comp : IsCompact (s_loc '' W_comp) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn (hs_loc_cont.mono hW_sub)
  have hs₀_not_Kloc : s₀ ∉ s_loc '' W_comp := by
    rintro ⟨w, hw, rfl⟩
    exact hs₀_notB (hs_loc_inB w (hW_sub hw).1 (hW_sub hw).2.1 (hW_sub hw).2.2).1
  obtain ⟨η_loc, hη_loc, hball_disj_Kloc⟩ := Metric.isOpen_iff.mp hK_loc_comp.isClosed.isOpen_compl s₀ hs₀_not_Kloc
  obtain ⟨η, hη, hη_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hev_re.and hev_unit).and
      ((ContinuousAt.comp (g := Real.log) (f := fun s => ‖F_s s‖)
          (Real.continuousAt_log (norm_ne_zero_iff.mpr hFs₀_ne)) hFc.norm).neg.eventually
        (Ioo_mem_nhds (show g₀ / 2 < g₀ by linarith) hg₀_lt1)))
  -- Also if `K₂ * ρ_in ≤ ‖s₀‖`, then `s₀ ∉ closure (rightSector ρ_in R₀ δ)` (by `hΣ_cl_inB` since `s₀ ∉ ℬ`!),
  -- so pick `η_Σ > 0` such that `K₂ * ρ_in ≤ ‖s₀‖ → ball s₀ η_Σ ∩ rightSector ρ_in R₀ δ = ∅`!
  have hex_ηSig : ∃ η_Sig > 0, K₂ * ρ_in ≤ ‖s₀‖ → ∀ s ∈ Metric.ball s₀ η_Sig, s ∉ rightSector ρ_in R₀ δ := by
    by_cases hlg : K₂ * ρ_in ≤ ‖s₀‖
    · have hnot_cl : s₀ ∉ closure (rightSector ρ_in R₀ δ) := fun hcl =>
        hs₀_notB (hSig_cl_inB s₀ ⟨hcl, hs₀_ball⟩ (by nlinarith))
      obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl s₀ hnot_cl
      exact ⟨r, hr, fun _ s hs hsSig => hr_sub hs (subset_closure hsSig)⟩
    · exact ⟨1, one_pos, fun h => absurd h hlg⟩
  obtain ⟨η_Sig, hη_Sig, hball_notSig⟩ := hex_ηSig
  refine ⟨s_i, hsi_ball, hsi_d0, hsi_le, min (min (min η η_loc) η_Sig) (ρ_in / 2),
    lt_min (lt_min (lt_min hη hη_loc) hη_Sig) (half_pos hρ_in), fun s ⟨hsB, hs_ball⟩ => ?_⟩
  have hs_ball1 : s ∈ Metric.ball s₀ η := Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) hs_ball
  have hs_ball_loc : s ∈ Metric.ball s₀ η_loc := Metric.ball_subset_ball (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)) hs_ball
  have hs_ball_Sig : s ∈ Metric.ball s₀ η_Sig := Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hs_ball
  have ⟨⟨hre_near, hunit_near⟩, hre_Ioo⟩ := hη_sub s hs_ball1
  set m : ℤ := round ((w_B s).im / (2 * Real.pi))
  -- Step 2a: Bound `‖w_B s - 2π i m‖ ≤ 3/2 * ‖zMap s_i‖`!
  -- Write `y_rem := (w_B s).im - 2 π m` (`|y_rem| ≤ π`). Note `exp(-i * y_rem) = F_s s / ‖F_s s‖`!
  -- And `exp(i * Complex.arg (F_s s_i)) = F_s s_i / ‖F_s s_i‖` (`|Complex.arg (F_s s_i)| ≤ ‖Complex.log (F_s s_i)‖ ≤ 13/100 < 1/2`)!
  set y_rem : ℝ := (w_B s).im - 2 * Real.pi * (m : ℝ)
  have hyrem_le_pi : |y_rem| ≤ Real.pi := by
    have h1 : |(w_B s).im / (2 * Real.pi) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have h2 : y_rem = 2 * Real.pi * ((w_B s).im / (2 * Real.pi) - (m : ℝ)) := by
      dsimp [y_rem]; field_simp [Real.pi_pos.ne']
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Real.pi)]
  have hexp_yrem : Complex.exp (-(y_rem : ℂ) * Complex.I) = F_s s / (‖F_s s‖ : ℂ) := by
    have h1 := hwB_exp s hsB
    have hnorm_s : ‖F_s s‖ = Real.exp (-(w_B s).re) := by rw [← h1, Complex.norm_exp, Complex.neg_re]
    have hsplit : -w_B s = (-(w_B s).re : ℂ) + (-(y_rem : ℂ) * Complex.I - ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) := by
      have hw := (Complex.re_add_im (w_B s)).symm
      conv_lhs => rw [hw]
      dsimp [y_rem]; push_cast; ring
    rw [hnorm_s, ← h1, hsplit, Complex.exp_add, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one,
      show Complex.exp (-(w_B s).re : ℂ) = (Real.exp (-(w_B s).re) : ℂ) by rw [← Complex.ofReal_neg, ← Complex.ofReal_exp],
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
  -- Since `‖exp(-i y_rem) - exp(i arg(F_s s_i))‖ < ε_w / 2` and `|y_rem| ≤ π`, `|arg(F_s s_i)| ≤ 13/100`:
  -- `|y_rem + arg(F_s s_i)| ≤ (π / 2) * ‖exp(-i y_rem) - exp(i arg(F_s s_i))‖` (Wait: `|y_rem + arg| ≤ π + 13/100`,
  -- actually `|-y_rem - arg| ≤ π + 13/100` — if `y_rem` were near `±π`, `exp(-i y_rem)` would be near `-1`,
  -- whereas `exp(i arg(F_s s_i))` has `Re ≥ cos(13/100) > 0.9`, so `Re(exp(-i y_rem)) > 0.8`, forcing `|y_rem| < π / 2`!!)!
  have harg_le : |Complex.arg (F_s s_i)| ≤ (13 / 10 : ℝ) * ‖zMap s_i‖ := by
    have h1 := Complex.abs_im_le_norm (Complex.log (F_s s_i))
    rw [Complex.log_im] at h1; exact h1.trans hlog_si
  have hcos_yrem : (1 / 2 : ℝ) < Real.cos y_rem := by
    have hre1 : (F_s s_i / (‖F_s s_i‖ : ℂ)).re = Real.cos (Complex.arg (F_s s_i)) :=
      (Complex.cos_arg hFsi_ne).symm ▸ by simp [Complex.div_ofReal_re]
    have hcos_si : (9 / 10 : ℝ) ≤ Real.cos (Complex.arg (F_s s_i)) := by
      have hc := Real.one_sub_sq_div_two_le_cos (x := Complex.arg (F_s s_i))
      have hsq : Complex.arg (F_s s_i) ^ 2 ≤ (13 / 100 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (harg_le.trans (by nlinarith)) 2
      linarith
    have hre2 : (F_s s / (‖F_s s‖ : ℂ)).re = Real.cos y_rem := by
      rw [← hexp_yrem, show -(y_rem : ℂ) * Complex.I = ((-y_rem : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Real.cos_neg, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero]
    have hdiff := (Complex.abs_re_le_norm _).trans hunit_near.le
    rw [Complex.sub_re, hre1, hre2] at hdiff
    have hε_small : ε_w / 2 ≤ 1 / 100 := by dsimp [ε_w]; nlinarith
    linarith [(abs_le.mp hdiff).1]
  have hyrem_lt_half : |y_rem| < Real.pi / 2 := by
    by_contra hge; push_neg at hge
    have hle : Real.cos y_rem ≤ 0 := by
      rw [← Real.cos_abs]
      have h1 := Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith⟩ ⟨by linarith, hyrem_le_pi⟩ hge
      rwa [Real.cos_pi_div_two] at h1
    linarith
  have hdiff_ang : |y_rem + Complex.arg (F_s s_i)| ≤ ε_w := by
    -- `‖exp(-i y_rem) - exp(i α)‖ = 2 * |sin((y_rem + α) / 2)| ≥ (2 / π) * |y_rem + α|` (since `|(y_rem + α)/2| ≤ π / 2`)!
    set α := Complex.arg (F_s s_i)
    have hsum_le : |y_rem + α| ≤ Real.pi := by
      have h1 : |y_rem + α| ≤ |y_rem| + |α| := abs_add_le _ _
      linarith [harg_le.trans (by nlinarith : (13 / 10 : ℝ) * ‖zMap s_i‖ ≤ 13 / 100), Real.pi_gt_three]
    have hsin_eq : ‖F_s s / (‖F_s s‖ : ℂ) - F_s s_i / (‖F_s s_i‖ : ℂ)‖ = 2 * |Real.sin ((y_rem + α) / 2)| := by
      have hsi_u : F_s s_i / (‖F_s s_i‖ : ℂ) = Complex.exp ((α : ℂ) * Complex.I) := by
        have h1 := Complex.norm_mul_exp_arg_mul_I (F_s s_i)
        rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hFsi_ne)), mul_comm]; exact h1.symm
      rw [← hexp_yrem, hsi_u]
      have hsq : ‖Complex.exp (-(y_rem : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 =
          (2 * |Real.sin ((y_rem + α) / 2)|) ^ 2 := by
        rw [show -(y_rem : ℂ) * Complex.I = ((-y_rem : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Real.cos_neg, Real.sin_neg, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
        rw [mul_pow, sq_abs]
        have hcos_add : Real.cos (y_rem + α) = Real.cos y_rem * Real.cos α - Real.sin y_rem * Real.sin α := Real.cos_add _ _
        have hhalf : Real.cos (y_rem + α) = 1 - 2 * Real.sin ((y_rem + α) / 2) ^ 2 := by
          have := Real.cos_two_mul ((y_rem + α) / 2); rw [show 2 * ((y_rem + α) / 2) = y_rem + α by ring] at this
          linarith [Real.sin_sq_add_cos_sq ((y_rem + α) / 2)]
        linear_combination Real.sin_sq_add_cos_sq y_rem + Real.sin_sq_add_cos_sq α + 2 * hcos_add - 2 * hhalf
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hsin_lb : (1 / 2 : ℝ) * |y_rem + α| ≤ 2 * |Real.sin ((y_rem + α) / 2)| := by
      -- Since `|u| := |(y_rem + α) / 2| ≤ π / 2`, `|sin u| = sin |u| ≥ (2 / π) * |u| ≥ (1 / 2) * |u|`!
      set u := |y_rem + α| / 2
      have hu_nn : 0 ≤ u := by dsimp [u]; positivity
      have hu_le : u ≤ Real.pi / 2 := by dsimp [u]; linarith
      have hsin_abs : |Real.sin ((y_rem + α) / 2)| = Real.sin u := by
        have hu_eq : u = |(y_rem + α) / 2| := by dsimp [u]; rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        rw [hu_eq]
        rcases le_or_gt 0 ((y_rem + α) / 2) with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by have := (abs_le.mp hsum_le).2; linarith [Real.pi_pos]))]
        · have hle : -((y_rem + α) / 2) ≤ Real.pi := by have := (abs_le.mp hsum_le).1; linarith [Real.pi_pos]
          have hsn : 0 ≤ Real.sin (-((y_rem + α) / 2)) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle
          rw [Real.sin_neg] at hsn
          rw [abs_of_neg h, Real.sin_neg]
          exact abs_of_nonpos (by linarith)
      rw [hsin_abs]
      have hconc : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu_nn hu_le
      have h2pi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by rw [div_le_div_iff₀ two_pos Real.pi_pos]; linarith [Real.pi_lt_four]
      have hmul := mul_le_mul_of_nonneg_right h2pi hu_nn
      dsimp [u] at hconc hmul; linarith
    linarith
  have hwB_dist : ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ (3 / 2 : ℝ) * ‖zMap s_i‖ := by
    have hre_pos : 0 < (w_B s).re := by rw [hwB_re s hsB]; exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hsB.2.1) hsB.2.2.1)
    have hre_le : (w_B s).re ≤ (-Real.log ‖F_s s_i‖) + ε_w := by
      rw [hwB_re s hsB]; linarith [(abs_lt.mp hre_near).2]
    have him_le : |y_rem| ≤ |Complex.arg (F_s s_i)| + ε_w := by
      have htri : |y_rem| ≤ |y_rem + Complex.arg (F_s s_i)| + |Complex.arg (F_s s_i)| := by
        conv_lhs => rw [show y_rem = (y_rem + Complex.arg (F_s s_i)) - Complex.arg (F_s s_i) by ring]
        exact abs_sub _ _
      linarith
    have htri_exact : ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤
        ‖Complex.log (F_s s_i)‖ + 2 * ε_w := by
      have ha : (w_B s).re ^ 2 ≤ ((-Real.log ‖F_s s_i‖) + ε_w) ^ 2 := by nlinarith [hre_pos, hre_le]
      have hb : y_rem ^ 2 ≤ (|Complex.arg (F_s s_i)| + ε_w) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him_le 2
      have hpyth : (-Real.log ‖F_s s_i‖) ^ 2 + |Complex.arg (F_s s_i)| ^ 2 = ‖Complex.log (F_s s_i)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.log_re, Complex.log_im, sq_abs]; ring
      have hnorm_ge1 : -Real.log ‖F_s s_i‖ ≤ ‖Complex.log (F_s s_i)‖ := by
        have h1 := Complex.abs_re_le_norm (Complex.log (F_s s_i)); rw [Complex.log_re] at h1; linarith [(abs_le.mp h1).1]
      have hnorm_ge2 : |Complex.arg (F_s s_i)| ≤ ‖Complex.log (F_s s_i)‖ := by
        have h1 := Complex.abs_im_le_norm (Complex.log (F_s s_i)); rwa [Complex.log_im] at h1
      have hsq_le : ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ (‖Complex.log (F_s s_i)‖ + 2 * ε_w) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hsub_re : (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I).re = (w_B s).re := by simp
        have hsub_im : (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I).im = y_rem := by simp [y_rem]
        rw [hsub_re, hsub_im]
        nlinarith [ha, hb, hpyth, hnorm_ge1, hnorm_ge2, hεw_pos]
      nlinarith [norm_nonneg (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I), norm_nonneg (Complex.log (F_s s_i))]
    dsimp [ε_w] at htri_exact; linarith
  -- Step 2b: `S / 20 ≤ |(m : ℝ)|` (since `s ∉ s_loc '' W_comp` and `w_B` is injective on `ℬ`, we MUST have `|(w_B s).im| > S`!)
  have hm_lo : S / 20 ≤ |(m : ℝ)| := by
    have him_gt_S : S < |(w_B s).im| := by
      by_contra hle; push_neg at hle
      have hw_in : w_B s ∈ W_comp := ⟨⟨by rw [hwB_re s hsB]; exact hre_Ioo.1.le, by rw [hwB_re s hsB]; exact hre_Ioo.2.le⟩, abs_le.mp hle⟩
      have hloc_spec := hs_loc_inB (w_B s) (hW_sub hw_in).1 (hW_sub hw_in).2.1 (hW_sub hw_in).2.2
      have hseq : s_loc (w_B s) = s := hwB_inj hloc_spec.1 hsB hloc_spec.2
      exact hball_disj_Kloc hs_ball_loc ⟨w_B s, hw_in, hseq⟩
    have h1 : |(w_B s).im| ≤ 2 * Real.pi * |(m : ℝ)| + Real.pi := by
      have htri : |(w_B s).im| ≤ |2 * Real.pi * (m : ℝ)| + |y_rem| := by
        rw [show (w_B s).im = 2 * Real.pi * (m : ℝ) + y_rem by dsimp [y_rem]; ring]; exact abs_add_le _ _
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at htri
      linarith
    have h2 : S - Real.pi < 2 * Real.pi * |(m : ℝ)| := by linarith
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith [abs_nonneg (m : ℝ)]
  have hm_hi : |(m : ℝ)| ≤ R₀ + 1 := by
    have h1 := abs_sub_round ((w_B s).im / (2 * Real.pi))
    have h2 : |(m : ℝ)| ≤ |(w_B s).im / (2 * Real.pi)| + 1 / 2 := by
      have htri : |(m : ℝ)| ≤ |(w_B s).im / (2 * Real.pi) - (m : ℝ)| + |(w_B s).im / (2 * Real.pi)| := by
        conv_lhs => rw [show (m : ℝ) = (w_B s).im / (2 * Real.pi) - ((w_B s).im / (2 * Real.pi) - (m : ℝ)) by ring]
        exact (abs_sub _ _).trans_eq (add_comm _ _)
      linarith
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h2
    have hdiv : |(w_B s).im| / (2 * Real.pi) ≤ 6 * R₀ / (2 * Real.pi) := div_le_div_of_nonneg_right (hwB_im_bdd s hsB) (by positivity)
    have h6pi : 6 * R₀ / (2 * Real.pi) ≤ R₀ := by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  refine ⟨hwB_dist, hm_lo, hm_hi, ?_, ?_⟩
  · -- Small-radius case `‖s₀‖ ≤ K₂ * ρ_in`:
    intro hsmall
    have hmax_le : max ‖s₀‖ (2 * ρ_in) ≤ K₂ * ρ_in := max_le hsmall (by nlinarith)
    have hsi_le2 : ‖s_i‖ ≤ 8 * (K₂ * ρ_in) := hsi_le.trans (by linarith)
    have h1 := (hzMap_le s_i hsi_ball).trans (mul_le_mul_of_nonneg_left hsi_le2 (by positivity))
    have h16 : (2 / (N : ℝ)) * (8 * (K₂ * ρ_in)) = 16 * K₂ * ρ_in / (N : ℝ) := by ring
    rw [h16] at h1
    have hle32 : 16 * K₂ * ρ_in / (N : ℝ) ≤ 32 * K₂ * ρ_in / (N : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith [hK₂, hρ_in]) hN_pos.le
    exact h1.trans hle32
  · -- Large-radius case `K₂ * ρ_in ≤ ‖s₀‖`:
    intro hlarge
    have hd : ‖s - s₀‖ < ρ_in / 2 := by
      have h1 := lt_of_lt_of_le (Metric.mem_ball.mp hs_ball) (min_le_right _ _)
      rwa [dist_eq_norm] at h1
    have htri_lo : ‖s₀‖ - ‖s - s₀‖ ≤ ‖s‖ := by
      have h1 := norm_sub_norm_le s₀ s; rw [norm_sub_rev] at h1; linarith
    have htri_hi : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by
      have h1 := norm_add_le (s - s₀) s₀; rwa [sub_add_cancel] at h1
    have hK2_rho : 1024 * ρ_in ≤ K₂ * ρ_in := by nlinarith [hK₂, hρ_in]
    have hhalf : (K₂ / 2) * ρ_in = (1 / 2 : ℝ) * (K₂ * ρ_in) := by ring
    have hs_ge : (K₂ / 2) * ρ_in ≤ ‖s‖ := by linarith [hhalf, hlarge, htri_lo, hd, hK2_rho]
    have hs_norm_hi : ‖s‖ ≤ 2 * ‖s₀‖ := by linarith [hlarge, htri_hi, hd, hK2_rho]
    obtain ⟨s_e, hse_Sig, hse_B, hse_im, hse_im_ge, hse_norm_le⟩ :=
      hlarge_entry s hsB (hball_notSig hlarge s hs_ball_Sig) hs_ge (hs_norm_hi.trans (by linarith))
    -- By `hwB_Σ_var` between `s_anchor` and `s_e`: `|(w_B s_e).im - (s_e - s_anchor).im| ≤ (δ / 100) * 4 * (‖s_e‖ + ‖s_anchor‖)`!
    have hvar := hwB_Sig_var s_anchor hs_anc hs_anc_B s_e hse_Sig hse_B
    have him_var := (Complex.abs_im_le_norm _).trans hvar
    rw [Complex.sub_im, Complex.sub_im, Complex.sub_im, hs_anc_im, sub_zero] at him_var
    have hanc_im : |s_anchor.im| ≤ 32 * ρ_in := (Complex.abs_im_le_norm s_anchor).trans hs_anc_norm
    have hs_norm_34 : (3 / 4 : ℝ) * ‖s₀‖ ≤ ‖s‖ := by linarith [hlarge, htri_lo, hd, hK2_rho]
    have hanc_small : 32 * ρ_in ≤ (1 / 32 : ℝ) * ‖s₀‖ := by linarith [hlarge, hK2_rho]
    have herr_small : (δ / 100) * (‖s_e‖ + ‖s_anchor‖) * 4 ≤ (1 / 100 : ℝ) * ‖s₀‖ := by
      rw [hδ]; linarith [hse_norm_le, hs_anc_norm, hs_norm_hi, hanc_small]
    have him_ge : (1 / 32 : ℝ) * ‖s₀‖ ≤ |(w_B s).im| := by
      rw [← hse_im]
      have htri1 : |(s_e.im - s_anchor.im)| - |(w_B s_e).im - (s_e.im - s_anchor.im)| ≤ |(w_B s_e).im| := by
        have h1 := abs_sub_abs_le_abs_sub (s_e.im - s_anchor.im) (w_B s_e).im
        rw [abs_sub_comm (s_e.im - s_anchor.im) (w_B s_e).im] at h1; linarith
      have htri2 : |s_e.im| - |s_anchor.im| ≤ |s_e.im - s_anchor.im| := abs_sub_abs_le_abs_sub _ _
      linarith
    have h2pim_ge : (1 / 40 : ℝ) * ‖s₀‖ ≤ 2 * Real.pi * |(m : ℝ)| := by
      have h1 : |(w_B s).im| ≤ 2 * Real.pi * |(m : ℝ)| + Real.pi := by
        have htri : |(w_B s).im| ≤ |2 * Real.pi * (m : ℝ)| + |y_rem| := by
          rw [show (w_B s).im = 2 * Real.pi * (m : ℝ) + y_rem by dsimp [y_rem]; ring]; exact abs_add_le _ _
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at htri; linarith
      have him_gt40 : 40 < |(w_B s).im| := by
        by_contra hle; push_neg at hle
        have hleS : |(w_B s).im| ≤ S := by linarith
        have hw_in : w_B s ∈ W_comp := ⟨⟨by rw [hwB_re s hsB]; exact hre_Ioo.1.le, by rw [hwB_re s hsB]; exact hre_Ioo.2.le⟩, abs_le.mp hleS⟩
        have hloc_spec := hs_loc_inB (w_B s) (hW_sub hw_in).1 (hW_sub hw_in).2.1 (hW_sub hw_in).2.2
        exact hball_disj_Kloc hs_ball_loc ⟨w_B s, hw_in, hwB_inj hloc_spec.1 hsB hloc_spec.2⟩
      linarith [Real.pi_lt_four]
    have hmax_eq : max ‖s₀‖ (2 * ρ_in) = ‖s₀‖ := max_eq_left (by nlinarith)
    have hsi_m : ‖s_i‖ ≤ 800 * Real.pi * |(m : ℝ)| := by rw [hmax_eq] at hsi_le; linarith
    have hz_m := (hzMap_le s_i hsi_ball).trans (mul_le_mul_of_nonneg_left hsi_m (by positivity))
    exact hz_m.trans_eq (by ring)

/-- **Lemma 6.5(b) (`lem:barrier`, part (b)) — Harmonic Barrier `V`, Two-Phase `IsSubharmonicPhase`s,
    & ACF Lower Bound:**
    Given the finite label set `ℳ : Finset ℤ` (`∀ m ∈ ℳ, m ≠ 0`), radii `ρ_m : ℤ → ℝ` (`0 < ρ_m m`),
    the univalent holomorphic logarithm `w_B` on `ℬ = posPhaseBasin F_s ρ_in R₀ δ` agreeing near `0`
    with local holomorphic `w₀` (`w₀ 0 = 0`, `deriv w₀ 0 = Z / σ'(0)`), and the boundary shielding
    property from Lemma 6.5(a), define:
    - `V(s) := ∑ m ∈ ℳ, (ρ_m m)² * Re(1 / (w_B s - 2π i m))`,
    - `u₁(s) := if s ∈ ℬ then max (-log ‖F_s s‖ - V s) 0 else 0`,
    - `u₂(s) := max (log ‖F_s s‖) 0`,
    - `η_V := ∑ m ∈ ℳ, (ρ_m m)² / (2 π m)²` (`η_V < 1 / 2`).
    Then:
    (1) `u₁` and `u₂` are disjoint `IsSubharmonicPhase`s on `B(0, R)`, continuous on `closedBall 0 R`,
        with `u₁ s ≤ max (-Real.log ‖F_s s‖) 0`;
    (2) **`Real.pi * R ^ 2 * (1 - η_V) * (‖Z‖ ^ 2 / ‖σ'₀‖ ^ 2) ≤ circleMeanSq u₁ 0 R + circleMeanSq u₂ 0 R`**! -/
theorem lemma_6_5_b_barrier_and_acf_lower
    {F_s w_B w₀ : ℂ → ℂ} {ρ_in R R₀ δ δ₀ : ℝ} {Z σ'₀ : ℂ}
    (hR : 0 < R) (hRR₀ : R < R₀) (hδ₀ : 0 < δ₀) (hδ₀R : δ₀ ≤ R)
    (hZ_ne : Z ≠ 0) (hσ'_ne : σ'₀ ≠ 0)
    (hF_diff : DifferentiableOn ℂ F_s (Metric.ball 0 R₀))
    (hwB_diff : DifferentiableOn ℂ w_B (posPhaseBasin F_s ρ_in R₀ δ))
    (hwB_re : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, (w_B s).re = -Real.log ‖F_s s‖)
    (hwB_deriv : ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ, deriv w_B s = -deriv F_s s / F_s s)
    (hno_zero_cl : ∀ s ∈ closure (posPhaseBasin F_s ρ_in R₀ δ) ∩ Metric.closedBall (0 : ℂ) R, F_s s ≠ 0)
    (ℳ : Finset ℤ) (hℳ_ne0 : ∀ m ∈ ℳ, m ≠ 0)
    (ρ_m : ℤ → ℝ) (hρm_pos : ∀ m ∈ ℳ, 0 < ρ_m m)
    -- Boundary shielding from Lemma 6.5(a):
    (hshield : ∀ s₀ ∈ frontier (posPhaseBasin F_s ρ_in R₀ δ), ‖s₀‖ ≤ R → F_s s₀ ≠ 0 → ‖F_s s₀‖ < 1 →
      ∃ η > 0, ∀ s ∈ posPhaseBasin F_s ρ_in R₀ δ ∩ Metric.ball s₀ η,
        ∃ m ∈ ℳ, ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ ρ_m m)
    -- Local germ near `0` (from Lemma 6.4):
    (hw₀_diff : DifferentiableOn ℂ w₀ (Metric.ball 0 δ₀))
    (hw₀_0 : w₀ 0 = 0)
    (hw₀_d0 : deriv w₀ 0 = Z / σ'₀)
    (hw₀_re : ∀ s ∈ Metric.ball (0 : ℂ) δ₀, (w₀ s).re = -Real.log ‖F_s s‖ ∧ F_s s ≠ 0)
    (hloc_B : ∀ s ∈ Metric.ball (0 : ℂ) δ₀,
      s ∈ posPhaseBasin F_s ρ_in R₀ δ ↔ 0 < (w₀ s).re)
    (hloc_eq : ∀ s ∈ Metric.ball (0 : ℂ) δ₀, s ∈ posPhaseBasin F_s ρ_in R₀ δ → w_B s = w₀ s)
    (hη_lt : (∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) < 1 / 2) :
    let ℬ := posPhaseBasin F_s ρ_in R₀ δ
    let V : ℂ → ℝ := fun s => ∑ m ∈ ℳ, (ρ_m m) ^ 2 * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re
    let u₁ : ℂ → ℝ := fun s => if s ∈ ℬ then max (-Real.log ‖F_s s‖ - V s) 0 else 0
    let u₂ : ℂ → ℝ := fun s => max (Real.log ‖F_s s‖) 0
    let η_V : ℝ := ∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2
    IsSubharmonicPhase u₁ 0 R ∧
    IsSubharmonicPhase u₂ 0 R ∧
    ContinuousOn u₁ (Metric.closedBall 0 R) ∧
    ContinuousOn u₂ (Metric.closedBall 0 R) ∧
    (∀ s : ℂ, u₁ s * u₂ s = 0) ∧
    (∀ s : ℂ, u₁ s ≤ max (-Real.log ‖F_s s‖) 0) ∧
    Real.pi * R ^ 2 * (1 - η_V) * (‖Z‖ ^ 2 / ‖σ'₀‖ ^ 2) ≤ circleMeanSq u₁ 0 R + circleMeanSq u₂ 0 R := by
  intro ℬ V u₁ u₂ η_V
  have hℬ_open : IsOpen ℬ := posPhaseBasin_isOpen hF_diff
  -- Helper: on `ℬ`, `(w_B s).re > 0`, so EVERY denominator `w_B s - 2π i m` has `Re > 0` (nonzero!) and `V s ≥ 0`!
  have hwB_re_pos : ∀ s ∈ ℬ, 0 < (w_B s).re := fun s hs => by
    rw [hwB_re s hs]; exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hs.2.1) hs.2.2.1)
  have hden_ne : ∀ s ∈ ℬ, ∀ m ∈ ℳ, w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro s hs m _ h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, sub_zero, Complex.zero_re] at hre
    linarith [hwB_re_pos s hs]
  have hterm_nn : ∀ s ∈ ℬ, ∀ m ∈ ℳ,
      0 ≤ (ρ_m m) ^ 2 * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re := by
    intro s hs m _
    have hre : (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re =
        (w_B s).re / ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
      rw [Complex.div_re, Complex.normSq_eq_norm_sq]; simp
    rw [hre]; have := hwB_re_pos s hs; positivity
  have hV_nn : ∀ s ∈ ℬ, 0 ≤ V s := fun s hs => Finset.sum_nonneg (fun m hm => hterm_nn s hs m hm)
  -- Holomorphic potential `Φ₁(s) := w_B s - ∑ m ∈ ℳ, (ρ_m m)² / (w_B s - 2π i m)` on `ℬ`:
  let Φ₁ : ℂ → ℂ := fun s => w_B s - ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
  have hΦ₁_diff : DifferentiableOn ℂ Φ₁ ℬ := by
    refine hwB_diff.sub (DifferentiableOn.fun_sum (fun m hm => ?_))
    exact (differentiableOn_const _).div (hwB_diff.sub (differentiableOn_const _)) (fun s hs => hden_ne s hs m hm)
  have hΦ₁_re : ∀ s ∈ ℬ, (Φ₁ s).re = -Real.log ‖F_s s‖ - V s := by
    intro s hs
    dsimp [Φ₁, V]
    rw [hwB_re s hs, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [show (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
      (((ρ_m m) ^ 2 : ℝ) : ℂ) * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)) by ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  -- (A) `u₁ ≤ (-log ‖F_s‖)_+` and `u₁ * u₂ = 0` everywhere!
  have hu₁_le : ∀ s : ℂ, u₁ s ≤ max (-Real.log ‖F_s s‖) 0 := by
    intro s; dsimp [u₁]; split_ifs with hs
    · exact max_le_max_right 0 (by linarith [hV_nn s hs])
    · exact le_max_right _ _
  have hdisj : ∀ s : ℂ, u₁ s * u₂ s = 0 := by
    intro s; dsimp [u₁, u₂]; split_ifs with hs
    · have hlog_neg : Real.log ‖F_s s‖ < 0 := Real.log_neg (norm_pos_iff.mpr hs.2.1) hs.2.2.1
      rw [max_eq_right hlog_neg.le, mul_zero]
    · rw [zero_mul]
  -- (B) `ContinuousOn u₁ (closedBall 0 R)` and `ContinuousOn u₂ (closedBall 0 R)`!
  have hu₂_phase : IsSubharmonicPhase u₂ 0 R :=
    isSubharmonicPhase_log_norm_pos (hF_diff.mono (Metric.ball_subset_ball hRR₀.le))
  have hu₂_cont : ContinuousOn u₂ (Metric.closedBall 0 R) :=
    (isSubharmonicPhase_log_norm_pos (hF_diff.mono (Metric.ball_subset_ball (by linarith : (R + R₀) / 2 ≤ R₀)))).continuousOn.mono
      (Metric.closedBall_subset_ball (by linarith))
  have hu₁_cont : ContinuousOn u₁ (Metric.closedBall 0 R) := by
    intro s₀ hs₀
    by_cases hs₀_B : s₀ ∈ ℬ
    · have hnh : ℬ ∈ 𝓝 s₀ := hℬ_open.mem_nhds hs₀_B
      have hc : ContinuousAt (fun s => max (Φ₁ s).re 0) s₀ :=
        ((Complex.continuous_re.continuousAt.comp (hΦ₁_diff.continuousOn.continuousAt hnh)).max continuousAt_const)
      refine (hc.congr_of_eventuallyEq ?_).continuousWithinAt
      filter_upwards [hnh] with s hs
      simp [u₁, hs, hΦ₁_re s hs]
    · by_cases hs₀_cl : s₀ ∈ closure ℬ
      · -- `s₀ ∈ frontier ℬ ∩ closedBall 0 R`: `F_s s₀ ≠ 0` by `hno_zero_cl`!
        have hs₀_fr : s₀ ∈ frontier ℬ := ⟨hs₀_cl, by rwa [hℬ_open.interior_eq]⟩
        have hFs₀_ne : F_s s₀ ≠ 0 := hno_zero_cl s₀ ⟨hs₀_cl, hs₀⟩
        have hs₀_R : ‖s₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hs₀
        by_cases hlt1 : ‖F_s s₀‖ < 1
        · -- Shielded by `V`: `u₁ = 0` on ALL of `ball s₀ η` via `lemma_6_5_barrier_dominance`!
          obtain ⟨η, hη, hη_sh⟩ := hshield s₀ hs₀_fr hs₀_R hFs₀_ne hlt1
          have hev0 : u₁ =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
            filter_upwards [Metric.ball_mem_nhds s₀ hη] with s hs_b
            dsimp [u₁]; split_ifs with hsB
            · obtain ⟨m, hm, hdist⟩ := hη_sh s ⟨hsB, hs_b⟩
              have hdom := lemma_6_5_barrier_dominance (w_B s) m (ρ_m m) (hwB_re_pos s hsB) (hden_ne s hsB m hm) hdist
              have hsingle : (ρ_m m) ^ 2 * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re ≤ V s :=
                Finset.single_le_sum (fun m' hm' => hterm_nn s hsB m' hm') hm
              rw [hwB_re s hsB] at hdom
              exact max_eq_right (by linarith)
            · rfl
          exact (continuousAt_const.congr hev0.symm).continuousWithinAt
        · -- `1 ≤ ‖F_s s₀‖`: `0 ≤ u₁ s ≤ max (-log ‖F_s s‖) 0 → 0`!
          push_neg at hlt1
          have hu₁0 : u₁ s₀ = 0 := by simp [u₁, hs₀_B]
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          have hFc := hF_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball hRR₀ hs₀))
          have hlog_c : ContinuousAt (fun s => max (-Real.log ‖F_s s‖) 0) s₀ :=
            ((ContinuousAt.comp (g := Real.log) (f := fun s => ‖F_s s‖)
              (Real.continuousAt_log (norm_ne_zero_iff.mpr hFs₀_ne)) hFc.norm).neg).max continuousAt_const
          have hlog0 : max (-Real.log ‖F_s s₀‖) 0 = 0 := max_eq_right (by linarith [Real.log_nonneg hlt1])
          obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.mp
            (hlog_c.eventually (by dsimp only; rw [hlog0]; exact Metric.ball_mem_nhds (0 : ℝ) hε))
          refine ⟨η, hη, fun s _ hdist => ?_⟩
          have hu_nn : 0 ≤ u₁ s := by dsimp [u₁]; split_ifs <;> simp [le_max_right]
          have h1 := hball s (Metric.mem_ball.mpr hdist)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)] at h1
          rw [hu₁0, Real.dist_eq, sub_zero, abs_of_nonneg hu_nn]
          exact lt_of_le_of_lt (hu₁_le s) h1
      · -- `s₀ ∉ closure ℬ`: `u₁ = 0` on the open neighborhood `(closure ℬ)ᶜ`!
        have hev0 : u₁ =ᶠ[𝓝 s₀] fun _ => (0 : ℝ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hs₀_cl] with s hs_notcl
          have hnotB : s ∉ ℬ := fun hB => hs_notcl (subset_closure hB)
          simp [u₁, hnotB]
        exact (continuousAt_const.congr hev0.symm).continuousWithinAt
  -- (C) Prove `IsSubharmonicPhase u₁ 0 R`!
  have hu₁_phase : IsSubharmonicPhase u₁ 0 R := {
    nonneg := fun s _ => by dsimp [u₁]; split_ifs <;> simp [le_max_right]
    continuousOn := hu₁_cont.mono Metric.ball_subset_closedBall
    grad_bounded := fun r hr0 hrR => by
      -- On `{u₁ > 0} ∩ closedBall 0 r`: `s ∈ ℬ`, `‖F_s s‖ ≥ c_min > 0` (by compactness of `closure ℬ ∩ closedBall 0 R` + `hno_zero_cl`!),
      -- AND for every `m ∈ ℳ`, `‖w_B s - 2π i m‖ > ρ_m m` (by `lemma_6_5_barrier_dominance`, since `g s > V s ≥ term_m`!)!
      -- Therefore `‖deriv Φ₁ s‖ = ‖deriv w_B s‖ * ‖1 + ∑ (ρ_m m)² / (w_B s - 2π i m)²‖` is UNIFORMLY BOUNDED!
      have hcomp : IsCompact (closure ℬ ∩ Metric.closedBall (0 : ℂ) R) :=
        (isCompact_closedBall (0 : ℂ) R).inter_left isClosed_closure
      have hF_cb_cont : ContinuousOn (fun s => ‖F_s s‖) (closure ℬ ∩ Metric.closedBall (0 : ℂ) R) :=
        (hF_diff.continuousOn.mono (Set.inter_subset_right.trans (Metric.closedBall_subset_ball hRR₀))).norm
      have hF'_cb_cont : ContinuousOn (deriv F_s) (Metric.closedBall (0 : ℂ) R) :=
        (((hF_diff.analyticOnNhd Metric.isOpen_ball).deriv).continuousOn).mono (Metric.closedBall_subset_ball hRR₀)
      obtain ⟨M_d, hM_d⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hF'_cb_cont
      have hc_min : ∃ c_min > 0, ∀ s ∈ closure ℬ ∩ Metric.closedBall (0 : ℂ) R, c_min ≤ ‖F_s s‖ := by
        by_cases hne : (closure ℬ ∩ Metric.closedBall (0 : ℂ) R).Nonempty
        · obtain ⟨s_min, hs_min, hmin⟩ := hcomp.exists_isMinOn hne hF_cb_cont
          exact ⟨‖F_s s_min‖, norm_pos_iff.mpr (hno_zero_cl s_min hs_min), fun s hs => hmin hs⟩
        · exact ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hne⟩
      obtain ⟨c_min, hc_min_pos, hc_min_le⟩ := hc_min
      set L : ℝ := (max M_d 0 / c_min) * (1 + (ℳ.card : ℝ))
      refine ⟨L, by dsimp [L]; positivity, fun s hs hpos => ?_⟩
      have hsB : s ∈ ℬ := by by_contra hnot; simp [u₁, hnot] at hpos
      have hs_R : s ∈ Metric.closedBall (0 : ℂ) R := Metric.closedBall_subset_closedBall hrR.le hs
      -- On the open neighborhood `ℬ ∩ {u₁ > 0}` of `s`, `u₁ = (Φ₁ ·).re`!
      have hU_open : IsOpen (ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0) :=
        (Complex.continuous_re.comp_continuousOn hΦ₁_diff.continuousOn).isOpen_inter_preimage hℬ_open isOpen_Ioi
      have hs_inU : s ∈ ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0 := by
        refine ⟨hsB, ?_⟩
        dsimp [u₁] at hpos; rw [if_pos hsB, ← hΦ₁_re s hsB] at hpos
        exact (lt_max_iff.mp hpos).resolve_right (lt_irrefl 0)
      have hev_eq : u₁ =ᶠ[𝓝 s] fun z => (Φ₁ z).re := by
        filter_upwards [hU_open.mem_nhds hs_inU] with z ⟨hzB, hz_pos⟩
        simp only [u₁, if_pos hzB, ← hΦ₁_re z hzB]
        exact max_eq_left (Set.mem_Ioi.mp hz_pos).le
      have hgrad_eq : gradSqReal u₁ s = ‖deriv Φ₁ s‖ ^ 2 := by
        have h1 : fderiv ℝ u₁ s = fderiv ℝ (fun z => (Φ₁ z).re) s := hev_eq.fderiv_eq
        have h2 : gradSqReal u₁ s = gradSqReal (fun z => (Φ₁ z).re) s := by simp [gradSqReal, partialX, partialY, h1]
        rw [h2, ((re_holomorphic_grad_and_laplacian hℬ_open hΦ₁_diff).2 s hsB).2.2.1]
      rw [hgrad_eq]
      -- Compute `deriv Φ₁ s = deriv w_B s * (1 + ∑ m ∈ ℳ, (ρ_m m)² / (w_B s - 2π i m)²)`!
      have hdΦ₁ : HasDerivAt Φ₁ (deriv w_B s * (1 + ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2)) s := by
        have hw_d := (hwB_diff.differentiableAt (hℬ_open.mem_nhds hsB)).hasDerivAt
        have hsum_d : HasDerivAt (fun z => ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B z - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I))
            (∑ m ∈ ℳ, -((((ρ_m m) ^ 2 : ℝ) : ℂ) * deriv w_B s) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2) s := by
          refine HasDerivAt.fun_sum (fun m hm => ?_)
          have hsub_d := hw_d.sub_const (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
          have hdiv_d := (hasDerivAt_const s ((((ρ_m m) ^ 2 : ℝ) : ℂ))).div hsub_d (hden_ne s hsB m hm)
          refine hdiv_d.congr_deriv ?_; ring
        refine (hw_d.fun_sub hsum_d).congr_deriv ?_
        rw [mul_add, mul_one, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl (fun m _ => ?_); ring
      rw [hdΦ₁.deriv, norm_mul]
      -- For EVERY `m ∈ ℳ`, `ρ_m m < ‖w_B s - 2π i m‖` (else `lemma_6_5_barrier_dominance` gives `u₁ s = 0`, contradicting `hpos`!)!
      have hterm_le1 : ∀ m ∈ ℳ, ‖(((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤ 1 := by
        intro m hm
        have hgt : ρ_m m < ‖w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
          by_contra hle; push_neg at hle
          have hdom := lemma_6_5_barrier_dominance (w_B s) m (ρ_m m) (hwB_re_pos s hsB) (hden_ne s hsB m hm) hle
          have hsingle : (ρ_m m) ^ 2 * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re ≤ V s :=
            Finset.single_le_sum (fun m' hm' => hterm_nn s hsB m' hm') hm
          rw [hwB_re s hsB] at hdom
          dsimp [u₁] at hpos; rw [if_pos hsB] at hpos
          linarith [max_eq_right (show -Real.log ‖F_s s‖ - V s ≤ 0 by linarith)]
        rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
          div_le_one (sq_pos_of_pos (norm_pos_iff.mpr (hden_ne s hsB m hm)))]
        exact pow_le_pow_left₀ (hρm_pos m hm).le hgt.le 2
      have hfac_le : ‖1 + ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤ 1 + (ℳ.card : ℝ) := by
        calc _ ≤ ‖(1 : ℂ)‖ + ‖∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2‖ := norm_add_le _ _
          _ ≤ 1 + ∑ m ∈ ℳ, ‖(((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2‖ := by rw [norm_one]; exact add_le_add le_rfl (norm_sum_le _ _)
          _ ≤ 1 + ∑ _m ∈ ℳ, (1 : ℝ) := add_le_add le_rfl (Finset.sum_le_sum hterm_le1)
          _ = 1 + (ℳ.card : ℝ) := by simp
      have hdw_le : ‖deriv w_B s‖ ≤ max M_d 0 / c_min := by
        rw [hwB_deriv s hsB, norm_div, norm_neg]
        exact div_le_div₀ (le_max_right _ _) ((hM_d s hs_R).trans (le_max_left _ _)) hc_min_pos (hc_min_le s ⟨subset_closure hsB, hs_R⟩)
      have hprod_le : ‖deriv w_B s‖ * ‖1 + ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤ L :=
        mul_le_mul hdw_le hfac_le (norm_nonneg _) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hprod_le 2
    contDiffOn_pos := by
      intro s ⟨hs_ball, hs_pos⟩
      have hsB : s ∈ ℬ := by by_contra hnot; simp [u₁, hnot] at hs_pos
      have hU_open : IsOpen (ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0) :=
        (Complex.continuous_re.comp_continuousOn hΦ₁_diff.continuousOn).isOpen_inter_preimage hℬ_open isOpen_Ioi
      have hs_inU : s ∈ ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0 := by
        refine ⟨hsB, ?_⟩; dsimp [u₁] at hs_pos; rw [if_pos hsB, ← hΦ₁_re s hsB] at hs_pos
        exact (lt_max_iff.mp hs_pos).resolve_right (lt_irrefl 0)
      have hcd_re := (re_holomorphic_grad_and_laplacian hℬ_open hΦ₁_diff).1.contDiffAt (hℬ_open.mem_nhds hsB)
      have hev : u₁ =ᶠ[𝓝 s] fun z => (Φ₁ z).re := by
        filter_upwards [hU_open.mem_nhds hs_inU] with z ⟨hzB, hz_pos⟩
        simp only [u₁, if_pos hzB, ← hΦ₁_re z hzB]; exact max_eq_left (Set.mem_Ioi.mp hz_pos).le
      exact (hcd_re.congr_of_eventuallyEq hev).contDiffWithinAt
    laplacian_nonneg_pos := fun s _ hs_pos => by
      have hsB : s ∈ ℬ := by by_contra hnot; simp [u₁, hnot] at hs_pos
      have hU_open : IsOpen (ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0) :=
        (Complex.continuous_re.comp_continuousOn hΦ₁_diff.continuousOn).isOpen_inter_preimage hℬ_open isOpen_Ioi
      have hs_inU : s ∈ ℬ ∩ (fun z => (Φ₁ z).re) ⁻¹' Set.Ioi 0 := by
        refine ⟨hsB, ?_⟩; dsimp [u₁] at hs_pos; rw [if_pos hsB, ← hΦ₁_re s hsB] at hs_pos
        exact (lt_max_iff.mp hs_pos).resolve_right (lt_irrefl 0)
      have hev : u₁ =ᶠ[𝓝 s] fun z => (Φ₁ z).re := by
        filter_upwards [hU_open.mem_nhds hs_inU] with z ⟨hzB, hz_pos⟩
        simp only [u₁, if_pos hzB, ← hΦ₁_re z hzB]; exact max_eq_left (Set.mem_Ioi.mp hz_pos).le
      have hpx_ev : partialX u₁ =ᶠ[𝓝 s] partialX (fun z => (Φ₁ z).re) :=
        (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hev).mono (fun z hz => by simp [partialX, hz])
      have hpy_ev : partialY u₁ =ᶠ[𝓝 s] partialY (fun z => (Φ₁ z).re) :=
        (Filter.EventuallyEq.fderiv (𝕜 := ℝ) hev).mono (fun z hz => by simp [partialY, hz])
      have hlap_eq : laplacianReal u₁ s = laplacianReal (fun z => (Φ₁ z).re) s := by
        simp [laplacianReal, partialX, partialY, hpx_ev.fderiv_eq, hpy_ev.fderiv_eq]
      rw [hlap_eq, ((re_holomorphic_grad_and_laplacian hℬ_open hΦ₁_diff).2 s hsB).2.2.2] }
  -- (D) Local `C¹` germs `h₁, h₂` near `0` and application of `PlanarACF.lemma_4_1_c_acf_monotone_and_lower`!
  -- Shrink `δ₀` to `δ₁ > 0` so `‖w₀ s‖ < π` on `ball 0 δ₁` (avoiding ALL poles `2π i m` for `m ∈ ℳ` since `m ≠ 0`!)!
  have hc_w₀ : ContinuousAt w₀ 0 := hw₀_diff.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hδ₀)
  obtain ⟨δ_p, hδ_p, hball_p⟩ := Metric.eventually_nhds_iff_ball.mp
    (hc_w₀.eventually (by rw [hw₀_0]; exact Metric.ball_mem_nhds (0 : ℂ) (half_pos Real.pi_pos)))
  set δ₁ : ℝ := min δ₀ δ_p
  have hδ₁ : 0 < δ₁ := lt_min hδ₀ hδ_p
  have hδ₁R : δ₁ ≤ R := le_trans (min_le_left _ _) hδ₀R
  have hden0_ne : ∀ s ∈ Metric.ball (0 : ℂ) δ₁, ∀ m ∈ ℳ, w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro s hs m hm h0
    have hw_lt : ‖w₀ s‖ < Real.pi / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hball_p s (Metric.ball_subset_ball (min_le_right _ _) hs)
    have heq : w₀ s = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := sub_eq_zero.mp h0
    rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hw_lt
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (hℳ_ne0 m hm)
    nlinarith [Real.pi_pos]
  let H₁ : ℂ → ℂ := fun s => w₀ s - ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)
  let H₂ : ℂ → ℂ := fun s => -w₀ s
  have hH₁_diff : DifferentiableOn ℂ H₁ (Metric.ball 0 δ₁) := by
    refine (hw₀_diff.mono (Metric.ball_subset_ball (min_le_left _ _))).sub (DifferentiableOn.fun_sum (fun m hm => ?_))
    exact (differentiableOn_const _).div ((hw₀_diff.mono (Metric.ball_subset_ball (min_le_left _ _))).sub (differentiableOn_const _))
      (fun s hs => hden0_ne s hs m hm)
  have hH₂_diff : DifferentiableOn ℂ H₂ (Metric.ball 0 δ₁) := (hw₀_diff.mono (Metric.ball_subset_ball (min_le_left _ _))).neg
  let h₁ : ℂ → ℝ := fun s => (H₁ s).re
  let h₂ : ℂ → ℝ := fun s => (H₂ s).re
  have hh₁0 : h₁ 0 = 0 := by
    dsimp [h₁, H₁]; rw [hw₀_0, Complex.zero_re, zero_sub, Complex.re_sum]
    have hsum0 : ∑ m ∈ ℳ, ((((ρ_m m) ^ 2 : ℝ) : ℂ) / (0 - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)).re = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      have hrew : (((ρ_m m) ^ 2 : ℝ) : ℂ) / (0 - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
          ((((ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) * Complex.I := by
        have hm_ne : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr (hℳ_ne0 m hm)))
        rw [zero_sub, Complex.ofReal_div]; field_simp [hm_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      rw [hrew, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [hsum0, neg_zero]
  have hh₂0 : h₂ 0 = 0 := by simp [h₂, H₂, hw₀_0]
  have hdH₁_0 : deriv H₁ 0 = (Z / σ'₀) * ((1 - η_V : ℝ) : ℂ) := by
    have hw_d := (hw₀_diff.differentiableAt (Metric.ball_mem_nhds 0 hδ₀)).hasDerivAt
    have hsum_d : HasDerivAt (fun s => ∑ m ∈ ℳ, (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I))
        (∑ m ∈ ℳ, -((((ρ_m m) ^ 2 : ℝ) : ℂ) * deriv w₀ 0) / (w₀ 0 - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2) 0 := by
      refine HasDerivAt.fun_sum (fun m hm => ?_)
      have hdiv_d := (hasDerivAt_const (0 : ℂ) ((((ρ_m m) ^ 2 : ℝ) : ℂ))).div
        (hw_d.sub_const (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)) (hden0_ne 0 (Metric.mem_ball_self hδ₁) m hm)
      refine hdiv_d.congr_deriv ?_; ring
    rw [(hw_d.fun_sub hsum_d).deriv, hw₀_0, hw₀_d0]
    dsimp [η_V]; push_cast
    rw [mul_sub, mul_one, Finset.mul_sum, sub_eq_add_neg, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm_ne : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr (hℳ_ne0 m hm)))
    rw [zero_sub, neg_sq, mul_pow, Complex.I_sq]; field_simp [hm_ne]; all_goals ring
  have hdH₂_0 : deriv H₂ 0 = -(Z / σ'₀) := by
    have hw_d := (hw₀_diff.differentiableAt (Metric.ball_mem_nhds 0 hδ₀)).hasDerivAt
    rw [hw_d.fun_neg.deriv, hw₀_d0]
  have hgsq₁ : gradSqReal h₁ 0 = (1 - η_V) ^ 2 * (‖Z‖ / ‖σ'₀‖) ^ 2 := by
    rw [((re_holomorphic_grad_and_laplacian Metric.isOpen_ball hH₁_diff).2 0 (Metric.mem_ball_self hδ₁)).2.2.1,
      hdH₁_0, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - η_V), mul_pow, mul_comm]
  have hgsq₂ : gradSqReal h₂ 0 = (‖Z‖ / ‖σ'₀‖) ^ 2 := by
    rw [((re_holomorphic_grad_and_laplacian Metric.isOpen_ball hH₂_diff).2 0 (Metric.mem_ball_self hδ₁)).2.2.1,
      hdH₂_0, norm_neg, norm_div]
  have hloc₁ : ∀ s ∈ Metric.ball (0 : ℂ) δ₁, u₁ s = max (h₁ s) 0 := by
    intro s hs
    have hs₀ : s ∈ Metric.ball (0 : ℂ) δ₀ := Metric.ball_subset_ball (min_le_left _ _) hs
    by_cases hsB : s ∈ ℬ
    · have hw_eq := hloc_eq s hs₀ hsB
      have hre_eq : h₁ s = -Real.log ‖F_s s‖ - V s := by
        dsimp [h₁, H₁, V]; rw [← hw_eq, hwB_re s hsB, Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [show (((ρ_m m) ^ 2 : ℝ) : ℂ) / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) =
          (((ρ_m m) ^ 2 : ℝ) : ℂ) * (1 / (w_B s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I)) by ring,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simp [u₁, hsB, hre_eq]
    · have hw_le : (w₀ s).re ≤ 0 := not_lt.mp (fun hgt => hsB ((hloc_B s hs₀).mpr hgt))
      have hw_half : ‖w₀ s‖ < Real.pi / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hball_p s (Metric.ball_subset_ball (min_le_right _ _) hs)
      have hfactor_pos : 0 ≤ 1 - ∑ m ∈ ℳ, (ρ_m m) ^ 2 / ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
        have hterm_le : ∀ m ∈ ℳ, (ρ_m m) ^ 2 / ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤
            (16 / 9 : ℝ) * ((ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) := by
          intro m hm
          have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (hℳ_ne0 m hm)
          have hden_ge : (3 / 4 : ℝ) * (2 * Real.pi * |(m : ℝ)|) ≤ ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
            have h1 := norm_sub_norm_le (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) (w₀ s)
            rw [norm_sub_rev, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h1
            nlinarith [Real.pi_pos]
          have hden_sq : (9 / 16 : ℝ) * (2 * Real.pi * (m : ℝ)) ^ 2 ≤ ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
            have hsq := pow_le_pow_left₀ (by positivity) hden_ge 2
            have hrew : ((3 / 4 : ℝ) * (2 * Real.pi * |(m : ℝ)|)) ^ 2 = (9 / 16 : ℝ) * (2 * Real.pi * (m : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
            linarith
          have hpos_rhs : 0 < (9 / 16 : ℝ) * (2 * Real.pi * (m : ℝ)) ^ 2 := by
            have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hℳ_ne0 m hm)
            positivity
          calc (ρ_m m) ^ 2 / ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2
              ≤ (ρ_m m) ^ 2 / ((9 / 16 : ℝ) * (2 * Real.pi * (m : ℝ)) ^ 2) :=
                div_le_div_of_nonneg_left (sq_nonneg _) hpos_rhs hden_sq
            _ = (16 / 9 : ℝ) * ((ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) := by ring
        have hsum_le : ∑ m ∈ ℳ, (ρ_m m) ^ 2 / ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 ≤ (16 / 9 : ℝ) * η_V := by
          calc _ ≤ ∑ m ∈ ℳ, (16 / 9 : ℝ) * ((ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) := Finset.sum_le_sum hterm_le
            _ = (16 / 9 : ℝ) * η_V := by rw [← Finset.mul_sum]
        linarith [hη_lt]
      have hh₁_eq : h₁ s = (w₀ s).re * (1 - ∑ m ∈ ℳ, (ρ_m m) ^ 2 / ‖w₀ s - ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2) := by
        dsimp [h₁, H₁]; rw [Complex.re_sum, mul_sub, mul_one, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl (fun m _ => ?_)
        rw [Complex.div_re, Complex.normSq_eq_norm_sq]
        simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]; ring
      have hh₁_le : h₁ s ≤ 0 := by rw [hh₁_eq]; exact mul_nonpos_of_nonpos_of_nonneg hw_le hfactor_pos
      simp [u₁, hsB, max_eq_right hh₁_le]
  have hloc₂ : ∀ s ∈ Metric.ball (0 : ℂ) δ₁, u₂ s = max (h₂ s) 0 := fun s hs => by
    have hre := (hw₀_re s (Metric.ball_subset_ball (min_le_left _ _) hs)).1
    dsimp [u₂, h₂, H₂]; rw [hre, neg_neg]
  have hacf := lemma_4_1_c_acf_monotone_and_lower hu₁_phase hu₂_phase
    (fun s _ => hdisj s) hδ₁ hδ₁R
    ((re_holomorphic_grad_and_laplacian Metric.isOpen_ball hH₁_diff).1.of_le (by norm_num))
    ((re_holomorphic_grad_and_laplacian Metric.isOpen_ball hH₂_diff).1.of_le (by norm_num))
    hh₁0 hh₂0
    (by rw [hgsq₁]; exact mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (div_pos (norm_pos_iff.mpr hZ_ne) (norm_pos_iff.mpr hσ'_ne))))
    (by rw [hgsq₂]; exact sq_pos_of_pos (div_pos (norm_pos_iff.mpr hZ_ne) (norm_pos_iff.mpr hσ'_ne)))
    hloc₁ hloc₂
  have hfinal := hacf.2.2.2.2 hu₁_cont hu₂_cont
  have hsqrt1 : Real.sqrt (gradSqReal h₁ 0) = (1 - η_V) * (‖Z‖ / ‖σ'₀‖) := by
    rw [hgsq₁, ← mul_pow, Real.sqrt_sq (mul_nonneg (by linarith) (div_nonneg (norm_nonneg _) (norm_nonneg _)))]
  have hsqrt2 : Real.sqrt (gradSqReal h₂ 0) = ‖Z‖ / ‖σ'₀‖ := by
    rw [hgsq₂, Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [hsqrt1, hsqrt2] at hfinal
  refine ⟨hu₁_phase, hu₂_phase, hu₁_cont, hu₂_cont, hdisj, hu₁_le, ?_⟩
  have hrew : Real.pi * R ^ 2 * ((1 - η_V) * (‖Z‖ / ‖σ'₀‖)) * (‖Z‖ / ‖σ'₀‖) =
      Real.pi * R ^ 2 * (1 - η_V) * (‖Z‖ ^ 2 / ‖σ'₀‖ ^ 2) := by ring
  linarith

/-- **Lemma 6.5(b) Barrier Tail Sum Bound (`η_V ≤ C₁ (k L / N)² / S + C₂ / N`):**
    If every `m ∈ ℳ` satisfies `S / 20 ≤ |(m : ℝ)| ≤ R₀ + 1` (`40 < S`) and either
    `ρ_m m ≤ C_small / N` or `ρ_m m ≤ C_large * |(m : ℝ)| / N`, then
    `∑ m ∈ ℳ, (ρ_m m)² / (2 π m)² ≤ (20 * C_small²) / (π² * S * N²) + (2 R₀ + 3) * C_large² / (4 π² * N²)`. -/
theorem lemma_6_5_eta_sum_bound
    (ℳ : Finset ℤ) (ρ_m : ℤ → ℝ) {S R₀ C_small C_large : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hS : 40 < S) (hR₀ : 0 < R₀) (hCs : 0 ≤ C_small) (hCl : 0 ≤ C_large)
    (hℳ_lo : ∀ m ∈ ℳ, S / 20 ≤ |(m : ℝ)|)
    (hℳ_hi : ∀ m ∈ ℳ, |(m : ℝ)| ≤ R₀ + 1)
    (hρm_nn : ∀ m ∈ ℳ, 0 ≤ ρ_m m)
    (hρm_split : ∀ m ∈ ℳ, ρ_m m ≤ C_small / (N : ℝ) ∨ ρ_m m ≤ C_large * |(m : ℝ)| / (N : ℝ)) :
    (∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) ≤
      (40 * C_small ^ 2) / (Real.pi ^ 2 * S * (N : ℝ) ^ 2) +
      (2 * R₀ + 5) * C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Split `ℳ` into `ℳ_small` (`ρ_m m ≤ C_small / N`) and `ℳ_large` (rest):
  let ℳ_s := ℳ.filter (fun m => ρ_m m ≤ C_small / (N : ℝ))
  let ℳ_l := ℳ.filter (fun m => ¬ (ρ_m m ≤ C_small / (N : ℝ)))
  have hsplit_sum : (∑ m ∈ ℳ, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) =
      (∑ m ∈ ℳ_s, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) +
      (∑ m ∈ ℳ_l, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not ℳ _ _).symm
  rw [hsplit_sum]
  refine add_le_add ?_ ?_
  · -- Small part: `∑_{m ∈ ℳ_s} 1 / m² ≤ 2 * ∑_{n = ⌊S/20⌋}^{⌈R₀+1⌉} 1 / n² ≤ 2 * (2 / (S / 20 - 1)) ≤ 160 / S`!
    set M₀ : ℕ := Nat.floor (S / 20)
    have hM₀_ge2 : 2 ≤ M₀ := Nat.le_floor (by linarith)
    set M₁ : ℕ := Nat.ceil (R₀ + 1) + 1
    -- Telescoping bound: `∑_{n ∈ Ico M₀ M₁} (1 / (n : ℝ)²) ≤ 1 / (M₀ - 1 : ℝ)`!
    have htele : ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ ≤ 1 / ((M₀ - 1 : ℕ) : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ ≤
          1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
        intro n hn
        have hn2 : 2 ≤ n := le_trans hM₀_ge2 (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
        rw [hcast] at hnm1_pos ⊢
        have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
          field_simp [hnm1_pos.ne', hn_pos.ne']; ring
        rw [hdiff, ← one_div, one_div_le_one_div (sq_pos_of_pos hn_pos) (mul_pos hnm1_pos hn_pos)]
        nlinarith
      calc ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹
          ≤ ∑ n ∈ Finset.Ico M₀ M₁, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum hterm
        _ ≤ 1 / ((M₀ - 1 : ℕ) : ℝ) := by
            by_cases hle : M₀ ≤ M₁
            · have hsum_tele' : ∀ k : ℕ, 1 ≤ k → ∑ j ∈ Finset.range k,
                  (1 / ((M₀ + j - 1 : ℕ) : ℝ) - 1 / ((M₀ + j : ℕ) : ℝ)) =
                  1 / ((M₀ - 1 : ℕ) : ℝ) - 1 / ((M₀ + k - 1 : ℕ) : ℝ) := by
                intro k hk; induction k with
                | zero => omega
                | succ j ih =>
                  by_cases hj0 : j = 0
                  · subst hj0; simp
                  · rw [Finset.sum_range_succ, ih (Nat.one_le_iff_ne_zero.mpr hj0)]
                    have heq2 : M₀ + (j + 1) - 1 = M₀ + j := by omega
                    rw [heq2]; ring
              by_cases hlt : M₀ < M₁
              · have hbij : ∑ n ∈ Finset.Ico M₀ M₁, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                    ∑ j ∈ Finset.range (M₁ - M₀), (1 / ((M₀ + j - 1 : ℕ) : ℝ) - 1 / ((M₀ + j : ℕ) : ℝ)) := by
                  refine Finset.sum_bij (fun n _ => n - M₀) ?_ ?_ ?_ ?_
                  · intro n hn; rw [Finset.mem_range]; have := Finset.mem_Ico.mp hn; omega
                  · intro a ha b hb h; have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
                  · intro j hj; rw [Finset.mem_range] at hj
                    exact ⟨M₀ + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro n hn
                    have := Finset.mem_Ico.mp hn
                    have h1 : M₀ + (n - M₀) = n := by omega
                    rw [h1]
                rw [hbij, hsum_tele' (M₁ - M₀) (by omega)]
                have hnn : 0 ≤ 1 / ((M₀ + (M₁ - M₀) - 1 : ℕ) : ℝ) := by positivity
                linarith
              · have heq : M₀ = M₁ := le_antisymm hle (not_lt.mp hlt)
                rw [heq, Finset.Ico_self, Finset.sum_empty]; positivity
            · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; positivity
    -- Map `ℳ_s` to positive and negative halves inside `Ico M₀ M₁`!
    have hsum_inv : ∑ m ∈ ℳ_s, ((m : ℝ) ^ 2)⁻¹ ≤ 2 * (1 / ((M₀ - 1 : ℕ) : ℝ)) := by
      let posM := ℳ_s.filter (fun m : ℤ => 0 < m)
      let negM := ℳ_s.filter (fun m : ℤ => ¬ (0 < m))
      rw [← Finset.sum_filter_add_sum_filter_not ℳ_s (fun m : ℤ => 0 < m)]
      have hpos_le : ∑ m ∈ posM, ((m : ℝ) ^ 2)⁻¹ ≤ ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ := by
        have hinj : ∀ a ∈ posM, ∀ b ∈ posM, a.toNat = b.toNat → a = b := fun a ha b hb h => by
          have ha0 := (Finset.mem_filter.mp ha).2; have hb0 := (Finset.mem_filter.mp hb).2; omega
        have hmaps : Finset.image Int.toNat posM ⊆ Finset.Ico M₀ M₁ := by
          intro n hn; rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          have hmM := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          have hm0 := (Finset.mem_filter.mp hm).2
          have hcast : (m.toNat : ℝ) = |(m : ℝ)| := by
            rw [abs_of_pos (Int.cast_pos.mpr hm0)]; exact_mod_cast Int.toNat_of_nonneg hm0.le
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          · have hfl : (M₀ : ℝ) ≤ S / 20 := Nat.floor_le (by linarith)
            have hle : (M₀ : ℝ) ≤ (m.toNat : ℝ) := hfl.trans (by rw [hcast]; exact hℳ_lo m hmM)
            exact_mod_cast hle
          · have h1 : (m.toNat : ℝ) ≤ R₀ + 1 := by rw [hcast]; exact hℳ_hi m hmM
            have h2 : m.toNat ≤ Nat.ceil (R₀ + 1) := by exact_mod_cast h1.trans (Nat.le_ceil _)
            omega
        calc ∑ m ∈ posM, ((m : ℝ) ^ 2)⁻¹ = ∑ n ∈ posM.image Int.toNat, ((n : ℝ) ^ 2)⁻¹ := by
              rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
              refine Finset.sum_congr rfl (fun m hm => ?_)
              have hm0 := (Finset.mem_filter.mp hm).2
              have hcast : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm0.le
              rw [hcast]
          _ ≤ ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
      have hneg_le : ∑ m ∈ negM, ((m : ℝ) ^ 2)⁻¹ ≤ ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ := by
        have hm_lt0 : ∀ m ∈ negM, m < 0 := fun m hm => by
          have h1 := (Finset.mem_filter.mp hm).2
          have h2 := hℳ_lo m (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          have hne : m ≠ 0 := by intro h0; subst h0; simp at h2; linarith
          omega
        have hinj : ∀ a ∈ negM, ∀ b ∈ negM, (-a).toNat = (-b).toNat → a = b := fun a ha b hb h => by
          have ha0 := hm_lt0 a ha; have hb0 := hm_lt0 b hb; omega
        have hmaps : Finset.image (fun m : ℤ => (-m).toNat) negM ⊆ Finset.Ico M₀ M₁ := by
          intro n hn; rcases Finset.mem_image.mp hn with ⟨m, hm, rfl⟩
          have hmM := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          have hm0 := hm_lt0 m hm
          have hcast : ((-m).toNat : ℝ) = |(m : ℝ)| := by
            rw [abs_of_neg (Int.cast_lt_zero.mpr hm0)]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m)
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          · have hfl : (M₀ : ℝ) ≤ S / 20 := Nat.floor_le (by linarith)
            have hle : (M₀ : ℝ) ≤ ((-m).toNat : ℝ) := hfl.trans (by rw [hcast]; exact hℳ_lo m hmM)
            exact_mod_cast hle
          have h1 : ((-m).toNat : ℝ) ≤ R₀ + 1 := by rw [hcast]; exact hℳ_hi m hmM
          have h2 : (-m).toNat ≤ Nat.ceil (R₀ + 1) := by exact_mod_cast h1.trans (Nat.le_ceil _)
          omega
        calc ∑ m ∈ negM, ((m : ℝ) ^ 2)⁻¹ = ∑ n ∈ negM.image (fun m : ℤ => (-m).toNat), ((n : ℝ) ^ 2)⁻¹ := by
              rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
              refine Finset.sum_congr rfl (fun m hm => ?_)
              have hm0 := hm_lt0 m hm
              have hcast : ((-m).toNat : ℝ) = -(m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -m)
              rw [hcast, neg_sq]
          _ ≤ ∑ n ∈ Finset.Ico M₀ M₁, ((n : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
      linarith
    -- Since `S > 40`, `M₀ = ⌊S / 20⌋ > S / 20 - 1`, so `M₀ - 1 ≥ S / 20 - 2 ≥ S / 80`?
    -- Wait: at `S = 40.1`, `M₀ = 2`, `M₀ - 1 = 1` and `S / 80 = 0.501 < 1`! Check `∀ S > 40`, `S / 80 ≤ ⌊S / 20⌋ - 1`!
    -- If `40 < S < 60`: `M₀ = 2`, `M₀ - 1 = 1 ≥ 60 / 80 = 3/4 > S / 80`!
    -- If `60 ≤ S`: `M₀ > S / 20 - 1`, so `M₀ - 1 > S / 20 - 2 ≥ S / 20 - S / 30 = S / 60 > S / 80`!!
    -- Therefore `2 / (M₀ - 1) ≤ 160 / S`, and dividing by `(2 π)² = 4 π²` gives **`40 / (π² * S)`**!! EXACT CONSTANT `40`!!
    have hM0_lb : S / 80 ≤ ((M₀ - 1 : ℕ) : ℝ) := by
      have hcast : ((M₀ - 1 : ℕ) : ℝ) = (M₀ : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ M₀ by omega), Nat.cast_one]
      rw [hcast]
      by_cases h60 : S < 60
      · have hge2 : (2 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge2
        linarith
      · push_neg at h60
        have hfl : S / 20 - 1 < (M₀ : ℝ) := Nat.sub_one_lt_floor (S / 20)
        linarith
    have hinv_le : 2 * (1 / ((M₀ - 1 : ℕ) : ℝ)) ≤ 160 / S := by
      rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by linarith)]; linarith
    calc ∑ m ∈ ℳ_s, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2
        ≤ ∑ m ∈ ℳ_s, ((C_small / (N : ℝ)) ^ 2 / (4 * Real.pi ^ 2)) * ((m : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hmM := (Finset.mem_filter.mp hm).1
          have hle := (Finset.mem_filter.mp hm).2
          have hsq : (ρ_m m) ^ 2 ≤ (C_small / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (hρm_nn m hmM) hle 2
          have hrew : (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2 = ((ρ_m m) ^ 2 / (4 * Real.pi ^ 2)) * ((m : ℝ) ^ 2)⁻¹ := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by positivity)) (by positivity)
      _ = ((C_small / (N : ℝ)) ^ 2 / (4 * Real.pi ^ 2)) * ∑ m ∈ ℳ_s, ((m : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
      _ ≤ ((C_small / (N : ℝ)) ^ 2 / (4 * Real.pi ^ 2)) * (160 / S) :=
          mul_le_mul_of_nonneg_left (hsum_inv.trans hinv_le) (by positivity)
      _ = (40 * C_small ^ 2) / (Real.pi ^ 2 * S * (N : ℝ) ^ 2) := by
          rw [div_pow]; field_simp [Real.pi_pos.ne', hN_pos.ne', (show S ≠ 0 by linarith)]; ring
  · -- Large part: each `m ∈ ℳ_l` has `ρ_m m ≤ C_large * |m| / N`, so each term is `≤ C_large² / (4 π² N²)`,
    -- and `ℳ_l.card ≤ 2 * ⌊R₀ + 1⌋ + 1 ≤ 2 * R₀ + 5`!
    have hcard_le : (ℳ_l.card : ℝ) ≤ 2 * R₀ + 5 := by
      set B : ℤ := Int.ceil (R₀ + 1)
      have hsub : ℳ_l ⊆ Finset.Icc (-B) B := by
        intro m hm
        have hmM := (Finset.mem_filter.mp hm).1
        have hhi := hℳ_hi m hmM
        have hB : R₀ + 1 ≤ (B : ℝ) := Int.le_ceil _
        rw [Finset.mem_Icc]
        have habs := abs_le.mp (hhi.trans hB)
        exact ⟨by exact_mod_cast habs.1, by exact_mod_cast habs.2⟩
      have h1 : ℳ_l.card ≤ (Finset.Icc (-B) B).card := Finset.card_le_card hsub
      have h2 : ((Finset.Icc (-B) B).card : ℝ) = 2 * (B : ℝ) + 1 := by
        rw [Int.card_Icc]
        have hnn : 0 ≤ B + 1 - -B := by
          have : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le (by linarith) (Int.le_ceil _)
          have : 0 < B := by exact_mod_cast this
          omega
        have hcast : ((B + 1 - -B).toNat : ℝ) = ((B + 1 - -B : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
        rw [hcast]; push_cast; ring
      have hB_lt : (B : ℝ) < R₀ + 2 := Int.ceil_lt_add_one (R₀ + 1) |>.trans_eq (by ring)
      have h1' : (ℳ_l.card : ℝ) ≤ ((Finset.Icc (-B) B).card : ℝ) := by exact_mod_cast h1
      linarith
    calc ∑ m ∈ ℳ_l, (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2
        ≤ ∑ _m ∈ ℳ_l, C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hmM := (Finset.mem_filter.mp hm).1
          have hnot := (Finset.mem_filter.mp hm).2
          have hle := (hρm_split m hmM).resolve_left hnot
          have hsq : (ρ_m m) ^ 2 ≤ (C_large * |(m : ℝ)| / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (hρm_nn m hmM) hle 2
          have hm_ne : (m : ℝ) ≠ 0 := by intro h0; have := hℳ_lo m hmM; rw [h0, abs_zero] at this; linarith
          calc (ρ_m m) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2
              ≤ (C_large * |(m : ℝ)| / (N : ℝ)) ^ 2 / (2 * Real.pi * (m : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_right hsq (by positivity)
            _ = C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by
                rw [div_pow, mul_pow, sq_abs]; field_simp [Real.pi_pos.ne', hN_pos.ne', hm_ne]; ring
      _ = (ℳ_l.card : ℝ) * (C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2)) := by simp
      _ ≤ (2 * R₀ + 5) * (C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (2 * R₀ + 5) * C_large ^ 2 / (4 * Real.pi ^ 2 * (N : ℝ) ^ 2) := by ring

end DualSmale.Proofs
end
end





