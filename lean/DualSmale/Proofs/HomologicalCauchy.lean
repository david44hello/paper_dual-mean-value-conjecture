/-
DualSmale — Axis-aligned polygonal integrals, winding number, Dixon's 1971 proof of Cauchy's
theorem, global holomorphic primitives/square roots, and the Maximum-Modulus no-holes criterion
for the planar Riemann mapping theorem.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Proofs.RiemannMappingFull
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open Complex Filter Metric Set Topology MeasureTheory Polynomial
open scoped Topology BigOperators Interval Classical

/-! ### Part 1: Axis-Aligned Polygonal Paths and Line Integrals -/

/-- A single axis-aligned segment in `ℂ`: either horizontal (`im` fixed) or vertical (`re` fixed). -/
inductive AxisSeg where
  | horiz (a b y : ℝ) : AxisSeg
  | vert (x a b : ℝ) : AxisSeg

/-- Start point of an axis-aligned segment. -/
def AxisSeg.start : AxisSeg → ℂ
  | .horiz a _ y => (a : ℂ) + (y : ℂ) * I
  | .vert x a _ => (x : ℂ) + (a : ℂ) * I

/-- End point of an axis-aligned segment. -/
def AxisSeg.stop : AxisSeg → ℂ
  | .horiz _ b y => (b : ℂ) + (y : ℂ) * I
  | .vert x _ b => (x : ℂ) + (b : ℂ) * I

/-- Reversal of an axis-aligned segment. -/
def AxisSeg.rev : AxisSeg → AxisSeg
  | .horiz a b y => .horiz b a y
  | .vert x a b => .vert x b a

/-- Trace (compact image in `ℂ`) of an axis-aligned segment. -/
def AxisSeg.trace : AxisSeg → Set ℂ
  | .horiz a b y => (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) '' [[a, b]]
  | .vert x a b => (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) '' [[a, b]]

/-- Length `|b - a|` of an axis-aligned segment. -/
def AxisSeg.len : AxisSeg → ℝ
  | .horiz a b _ => |b - a|
  | .vert _ a b => |b - a|

/-- Complex line integral along an axis-aligned segment. -/
def AxisSeg.integral (s : AxisSeg) (f : ℂ → ℂ) : ℂ :=
  match s with
  | .horiz a b y => ∫ t in a..b, f ((t : ℂ) + (y : ℂ) * I)
  | .vert x a b => I * ∫ t in a..b, f ((x : ℂ) + (t : ℂ) * I)

lemma AxisSeg.isCompact_trace (s : AxisSeg) : IsCompact s.trace := by
  cases s with
  | horiz a b y =>
    exact isCompact_uIcc.image (by fun_prop)
  | vert x a b =>
    exact isCompact_uIcc.image (by fun_prop)

lemma AxisSeg.start_mem_trace (s : AxisSeg) : s.start ∈ s.trace := by
  cases s with
  | horiz a b y => exact ⟨a, left_mem_uIcc, rfl⟩
  | vert x a b => exact ⟨a, left_mem_uIcc, rfl⟩

lemma AxisSeg.stop_mem_trace (s : AxisSeg) : s.stop ∈ s.trace := by
  cases s with
  | horiz a b y => exact ⟨b, right_mem_uIcc, rfl⟩
  | vert x a b => exact ⟨b, right_mem_uIcc, rfl⟩

lemma AxisSeg.trace_rev (s : AxisSeg) : s.rev.trace = s.trace := by
  cases s <;> simp [AxisSeg.rev, AxisSeg.trace, uIcc_comm]

lemma AxisSeg.integral_rev (s : AxisSeg) (f : ℂ → ℂ) :
    s.rev.integral f = -s.integral f := by
  cases s with
  | horiz a b y =>
    simp only [AxisSeg.rev, AxisSeg.integral]
    exact intervalIntegral.integral_symm a b
  | vert x a b =>
    simp only [AxisSeg.rev, AxisSeg.integral]
    rw [intervalIntegral.integral_symm a b, mul_neg]

lemma AxisSeg.integral_add (s : AxisSeg) {f g : ℂ → ℂ}
    (hf : ContinuousOn f s.trace) (hg : ContinuousOn g s.trace) :
    s.integral (fun w => f w + g w) = s.integral f + s.integral g := by
  cases s with
  | horiz a b y =>
    have h1 : ContinuousOn (fun t : ℝ => f ((t : ℂ) + (y : ℂ) * I)) [[a, b]] :=
      hf.comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)
    have h2 : ContinuousOn (fun t : ℝ => g ((t : ℂ) + (y : ℂ) * I)) [[a, b]] :=
      hg.comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)
    exact intervalIntegral.integral_add h1.intervalIntegrable h2.intervalIntegrable
  | vert x a b =>
    have h1 : ContinuousOn (fun t : ℝ => f ((x : ℂ) + (t : ℂ) * I)) [[a, b]] :=
      hf.comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)
    have h2 : ContinuousOn (fun t : ℝ => g ((x : ℂ) + (t : ℂ) * I)) [[a, b]] :=
      hg.comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)
    simp only [AxisSeg.integral, intervalIntegral.integral_add h1.intervalIntegrable h2.intervalIntegrable, mul_add]

lemma AxisSeg.integral_const_mul (s : AxisSeg) (c : ℂ) (f : ℂ → ℂ) :
    s.integral (fun w => c * f w) = c * s.integral f := by
  cases s with
  | horiz a b y =>
    simpa [AxisSeg.integral] using intervalIntegral.integral_const_mul c (fun t : ℝ => f ((t : ℂ) + (y : ℂ) * I))
  | vert x a b =>
    simp only [AxisSeg.integral, intervalIntegral.integral_const_mul]; ring

lemma AxisSeg.integral_sub (s : AxisSeg) {f g : ℂ → ℂ}
    (hf : ContinuousOn f s.trace) (hg : ContinuousOn g s.trace) :
    s.integral (fun w => f w - g w) = s.integral f - s.integral g := by
  have hneg : ContinuousOn (fun w => (-1 : ℂ) * g w) s.trace := continuousOn_const.mul hg
  have h := s.integral_add hf hneg
  rw [s.integral_const_mul] at h
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

lemma AxisSeg.norm_integral_le (s : AxisSeg) {f : ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ w ∈ s.trace, ‖f w‖ ≤ M) :
    ‖s.integral f‖ ≤ M * s.len := by
  cases s with
  | horiz a b y =>
    simpa [AxisSeg.integral, AxisSeg.len] using
      intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht =>
        hbound _ ⟨t, Set.uIoc_subset_uIcc ht, rfl⟩)
  | vert x a b =>
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun t : ℝ => f ((x : ℂ) + (t : ℂ) * I)) (C := M)
      (fun t ht => hbound _ ⟨t, Set.uIoc_subset_uIcc ht, rfl⟩)
    simpa [AxisSeg.integral, AxisSeg.len, norm_mul, Complex.norm_I] using h

/-- Fundamental Theorem of Calculus along an axis-aligned segment for a complex-differentiable `F`. -/
lemma AxisSeg.integral_deriv_eq_sub (s : AxisSeg) {F F' : ℂ → ℂ}
    (hF : ∀ w ∈ s.trace, HasDerivAt F (F' w) w) (hF' : ContinuousOn F' s.trace) :
    s.integral F' = F s.stop - F s.start := by
  cases s with
  | horiz a b y =>
    have hderiv : ∀ t ∈ [[a, b]],
        HasDerivAt (fun t : ℝ => F ((t : ℂ) + (y : ℂ) * I)) (F' ((t : ℂ) + (y : ℂ) * I)) t := by
      intro t ht
      have h1 : HasDerivAt (fun z : ℂ => z + (y : ℂ) * I) 1 (t : ℂ) :=
        (hasDerivAt_id' (t : ℂ)).add_const ((y : ℂ) * I)
      have h2 := ((hF _ ⟨t, ht, rfl⟩).comp (t : ℂ) h1).comp_ofReal
      simpa [Function.comp_def] using h2
    have hint : IntervalIntegrable (fun t : ℝ => F' ((t : ℂ) + (y : ℂ) * I)) volume a b :=
      (hF'.comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)).intervalIntegrable
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  | vert x a b =>
    have hderiv : ∀ t ∈ [[a, b]],
        HasDerivAt (fun t : ℝ => F ((x : ℂ) + (t : ℂ) * I)) (I * F' ((x : ℂ) + (t : ℂ) * I)) t := by
      intro t ht
      have h1 : HasDerivAt (fun z : ℂ => (x : ℂ) + z * I) I (t : ℂ) := by
        simpa using ((hasDerivAt_id' (t : ℂ)).mul_const I).const_add (x : ℂ)
      have h2 := ((hF _ ⟨t, ht, rfl⟩).comp (t : ℂ) h1).comp_ofReal
      simpa [Function.comp_def, mul_comm] using h2
    have hint : IntervalIntegrable (fun t : ℝ => F' ((x : ℂ) + (t : ℂ) * I)) volume a b :=
      (hF'.comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint.const_mul I)
    simpa [AxisSeg.integral, AxisSeg.start, AxisSeg.stop, intervalIntegral.integral_const_mul] using hftc

/-- A finite chain of axis-aligned segments. -/
abbrev AxisPath := List AxisSeg

/-- Whether a list of segments forms a connected chain from `p` to `q`. -/
def AxisPath.IsChain : ℂ → ℂ → AxisPath → Prop
  | p, q, [] => p = q
  | p, q, s :: rest => s.start = p ∧ AxisPath.IsChain s.stop q rest

/-- Trace of an axis-aligned polygonal path. -/
def AxisPath.trace (γ : AxisPath) : Set ℂ :=
  ⋃ s ∈ γ, s.trace

/-- Total length of an axis-aligned polygonal path. -/
def AxisPath.len (γ : AxisPath) : ℝ :=
  (γ.map AxisSeg.len).sum

/-- Complex line integral along an axis-aligned polygonal path. -/
def AxisPath.integral (γ : AxisPath) (f : ℂ → ℂ) : ℂ :=
  (γ.map (fun s => s.integral f)).sum

/-- Reversal of an axis-aligned polygonal path. -/
def AxisPath.rev (γ : AxisPath) : AxisPath :=
  (γ.map AxisSeg.rev).reverse

lemma AxisPath.len_nonneg (γ : AxisPath) : 0 ≤ γ.len := by
  induction γ with
  | nil => simp [AxisPath.len]
  | cons s rest ih =>
    simp only [AxisPath.len, List.map_cons, List.sum_cons]
    have hs : 0 ≤ s.len := by cases s <;> exact abs_nonneg _
    have hrest : 0 ≤ (rest.map AxisSeg.len).sum := ih
    linarith

lemma AxisPath.isCompact_trace (γ : AxisPath) : IsCompact γ.trace := by
  induction γ with
  | nil => simp [AxisPath.trace]
  | cons s rest ih =>
    have heq : AxisPath.trace (s :: rest) = s.trace ∪ AxisPath.trace rest := by
      ext z; simp [AxisPath.trace]
    rw [heq]
    exact s.isCompact_trace.union ih

lemma AxisPath.integral_append (γ₁ γ₂ : AxisPath) (f : ℂ → ℂ) :
    AxisPath.integral (γ₁ ++ γ₂) f = AxisPath.integral γ₁ f + AxisPath.integral γ₂ f := by
  simp [AxisPath.integral]

lemma AxisPath.integral_rev (γ : AxisPath) (f : ℂ → ℂ) :
    AxisPath.integral γ.rev f = -AxisPath.integral γ f := by
  induction γ with
  | nil => simp [AxisPath.rev, AxisPath.integral]
  | cons s rest ih =>
    have hrev : AxisPath.rev (s :: rest) = AxisPath.rev rest ++ [s.rev] := by
      simp [AxisPath.rev]
    rw [hrev, AxisPath.integral_append, ih]
    simp only [AxisPath.integral, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, s.integral_rev]
    ring

lemma AxisPath.isChain_append {p q r : ℂ} {γ₁ γ₂ : AxisPath}
    (h₁ : AxisPath.IsChain p q γ₁) (h₂ : AxisPath.IsChain q r γ₂) :
    AxisPath.IsChain p r (γ₁ ++ γ₂) := by
  induction γ₁ generalizing p with
  | nil => simpa [AxisPath.IsChain] using h₁ ▸ h₂
  | cons s rest ih => exact ⟨h₁.1, ih h₁.2⟩

lemma AxisPath.isChain_rev {p q : ℂ} {γ : AxisPath} (h : AxisPath.IsChain p q γ) :
    AxisPath.IsChain q p γ.rev := by
  induction γ generalizing p with
  | nil => simpa [AxisPath.rev, AxisPath.IsChain] using h.symm
  | cons s rest ih =>
    simp only [AxisPath.rev, List.map_cons, List.reverse_cons]
    refine AxisPath.isChain_append (ih h.2) ?_
    refine ⟨?_, ?_⟩
    · cases s <;> rfl
    · cases s <;> exact h.1

lemma AxisPath.trace_append (γ₁ γ₂ : AxisPath) :
    AxisPath.trace (γ₁ ++ γ₂) = AxisPath.trace γ₁ ∪ AxisPath.trace γ₂ := by
  ext z; simp [AxisPath.trace, or_and_right, exists_or]

lemma AxisPath.trace_rev (γ : AxisPath) :
    AxisPath.trace γ.rev = AxisPath.trace γ := by
  ext z
  simp only [AxisPath.trace, AxisPath.rev, mem_iUnion, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, hz⟩; exact ⟨s, hs, s.trace_rev ▸ hz⟩
  · rintro ⟨s, hs, hz⟩; exact ⟨s.rev, ⟨s, hs, rfl⟩, s.trace_rev.symm ▸ hz⟩

lemma AxisPath.integral_add (γ : AxisPath) {f g : ℂ → ℂ}
    (hf : ContinuousOn f γ.trace) (hg : ContinuousOn g γ.trace) :
    AxisPath.integral γ (fun w => f w + g w) = AxisPath.integral γ f + AxisPath.integral γ g := by
  induction γ with
  | nil => simp [AxisPath.integral]
  | cons s rest ih =>
    have hs : s.trace ⊆ AxisPath.trace (s :: rest) := fun z hz => mem_iUnion₂.mpr ⟨s, List.mem_cons_self, hz⟩
    have hr : AxisPath.trace rest ⊆ AxisPath.trace (s :: rest) := fun z hz => by
      rcases mem_iUnion₂.mp hz with ⟨t, ht, hzt⟩
      exact mem_iUnion₂.mpr ⟨t, List.mem_cons_of_mem _ ht, hzt⟩
    simp only [AxisPath.integral, List.map_cons, List.sum_cons]
    rw [s.integral_add (hf.mono hs) (hg.mono hs)]
    have hrest := ih (hf.mono hr) (hg.mono hr)
    simp only [AxisPath.integral] at hrest
    rw [hrest]; ring

lemma AxisPath.integral_const_mul (γ : AxisPath) (c : ℂ) (f : ℂ → ℂ) :
    AxisPath.integral γ (fun w => c * f w) = c * AxisPath.integral γ f := by
  induction γ with
  | nil => simp [AxisPath.integral]
  | cons s rest ih =>
    simp only [AxisPath.integral, List.map_cons, List.sum_cons, s.integral_const_mul, mul_add]
    simp only [AxisPath.integral] at ih
    rw [ih]

lemma AxisPath.integral_sub (γ : AxisPath) {f g : ℂ → ℂ}
    (hf : ContinuousOn f γ.trace) (hg : ContinuousOn g γ.trace) :
    AxisPath.integral γ (fun w => f w - g w) = AxisPath.integral γ f - AxisPath.integral γ g := by
  have hneg : ContinuousOn (fun w => (-1 : ℂ) * g w) γ.trace := continuousOn_const.mul hg
  have h := γ.integral_add hf hneg
  rw [AxisPath.integral_const_mul] at h
  simp only [neg_one_mul, ← sub_eq_add_neg] at h
  exact h

lemma AxisPath.norm_integral_le (γ : AxisPath) {f : ℂ → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ w ∈ γ.trace, ‖f w‖ ≤ M) :
    ‖AxisPath.integral γ f‖ ≤ M * γ.len := by
  induction γ with
  | nil => simp [AxisPath.integral, AxisPath.len]
  | cons s rest ih =>
    have hs : s.trace ⊆ AxisPath.trace (s :: rest) := fun z hz => mem_iUnion₂.mpr ⟨s, List.mem_cons_self, hz⟩
    have hr : AxisPath.trace rest ⊆ AxisPath.trace (s :: rest) := fun z hz => by
      rcases mem_iUnion₂.mp hz with ⟨t, ht, hzt⟩
      exact mem_iUnion₂.mpr ⟨t, List.mem_cons_of_mem _ ht, hzt⟩
    simp only [AxisPath.integral, AxisPath.len, List.map_cons, List.sum_cons, mul_add]
    calc ‖s.integral f + (rest.map (fun t => t.integral f)).sum‖
        ≤ ‖s.integral f‖ + ‖(rest.map (fun t => t.integral f)).sum‖ := norm_add_le _ _
      _ ≤ M * s.len + M * AxisPath.len rest := by
        gcongr
        · exact s.norm_integral_le hM (fun w hw => hbound w (hs hw))
        · exact ih (fun w hw => hbound w (hr hw))

/-- FTC along a closed axis-aligned chain: `∫_γ F' = F q - F p`. -/
lemma AxisPath.integral_deriv_eq_sub {p q : ℂ} (γ : AxisPath) (hchain : AxisPath.IsChain p q γ)
    {F F' : ℂ → ℂ} (hF : ∀ w ∈ γ.trace, HasDerivAt F (F' w) w) (hF' : ContinuousOn F' γ.trace) :
    AxisPath.integral γ F' = F q - F p := by
  induction γ generalizing p with
  | nil =>
    rw [show p = q from hchain]
    simp [AxisPath.integral]
  | cons s rest ih =>
    have hs : s.trace ⊆ AxisPath.trace (s :: rest) := fun z hz => mem_iUnion₂.mpr ⟨s, List.mem_cons_self, hz⟩
    have hr : AxisPath.trace rest ⊆ AxisPath.trace (s :: rest) := fun z hz => by
      rcases mem_iUnion₂.mp hz with ⟨t, ht, hzt⟩
      exact mem_iUnion₂.mpr ⟨t, List.mem_cons_of_mem _ ht, hzt⟩
    simp only [AxisPath.integral, List.map_cons, List.sum_cons]
    rw [s.integral_deriv_eq_sub (fun w hw => hF w (hs hw)) (hF'.mono hs), hchain.1]
    have hrest := ih hchain.2 (fun w hw => hF w (hr hw)) (hF'.mono hr)
    simp only [AxisPath.integral] at hrest
    rw [hrest]; ring

/-! ### Part 2: Parametric Differentiation Along Axis-Aligned Segments & Winding Number -/

/-- Differentiating `z ↦ s.integral (fun w => K w z)` under the integral sign. -/
lemma AxisSeg.hasDerivAt_integral (s : AxisSeg) {K K' : ℂ → ℂ → ℂ} {z₀ : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 z₀)
    (hK_cont : ∀ z ∈ U, ContinuousOn (fun w => K w z) s.trace)
    (hK'_cont : ContinuousOn (fun w => K' w z₀) s.trace)
    (hK'_bdd : ∃ C : ℝ, ∀ w ∈ s.trace, ∀ z ∈ U, ‖K' w z‖ ≤ C)
    (hdiff : ∀ w ∈ s.trace, ∀ z ∈ U, HasDerivAt (fun u => K w u) (K' w z) z) :
    HasDerivAt (fun z => s.integral (fun w => K w z)) (s.integral (fun w => K' w z₀)) z₀ := by
  rcases hK'_bdd with ⟨C, hC⟩
  cases s with
  | horiz a b y =>
    have h1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (a := a) (b := b) (x₀ := z₀) (s := U)
      (F := fun z t => K ((t : ℂ) + (y : ℂ) * I) z)
      (F' := fun z t => K' ((t : ℂ) + (y : ℂ) * I) z)
      (bound := fun _ => C) hU
      (Filter.eventually_of_mem hU fun z hz =>
        ((hK_cont z hz).comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)).aestronglyMeasurable measurableSet_uIcc
        |>.mono_set Set.uIoc_subset_uIcc)
      ((hK_cont z₀ (mem_of_mem_nhds hU)).comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)).intervalIntegrable
      ((hK'_cont.comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)).aestronglyMeasurable measurableSet_uIcc
        |>.mono_set Set.uIoc_subset_uIcc)
      (Eventually.of_forall fun t ht z hz => hC _ ⟨t, Set.uIoc_subset_uIcc ht, rfl⟩ z hz)
      intervalIntegrable_const
      (Eventually.of_forall fun t ht z hz => hdiff _ ⟨t, Set.uIoc_subset_uIcc ht, rfl⟩ z hz)
    exact h1.2
  | vert x a b =>
    have h1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (a := a) (b := b) (x₀ := z₀) (s := U)
      (F := fun z t => K ((x : ℂ) + (t : ℂ) * I) z)
      (F' := fun z t => K' ((x : ℂ) + (t : ℂ) * I) z)
      (bound := fun _ => C) hU
      (Filter.eventually_of_mem hU fun z hz =>
        ((hK_cont z hz).comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)).aestronglyMeasurable measurableSet_uIcc
        |>.mono_set Set.uIoc_subset_uIcc)
      ((hK_cont z₀ (mem_of_mem_nhds hU)).comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)).intervalIntegrable
      ((hK'_cont.comp (by fun_prop) (fun t ht => ⟨t, ht, rfl⟩)).aestronglyMeasurable measurableSet_uIcc
        |>.mono_set Set.uIoc_subset_uIcc)
      (Eventually.of_forall fun t ht z hz => hC _ ⟨t, Set.uIoc_subset_uIcc ht, rfl⟩ z hz)
      intervalIntegrable_const
      (Eventually.of_forall fun t ht z hz => hdiff _ ⟨t, Set.uIoc_subset_uIcc ht, rfl⟩ z hz)
    simpa [AxisSeg.integral] using h1.2.const_mul I

/-- Parametric differentiation along an entire `AxisPath`. -/
lemma AxisPath.hasDerivAt_integral (γ : AxisPath) {K K' : ℂ → ℂ → ℂ} {z₀ : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 z₀)
    (hK_cont : ∀ z ∈ U, ContinuousOn (fun w => K w z) γ.trace)
    (hK'_cont : ContinuousOn (fun w => K' w z₀) γ.trace)
    (hK'_bdd : ∃ C : ℝ, ∀ w ∈ γ.trace, ∀ z ∈ U, ‖K' w z‖ ≤ C)
    (hdiff : ∀ w ∈ γ.trace, ∀ z ∈ U, HasDerivAt (fun u => K w u) (K' w z) z) :
    HasDerivAt (fun z => AxisPath.integral γ (fun w => K w z))
      (AxisPath.integral γ (fun w => K' w z₀)) z₀ := by
  induction γ with
  | nil => simpa [AxisPath.integral] using hasDerivAt_const z₀ (0 : ℂ)
  | cons s rest ih =>
    have hs : s.trace ⊆ AxisPath.trace (s :: rest) := fun z hz => mem_iUnion₂.mpr ⟨s, List.mem_cons_self, hz⟩
    have hr : AxisPath.trace rest ⊆ AxisPath.trace (s :: rest) := fun z hz => by
      rcases mem_iUnion₂.mp hz with ⟨t, ht, hzt⟩
      exact mem_iUnion₂.mpr ⟨t, List.mem_cons_of_mem _ ht, hzt⟩
    rcases hK'_bdd with ⟨C, hC⟩
    have h1 := s.hasDerivAt_integral hU (fun z hz => (hK_cont z hz).mono hs) (hK'_cont.mono hs)
      ⟨C, fun w hw z hz => hC w (hs hw) z hz⟩ (fun w hw z hz => hdiff w (hs hw) z hz)
    have h2 := ih (fun z hz => (hK_cont z hz).mono hr) (hK'_cont.mono hr)
      ⟨C, fun w hw z hz => hC w (hr hw) z hz⟩ (fun w hw z hz => hdiff w (hr hw) z hz)
    simpa [AxisPath.integral] using h1.fun_add h2

/-- A complex-differentiable function with derivative `0` on a ball is constant on that ball. -/
private lemma eq_const_of_hasDerivAt_zero_on_ball {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : ∀ z ∈ ball c r, HasDerivAt f 0 z) {z : ℂ} (hz : z ∈ ball c r) :
    f z = f c := by
  have hseg : ∀ t ∈ [[(0 : ℝ), 1]], c + (t : ℂ) * (z - c) ∈ ball c r := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    have hzc : ‖z - c‖ < r := mem_ball_iff_norm.mp hz
    nlinarith [norm_nonneg (z - c), ht.2]
  have hderiv : ∀ t ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun t : ℝ => f (c + (t : ℂ) * (z - c))) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℂ => c + u * (z - c)) (z - c) (t : ℂ) := by
      simpa using ((hasDerivAt_id' (t : ℂ)).mul_const (z - c)).const_add c
    have h2 := ((hf _ (hseg t ht)).comp (t : ℂ) h1).comp_ofReal
    simpa [Function.comp_def] using h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, add_sub_cancel,
    Complex.ofReal_zero, zero_mul, add_zero] at hftc
  exact sub_eq_zero.mp hftc.symm

/-- A complex-differentiable function with derivative `0` on an open preconnected set is constant. -/
private lemma eq_const_of_hasDerivAt_zero_on_open {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : ℂ → ℂ} (hf : ∀ z ∈ U, HasDerivAt f 0 z) {a : ℂ} (ha : a ∈ U) :
    ∀ z ∈ U, f z = f a := by
  have h1 : IsOpen (U ∩ {w | f w = f a}) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwU, hweq⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hwU)
    filter_upwards [ball_mem_nhds w hr] with u hu
    exact ⟨hball hu, (eq_const_of_hasDerivAt_zero_on_ball (fun v hv => hf v (hball hv)) hu).trans hweq⟩
  have h2 : IsOpen (U ∩ {w | f w ≠ f a}) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hwU, hwne⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hwU)
    filter_upwards [ball_mem_nhds w hr] with u hu
    exact ⟨hball hu, fun heq => hwne ((eq_const_of_hasDerivAt_zero_on_ball (fun v hv => hf v (hball hv)) hu).symm.trans heq)⟩
  intro z hz
  by_contra hne
  have hcov : U ⊆ (U ∩ {w | f w = f a}) ∪ (U ∩ {w | f w ≠ f a}) :=
    fun w hw => by by_cases h : f w = f a <;> simp [hw, h]
  obtain ⟨w, _, ⟨_, hweq⟩, ⟨_, hwne⟩⟩ :=
    hUc _ _ h1 h2 hcov ⟨a, ha, ha, rfl⟩ ⟨z, hz, hz, hne⟩
  exact hwne hweq

/-- Winding number `(2πi)⁻¹ ∫_γ (w - a)⁻¹ dw` of an axis-aligned closed polygon `γ` around `a`. -/
def axisWind (γ : AxisPath) (a : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * AxisPath.integral γ (fun w => (w - a)⁻¹)

/-- Cauchy-type integral `z ↦ ∫_γ f(w) / (w - z) dw` is holomorphic off `γ.trace` and tends to `0` at `∞`. -/
lemma cauchyPoly_holomorphic_and_tendsto_zero (γ : AxisPath) {f : ℂ → ℂ}
    (hf : ContinuousOn f γ.trace) :
    DifferentiableOn ℂ (fun z => AxisPath.integral γ (fun w => f w / (w - z))) γ.traceᶜ ∧
    Tendsto (fun z => AxisPath.integral γ (fun w => f w / (w - z))) (cocompact ℂ) (𝓝 0) := by
  constructor
  · intro z₀ hz₀
    have hopen : IsOpen γ.traceᶜ := γ.isCompact_trace.isClosed.isOpen_compl
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz₀)
    have hsep : ∀ w ∈ γ.trace, ∀ z ∈ ball z₀ (δ / 2), δ / 2 ≤ ‖w - z‖ := by
      intro w hw z hz
      have hw0 : δ ≤ dist w z₀ := by
        by_contra hlt; push_neg at hlt; exact hball (mem_ball.mpr hlt) hw
      have hz0 : dist z z₀ < δ / 2 := mem_ball.mp hz
      have htri : dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
      simp only [dist_eq_norm] at hw0 hz0 htri
      linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ γ.trace, ‖f w‖ ≤ M := by
      by_cases hne : γ.trace.Nonempty
      · obtain ⟨w₀, hw₀, hmax⟩ := γ.isCompact_trace.exists_isMaxOn hne (continuous_norm.comp_continuousOn hf)
        exact ⟨‖f w₀‖, norm_nonneg _, fun w hw => hmax hw⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, le_rfl, by simp [hne]⟩
    have hderiv := γ.hasDerivAt_integral (U := ball z₀ (δ / 2)) (ball_mem_nhds z₀ (half_pos hδ))
      (K := fun w z => f w / (w - z)) (K' := fun w z => f w / (w - z) ^ 2)
      (fun z hz => hf.div (continuousOn_id.sub continuousOn_const)
        (fun w hw => norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep w hw z hz))))
      (hf.div ((continuousOn_id.sub continuousOn_const).pow 2)
        (fun w hw => pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep w hw z₀ (mem_ball_self (half_pos hδ)))))))
      ⟨M / (δ / 2) ^ 2, fun w hw z hz => by
        rw [norm_div, norm_pow]
        have h1 : δ / 2 ≤ ‖w - z‖ := hsep w hw z hz
        have h2 : (δ / 2) ^ 2 ≤ ‖w - z‖ ^ 2 := by nlinarith [half_pos hδ]
        exact div_le_div₀ hM.1 (hM.2 w hw) (sq_pos_of_pos (half_pos hδ)) h2⟩
      (fun w hw z hz => by
        have hne : w - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep w hw z hz))
        have hsub : HasDerivAt (fun u : ℂ => w - u) (-1) z := by
          simpa using (hasDerivAt_id' z).const_sub w
        have hq := (hasDerivAt_const z (f w)).div hsub hne
        convert hq using 1; ring)
    exact hderiv.differentiableAt.differentiableWithinAt
  · -- Vanishes at `∞`: bound `‖f w‖ ≤ M`, `‖w‖ ≤ R`, so `‖w - z‖ ≥ ‖z‖ - R`.
    obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ γ.trace, ‖f w‖ ≤ M := by
      by_cases hne : γ.trace.Nonempty
      · obtain ⟨w₀, _, hmax⟩ := γ.isCompact_trace.exists_isMaxOn hne (continuous_norm.comp_continuousOn hf)
        exact ⟨‖f w₀‖, norm_nonneg _, fun w hw => hmax hw⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, le_rfl, by simp [hne]⟩
    obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ w ∈ γ.trace, ‖w‖ ≤ R := by
      obtain ⟨R, hR⟩ := γ.isCompact_trace.isBounded.subset_closedBall (0 : ℂ)
      exact ⟨max R 0, le_max_right _ _, fun w hw => (mem_closedBall_zero_iff.mp (hR hw)).trans (le_max_left _ _)⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hL : 0 ≤ γ.len := γ.len_nonneg
    let B : ℝ := R + (M * γ.len + 1) / ε + 1
    have hcomp : IsCompact (closedBall (0 : ℂ) B) := isCompact_closedBall 0 B
    filter_upwards [hcomp.compl_mem_cocompact] with z hz
    have hzB : B < ‖z‖ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz; exact hz
    have hden : (M * γ.len + 1) / ε < ‖z‖ - R := by linarith
    have hden_pos : 0 < ‖z‖ - R := lt_trans (by positivity) hden
    have hle := γ.norm_integral_le (f := fun w => f w / (w - z)) (M := M / (‖z‖ - R)) (by positivity)
      (fun w hw => by
        rw [norm_div]
        have h1 : ‖z‖ - R ≤ ‖w - z‖ := by
          have : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le z w
          linarith [hR w hw]
        exact div_le_div₀ hM0 (hM w hw) hden_pos h1)
    rw [dist_zero_right]
    have hlt : (M / (‖z‖ - R)) * γ.len < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      have : M * γ.len + 1 < ε * (‖z‖ - R) := by
        rw [div_lt_iff₀ hε] at hden
        linarith
      linarith
    exact lt_of_le_of_lt hle hlt

/-- For a closed axis-aligned polygon `γ`, `axisWind γ` has derivative `0` off `γ.trace`, hence is
    constant on every connected component of `γ.traceᶜ` and equals `0` on every unbounded component. -/
lemma hasDerivAt_axisWind_zero {p : ℂ} (γ : AxisPath) (hclosed : AxisPath.IsChain p p γ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ γ.traceᶜ) : HasDerivAt (axisWind γ) 0 z₀ := by
  have hopen : IsOpen γ.traceᶜ := γ.isCompact_trace.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hz₀)
  have hsep : ∀ w ∈ γ.trace, ∀ z ∈ ball z₀ (δ / 2), δ / 2 ≤ ‖w - z‖ := by
    intro w hw z hz
    have hw0 : δ ≤ dist w z₀ := by
      by_contra hlt; push Not at hlt; exact hball (mem_ball.mpr hlt) hw
    have hz0 : dist z z₀ < δ / 2 := mem_ball.mp hz
    have htri : dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
    simp only [dist_eq_norm] at hw0 hz0 htri; linarith
  have hd := γ.hasDerivAt_integral (U := ball z₀ (δ / 2)) (ball_mem_nhds z₀ (half_pos hδ))
    (K := fun w z => (w - z)⁻¹) (K' := fun w z => (w - z)⁻¹ ^ 2)
    (fun z hz => (continuousOn_id.sub continuousOn_const).inv₀
      (fun w hw => norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep w hw z hz))))
    (((continuousOn_id.sub continuousOn_const).inv₀
      (fun w hw => norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep w hw z₀ (mem_ball_self (half_pos hδ)))))).pow 2)
    ⟨((δ / 2) ^ 2)⁻¹, fun w hw z hz => by
      rw [norm_pow, norm_inv]
      have h1 : (δ / 2) ^ 2 ≤ ‖w - z‖ ^ 2 := by nlinarith [half_pos hδ, hsep w hw z hz]
      simpa [inv_pow] using inv_anti₀ (sq_pos_of_pos (half_pos hδ)) h1⟩
    (fun w hw z hz => by
      have hne : w - z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep w hw z hz))
      have hsub : HasDerivAt (fun u : ℂ => w - u) (-1) z := by
        simpa using (hasDerivAt_id' z).const_sub w
      have hinv := hsub.fun_inv hne
      convert hinv using 1; field_simp [hne])
  have hftc : AxisPath.integral γ (fun w => (w - z₀)⁻¹ ^ 2) = 0 := by
    have h := γ.integral_deriv_eq_sub hclosed (F := fun w => -(w - z₀)⁻¹)
      (F' := fun w => (w - z₀)⁻¹ ^ 2)
      (fun w hw => by
        have hne : w - z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep w hw z₀ (mem_ball_self (half_pos hδ))))
        have h1 := (((hasDerivAt_id' w).sub_const z₀).fun_inv hne).fun_neg
        convert h1 using 1; field_simp [hne])
      (((continuousOn_id.sub continuousOn_const).inv₀
        (fun w hw => norm_pos_iff.mp (lt_of_lt_of_le (half_pos hδ) (hsep w hw z₀ (mem_ball_self (half_pos hδ)))))).pow 2)
    simpa using h
  rw [hftc] at hd
  have hmul := hd.const_mul (2 * Real.pi * I)⁻¹
  rw [mul_zero] at hmul
  exact hmul

lemma axisWind_eq_zero_of_unbounded_component {p : ℂ} (γ : AxisPath)
    (hclosed : AxisPath.IsChain p p γ) {a : ℂ} (ha : a ∉ γ.trace)
    (hunb : ¬ Bornology.IsBounded (connectedComponentIn γ.traceᶜ a)) :
    axisWind γ a = 0 := by
  have hopen : IsOpen γ.traceᶜ := γ.isCompact_trace.isClosed.isOpen_compl
  have hderiv0 : ∀ z ∈ γ.traceᶜ, HasDerivAt (axisWind γ) 0 z :=
    fun z hz => hasDerivAt_axisWind_zero γ hclosed hz
  -- Hence `axisWind γ` is constant on the connected open set `C := connectedComponentIn γ.traceᶜ a`.
  set C := connectedComponentIn γ.traceᶜ a
  have hC_sub : C ⊆ γ.traceᶜ := connectedComponentIn_subset γ.traceᶜ a
  have hC_open : IsOpen C := hopen.connectedComponentIn
  have hC_conn : IsPreconnected C := isPreconnected_connectedComponentIn
  have haC : a ∈ C := mem_connectedComponentIn ha
  have hconst : ∀ z ∈ C, axisWind γ z = axisWind γ a :=
    eq_const_of_hasDerivAt_zero_on_open hC_open hC_conn (fun w hw => hderiv0 w (hC_sub hw)) haC
  -- Since `C` is unbounded and `axisWind γ z → 0` as `‖z‖ → ∞`, `axisWind γ a = 0`!
  have htend : Tendsto (axisWind γ) (cocompact ℂ) (𝓝 0) := by
    have h0 := (cauchyPoly_holomorphic_and_tendsto_zero γ (continuousOn_const : ContinuousOn (fun _ => (1 : ℂ)) γ.trace)).2
    have h1 := h0.const_mul (2 * Real.pi * I)⁻¹
    rw [mul_zero] at h1
    exact h1.congr fun z => by simp only [axisWind, one_div]
  by_contra hne0
  have hpos : 0 < ‖axisWind γ a‖ := norm_pos_iff.mpr hne0
  have hball := Metric.tendsto_nhds.mp htend (‖axisWind γ a‖ / 2) (half_pos hpos)
  rw [Filter.Eventually, Filter.mem_cocompact] at hball
  rcases hball with ⟨K, hKcomp, hKsub⟩
  obtain ⟨R, hR⟩ := hKcomp.isBounded.subset_closedBall (0 : ℂ)
  have : ∃ z ∈ C, z ∉ closedBall (0 : ℂ) R := by
    by_contra hall; push_neg at hall
    exact hunb ((isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset hall)
  rcases this with ⟨z, hzC, hznot⟩
  have hzK : z ∈ Kᶜ := fun hzKin => hznot (hR hzKin)
  have hsmall : dist (axisWind γ z) 0 < ‖axisWind γ a‖ / 2 := hKsub hzK
  rw [hconst z hzC, dist_zero_right] at hsmall
  linarith

/-! ### Part 3: Dixon's 1971 Proof of Cauchy's Theorem and Holomorphic Primitives/Square Roots -/

/-- No-holes (homological simple connectivity) property: an open connected set `U ⊆ ℂ` such that
    every bounded open connected set `W` with `frontier W ⊆ U` satisfies `W ⊆ U`. -/
def HasNoHoles (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsConnected U ∧
  ∀ W : Set ℂ, IsOpen W → IsConnected W → Bornology.IsBounded W → frontier W ⊆ U → W ⊆ U

lemma axisWind_eq_zero_of_hasNoHoles {U : Set ℂ} (hU : HasNoHoles U) {p : ℂ} (γ : AxisPath)
    (hclosed : AxisPath.IsChain p p γ) (hsub : γ.trace ⊆ U) {a : ℂ} (ha : a ∉ U) :
    axisWind γ a = 0 := by
  have ha_not_trace : a ∉ γ.trace := fun h => ha (hsub h)
  refine axisWind_eq_zero_of_unbounded_component γ hclosed ha_not_trace fun hbdd => ?_
  set W := connectedComponentIn γ.traceᶜ a
  have hopen : IsOpen γ.traceᶜ := γ.isCompact_trace.isClosed.isOpen_compl
  have hW_open : IsOpen W := hopen.connectedComponentIn
  have hW_conn : IsConnected W := ⟨⟨a, mem_connectedComponentIn ha_not_trace⟩, isPreconnected_connectedComponentIn⟩
  have hW_front : frontier W ⊆ U := by
    intro w hw
    have hw_not_W : w ∉ W := by
      rw [frontier, hW_open.interior_eq] at hw; exact hw.2
    have hw_trace : w ∈ γ.trace := by
      by_contra hw_compl
      -- If `w ∈ γ.traceᶜ` and `w ∈ closure W`, then `W ∪ {w}` is connected inside `γ.traceᶜ`, forcing `w ∈ W`!
      have hconn_cl : IsConnected (insert w W) := by
        refine ⟨⟨w, mem_insert w W⟩, hW_conn.isPreconnected.subset_closure ?_ ?_⟩
        · exact subset_insert w W
        · intro x hx
          rcases hx with rfl | hxW
          · exact hw.1
          · exact subset_closure hxW
      have hsub_compl : insert w W ⊆ γ.traceᶜ :=
        insert_subset hw_compl (connectedComponentIn_subset γ.traceᶜ a)
      have ha_ins : a ∈ insert w W := Or.inr (mem_connectedComponentIn ha_not_trace)
      have hle := hconn_cl.isPreconnected.subset_connectedComponentIn ha_ins hsub_compl
      exact hw_not_W (hle (mem_insert w W))
    exact hsub hw_trace
  have hWU : W ⊆ U := hU.2.2 W hW_open hW_conn hbdd hW_front
  exact ha (hWU (mem_connectedComponentIn ha_not_trace))

/-- **Dixon's 1971 Proof of Cauchy's Theorem:** If `U` has no holes, then `∫_γ f = 0` for every
    holomorphic `f` on `U` and every closed axis-aligned polygon `γ` in `U`. -/
theorem axisPath_integral_eq_zero_of_hasNoHoles {U : Set ℂ} (hU : HasNoHoles U)
    {p : ℂ} (γ : AxisPath) (hclosed : AxisPath.IsChain p p γ) (hsub : γ.trace ⊆ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    AxisPath.integral γ f = 0 := by
  have hUopen : IsOpen U := hU.1
  -- Pick `z₀ ∈ U` (exists since `U` is connected, hence nonempty).
  obtain ⟨z₀, hz₀⟩ := hU.2.1.nonempty
  -- Set `F(w) := (w - z₀) * f w`, so `dslope F z₀ w = f w` for ALL `w : ℂ`!
  let F : ℂ → ℂ := fun w => (w - z₀) * f w
  have hF_diff : DifferentiableOn ℂ F U :=
    (differentiableOn_id.sub (differentiableOn_const z₀)).mul hf
  have hdslope_F : ∀ w, dslope F z₀ w = f w := by
    intro w
    by_cases hw : w = z₀
    · subst hw
      rw [dslope_same]
      have hd : HasDerivAt F (1 * f w + (w - w) * deriv f w) w :=
        ((hasDerivAt_id w).sub_const w).mul (hf.differentiableAt (hUopen.mem_nhds hz₀)).hasDerivAt
      simpa using hd.deriv
    · rw [dslope_of_ne _ hw, slope_def_field]
      simp [F, sub_ne_zero.mpr hw]
  -- Define Dixon's entire function `h : ℂ → ℂ`!
  let V : Set ℂ := {z ∈ γ.traceᶜ | axisWind γ z = 0}
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz_compl, hz_wind⟩
    have hopen_c : IsOpen γ.traceᶜ := γ.isCompact_trace.isClosed.isOpen_compl
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hopen_c.mem_nhds hz_compl)
    have hconst_ball : ∀ u ∈ ball z r, axisWind γ u = 0 := fun u hu =>
      (eq_const_of_hasDerivAt_zero_on_ball (fun v hv => hasDerivAt_axisWind_zero γ hclosed (hball hv)) hu).trans hz_wind
    filter_upwards [ball_mem_nhds z hr] with u hu
    exact ⟨hball hu, hconst_ball u hu⟩
  let h₁ : ℂ → ℂ := fun z => AxisPath.integral γ (fun w => dslope F z w)
  let h₂ : ℂ → ℂ := fun z => AxisPath.integral γ (fun w => F w / (w - z))
  -- On `U ∩ V`, `h₁ z = h₂ z`!
  have hagree : ∀ z ∈ U ∩ V, h₁ z = h₂ z := by
    rintro z ⟨hzU, hz_compl, hz_wind⟩
    have heq_on : ∀ w ∈ γ.trace, dslope F z w = F w / (w - z) - F z * (w - z)⁻¹ := by
      intro w hw
      have hne : w ≠ z := fun h => hz_compl (h ▸ hw)
      rw [dslope_of_ne _ hne, slope_def_field]
      ring
    have h1 : h₁ z = AxisPath.integral γ (fun w => F w / (w - z) - F z * (w - z)⁻¹) := by
      simp only [h₁, AxisPath.integral]
      congr 1
      refine List.map_congr_left fun s hs => ?_
      have hst : s.trace ⊆ γ.trace := fun w hw => mem_iUnion₂.mpr ⟨s, hs, hw⟩
      cases s with
      | horiz a b y =>
        refine intervalIntegral.integral_congr fun t ht => heq_on _ (hst ⟨t, ht, rfl⟩)
      | vert x a b =>
        simp only [AxisSeg.integral]
        congr 1
        refine intervalIntegral.integral_congr fun t ht => heq_on _ (hst ⟨t, ht, rfl⟩)
    rw [h1]
    have hcontA : ContinuousOn (fun w => F w / (w - z)) γ.trace :=
      (hF_diff.continuousOn.mono hsub).div (continuousOn_id.sub continuousOn_const)
        (fun w hw h0 => hz_compl (sub_eq_zero.mp h0 ▸ hw))
    have hcontB : ContinuousOn (fun w => F z * (w - z)⁻¹) γ.trace :=
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
        (fun w hw h0 => by dsimp at h0; exact hz_compl (sub_eq_zero.mp h0 ▸ hw)))
    rw [γ.integral_sub hcontA hcontB, γ.integral_const_mul]
    have hzero : AxisPath.integral γ (fun w => (w - z)⁻¹) = 0 := by
      have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (2 * Real.pi * I)⁻¹ * AxisPath.integral γ (fun w => (w - z)⁻¹) = 0 := hz_wind
      exact mul_left_cancel₀ (inv_ne_zero h2pi) (by simpa using this)
    simp [h₂, hzero]
  let h : ℂ → ℂ := fun z => if z ∈ U then h₁ z else h₂ z
  have hh_U : ∀ z ∈ U, h z = h₁ z := fun z hz => by simp [h, hz]
  have hh_V : ∀ z ∈ V, h z = h₂ z := fun z hz => by
    by_cases hzU : z ∈ U
    · rw [hh_U z hzU]; exact hagree z ⟨hzU, hz⟩
    · simp [h, hzU]
  -- Every `z ∉ U` lies in `V` by `axisWind_eq_zero_of_hasNoHoles`!
  have hcompl_sub : Uᶜ ⊆ V := fun z hz =>
    ⟨fun htr => hz (hsub htr), axisWind_eq_zero_of_hasNoHoles hU γ hclosed hsub hz⟩
  -- `h₁` is holomorphic on `U`!
  have hh₁_diff : DifferentiableOn ℂ h₁ U := by
    intro a ha
    -- Choose `r > 0` with `closedBall a (2 * r) ⊆ U`.
    obtain ⟨r0, hr0, hball0⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds ha)
    let r : ℝ := r0 / 3
    have hr : 0 < r := by positivity
    have hcb : closedBall a (2 * r) ⊆ U :=
      (closedBall_subset_ball (by dsimp [r]; linarith : 2 * r < r0)).trans hball0
    -- On `w ∈ γ.trace`, `z ↦ dslope F z w = dslope F w z` is holomorphic on `U` with derivative
    -- `K' w z := deriv (dslope F w) z`, uniformly bounded for `w ∈ γ.trace` and `z ∈ ball a r`!
    have hsym : ∀ w z, dslope F z w = dslope F w z := by
      intro w z
      by_cases hwz : w = z
      · subst hwz; rfl
      · rw [dslope_of_ne _ hwz, dslope_of_ne _ (Ne.symm hwz), slope_def_field, slope_def_field]
        have h1 : w - z ≠ 0 := sub_ne_zero.mpr hwz
        have h2 : z - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwz)
        field_simp [h1, h2]; ring
    -- Bound `‖deriv (dslope F w) z‖` uniformly for `w ∈ γ.trace`, `z ∈ ball a r` via Cauchy estimate
    -- on `sphere z (r / 2)` (Wait: `dslope F w` is bounded uniformly on `γ.trace × closedBall a (3 * r / 2)`!).
    have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ γ.trace, ∀ u ∈ closedBall a (3 * r / 2), ‖dslope F w u‖ ≤ M := by
      -- Split `w ∈ closedBall a (7 * r / 4)` (use `‖dslope F w u‖ ≤ sup_{closedBall a (7*r/4)} ‖deriv F‖` by MVT!)
      -- vs `w ∉ closedBall a (7 * r / 4)` (so `‖u - w‖ ≥ r / 4`, use `2 * sup ‖F‖ / (r / 4)`!).
      have hK1 : IsCompact (closedBall a (7 * r / 4)) := isCompact_closedBall _ _
      have hK1U : closedBall a (7 * r / 4) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hcb
      have hK2 : IsCompact (γ.trace ∪ closedBall a (7 * r / 4)) := γ.isCompact_trace.union hK1
      have hK2U : γ.trace ∪ closedBall a (7 * r / 4) ⊆ U := union_subset hsub hK1U
      obtain ⟨MF, hMF0, hMF⟩ : ∃ MF : ℝ, 0 ≤ MF ∧ ∀ x ∈ γ.trace ∪ closedBall a (7 * r / 4), ‖F x‖ ≤ MF := by
        obtain ⟨x₀, _, hmax⟩ := hK2.exists_isMaxOn ⟨a, Or.inr (mem_closedBall_self (by positivity))⟩
          (continuous_norm.comp_continuousOn (hF_diff.continuousOn.mono hK2U))
        exact ⟨‖F x₀‖, norm_nonneg _, fun x hx => hmax hx⟩
      obtain ⟨MD, hMD0, hMD⟩ : ∃ MD : ℝ, 0 ≤ MD ∧ ∀ x ∈ closedBall a (7 * r / 4), ‖deriv F x‖ ≤ MD := by
        have hd_cont : ContinuousOn (deriv F) (closedBall a (7 * r / 4)) :=
          ((hF_diff.deriv hUopen).continuousOn).mono hK1U
        obtain ⟨x₀, _, hmax⟩ := hK1.exists_isMaxOn ⟨a, mem_closedBall_self (by positivity)⟩
          (continuous_norm.comp_continuousOn hd_cont)
        exact ⟨‖deriv F x₀‖, norm_nonneg _, fun x hx => hmax hx⟩
      refine ⟨max MD (2 * MF / (r / 4)), le_trans hMD0 (le_max_left _ _), fun w hw u hu => ?_⟩
      by_cases hw_in : w ∈ closedBall a (7 * r / 4)
      · have hu_in : u ∈ closedBall a (7 * r / 4) := closedBall_subset_closedBall (by linarith) hu
        by_cases huw : u = w
        · subst huw; rw [dslope_same]; exact (hMD u hu_in).trans (le_max_left _ _)
        · rw [dslope_of_ne _ huw, slope_def_field, norm_div]
          have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
            (fun x hx => hF_diff.differentiableAt (hUopen.mem_nhds (hK1U hx)))
            hMD (convex_closedBall a (7 * r / 4)) hw_in hu_in
          have hpos : 0 < ‖u - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huw)
          exact ((div_le_iff₀ hpos).mpr (by simpa [mul_comm] using hmvt)).trans (le_max_left _ _)
      · have hdist : r / 4 ≤ ‖u - w‖ := by
          have hw_gt : 7 * r / 4 < dist w a := by simpa [mem_closedBall, not_le] using hw_in
          have hu_le : dist u a ≤ 3 * r / 2 := mem_closedBall.mp hu
          have htri : dist w a ≤ dist w u + dist u a := dist_triangle w u a
          rw [dist_comm w u] at htri
          simp only [dist_eq_norm] at hw_gt hu_le htri
          linarith
        have hne : u ≠ w := fun h => by rw [h, sub_self, norm_zero] at hdist; linarith
        rw [dslope_of_ne _ hne, slope_def_field, norm_div]
        have hnum : ‖F u - F w‖ ≤ 2 * MF := by
          have h1 := hMF u (Or.inr (closedBall_subset_closedBall (by linarith) hu))
          have h2 := hMF w (Or.inl hw)
          linarith [norm_sub_le (F u) (F w)]
        exact (div_le_div₀ (by positivity) hnum (by positivity) hdist).trans (le_max_right _ _)
    rcases hM_exists with ⟨M, hM0, hM⟩
    have hdiff_dslope : ∀ w ∈ γ.trace, DifferentiableOn ℂ (dslope F w) U := fun w hw =>
      (Complex.differentiableOn_dslope (hUopen.mem_nhds (hsub hw))).mpr hF_diff
    have hK'_bdd : ∀ w ∈ γ.trace, ∀ z ∈ ball a r, ‖deriv (dslope F w) z‖ ≤ M / (r / 2) := by
      intro w hw z hz
      have hsub_z : closedBall z (r / 2) ⊆ closedBall a (3 * r / 2) := by
        intro u hu
        rw [mem_closedBall] at hu ⊢
        have hza : dist z a < r := mem_ball.mp hz
        linarith [dist_triangle u z a]
      have hsub_U : closedBall z (r / 2) ⊆ U := hsub_z.trans ((closedBall_subset_closedBall (by linarith)).trans hcb)
      rw [← Complex.cderiv_eq_deriv hUopen (hdiff_dslope w hw) (half_pos hr) hsub_U]
      exact Complex.norm_cderiv_le (half_pos hr) (fun u hu => hM w hw u (hsub_z (sphere_subset_closedBall hu)))
    have hcont_K' : ContinuousOn (fun w => deriv (dslope F w) a) γ.trace := by
      -- For `w ∈ γ.trace`, `deriv (dslope F w) a = cderiv (r / 2) (dslope F w) a`, which is a circle integral
      -- of `u ↦ (u - a)⁻² * dslope F u w` — even simpler: `deriv (dslope F w) a = dslope (dslope F a) a w`?
      -- Actually `deriv (fun z => dslope F z w) a = dslope (fun z => dslope F a z) a w`! Check:
      -- At `w ≠ a`: `d/dz [(F w - F z)/(w - z)]|_{z=a} = [F w - F a - F'(a)(w - a)] / (w - a)^2 = dslope (dslope F a) a w`!
      -- At `w = a`: `d/dz [dslope F a z]|_{z=a} = deriv (dslope F a) a = dslope (dslope F a) a a`!
      have heq_K' : ∀ w ∈ γ.trace, deriv (dslope F w) a = dslope (dslope F a) a w := by
        intro w hw
        by_cases hwa : w = a
        · subst hwa; rw [dslope_same]
        · have hne : w - a ≠ 0 := sub_ne_zero.mpr hwa
          have hev : dslope F w =ᶠ[𝓝 a] fun z => (F z - F w) / (z - w) := by
            filter_upwards [isOpen_ne.mem_nhds (Ne.symm hwa)] with z hz
            rw [dslope_of_ne _ hz, slope_def_field]
          have hd_num : HasDerivAt (fun z => F z - F w) (deriv F a) a :=
            (hF_diff.differentiableAt (hUopen.mem_nhds ha)).hasDerivAt.sub_const _
          have hd_den : HasDerivAt (fun z => z - w) 1 a := (hasDerivAt_id a).sub_const w
          have hd_q := hd_num.fun_div hd_den (sub_ne_zero.mpr (Ne.symm hwa))
          rw [hev.deriv_eq, hd_q.deriv, dslope_of_ne _ hwa, slope_def_field, dslope_of_ne _ hwa,
            slope_def_field, dslope_same]
          have hne' : a - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hwa)
          field_simp [hne, hne']; ring
      have hcont_dd : ContinuousOn (dslope (dslope F a) a) γ.trace := by
        have h1 : DifferentiableOn ℂ (dslope F a) U :=
          (Complex.differentiableOn_dslope (hUopen.mem_nhds ha)).mpr hF_diff
        have h2 : DifferentiableOn ℂ (dslope (dslope F a) a) U :=
          (Complex.differentiableOn_dslope (hUopen.mem_nhds ha)).mpr h1
        exact h2.continuousOn.mono hsub
      exact hcont_dd.congr heq_K'
    have hderiv_h1 := γ.hasDerivAt_integral (U := ball a r) (ball_mem_nhds a hr)
      (K := fun w z => dslope F z w) (K' := fun w z => deriv (dslope F w) z)
      (fun z hz => ((Complex.differentiableOn_dslope (hUopen.mem_nhds (hcb (ball_subset_closedBall (ball_subset_ball (by linarith) hz))))).mpr hF_diff).continuousOn.mono hsub)
      hcont_K'
      ⟨M / (r / 2), hK'_bdd⟩
      (fun w hw z hz => by
        have heq : (fun u => dslope F u w) = dslope F w := funext (fun u => hsym w u)
        rw [heq]
        exact ((hdiff_dslope w hw).differentiableAt (hUopen.mem_nhds (hcb (ball_subset_closedBall (ball_subset_ball (by linarith) hz))))).hasDerivAt)
    exact hderiv_h1.differentiableAt.differentiableWithinAt
  -- `h` is entire on `ℂ`!
  have hh_entire : Differentiable ℂ h := by
    intro z
    by_cases hzU : z ∈ U
    · have hev : h =ᶠ[𝓝 z] h₁ := Filter.eventually_of_mem (hUopen.mem_nhds hzU) hh_U
      exact (hh₁_diff.differentiableAt (hUopen.mem_nhds hzU)).congr_of_eventuallyEq hev
    · have hzV : z ∈ V := hcompl_sub hzU
      have hev : h =ᶠ[𝓝 z] h₂ := Filter.eventually_of_mem (hV_open.mem_nhds hzV) hh_V
      have hh₂_diff := (cauchyPoly_holomorphic_and_tendsto_zero γ (hF_diff.continuousOn.mono hsub)).1
      exact (hh₂_diff.differentiableAt (γ.isCompact_trace.isClosed.isOpen_compl.mem_nhds hzV.1)).congr_of_eventuallyEq hev
  -- `h z → 0` as `z → ∞` (outside a large closed ball containing `γ.trace`, `axisWind γ z = 0`, so `z ∈ V` and `h z = h₂ z → 0`)!
  have hh_zero_inf : Tendsto h (cocompact ℂ) (𝓝 0) := by
    have hh₂_lim := (cauchyPoly_holomorphic_and_tendsto_zero γ (hF_diff.continuousOn.mono hsub)).2
    refine hh₂_lim.congr' ?_
    obtain ⟨R, hR⟩ := γ.isCompact_trace.isBounded.subset_closedBall (0 : ℂ)
    filter_upwards [(isCompact_closedBall (0 : ℂ) (R + 1)).compl_mem_cocompact] with z hz
    have hz_gt : R + 1 < ‖z‖ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz; exact hz
    have hz_compl : z ∉ γ.trace := fun htr => by
      have := mem_closedBall_zero_iff.mp (hR htr); linarith
    have hunb : ¬ Bornology.IsBounded (connectedComponentIn γ.traceᶜ z) := by
      intro hbdd
      -- The complement of `closedBall 0 (R + 1)` is connected, unbounded, and contained in `γ.traceᶜ`!
      have hsub_ext : (closedBall (0 : ℂ) (R + 1))ᶜ ⊆ γ.traceᶜ := fun w hw htr =>
        hw (closedBall_subset_closedBall (by linarith) (hR htr))
      have hconn_ext : IsPreconnected ((closedBall (0 : ℂ) (R + 1))ᶜ) := by
        let R₀ : ℝ := max (R + 2) 1
        have hR₀_pos : 0 < R₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
        have hR₀_gt : R + 1 < R₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hpath : IsPathConnected ((closedBall (0 : ℂ) (R + 1))ᶜ) := by
          refine ⟨(R₀ : ℂ), ?_, fun w hw => ?_⟩
          · rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real,
              Real.norm_of_nonneg hR₀_pos.le, not_le]
            exact hR₀_gt
          · have hw_gt : R + 1 < ‖w‖ := by
              rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw; exact hw
            let r : ℝ := max R₀ ‖w‖
            have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos (le_max_left _ _)
            have hr_gt : R + 1 < r := lt_of_lt_of_le hR₀_gt (le_max_left _ _)
            have h1 : JoinedIn ((closedBall (0 : ℂ) (R + 1))ᶜ) (R₀ : ℂ) (r : ℂ) := by
              refine ⟨{
                toFun := fun t => (((1 - (t : ℝ)) * R₀ + (t : ℝ) * r : ℝ) : ℂ)
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp
              }, fun t => ?_⟩
              have ht0 : 0 ≤ (t : ℝ) := t.2.1
              have ht1 : (t : ℝ) ≤ 1 := t.2.2
              have hval : R₀ ≤ (1 - (t : ℝ)) * R₀ + (t : ℝ) * r := by
                nlinarith [le_max_left R₀ ‖w‖]
              dsimp only [Path.coe_mk_mk]
              rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real,
                Real.norm_of_nonneg (by linarith), not_le]
              linarith
            have h2 : JoinedIn ((closedBall (0 : ℂ) (R + 1))ᶜ) (r : ℂ)
                ((r : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I)) := by
              refine ⟨{
                toFun := fun t => (r : ℂ) * Complex.exp ((((t : ℝ) * Complex.arg w : ℝ) : ℂ) * I)
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp
              }, fun t => ?_⟩
              dsimp only [Path.coe_mk_mk]
              rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one, not_le]
              exact hr_gt
            have h3 : JoinedIn ((closedBall (0 : ℂ) (R + 1))ᶜ)
                ((r : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I)) w := by
              have hw_polar : (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * I) = w :=
                Complex.norm_mul_exp_arg_mul_I w
              refine ⟨{
                toFun := fun t =>
                  ((((1 - (t : ℝ)) * r + (t : ℝ) * ‖w‖ : ℝ) : ℂ) *
                    Complex.exp ((Complex.arg w : ℂ) * I))
                continuous_toFun := by fun_prop
                source' := by simp
                target' := by simp [hw_polar]
              }, fun t => ?_⟩
              have ht0 : 0 ≤ (t : ℝ) := t.2.1
              have ht1 : (t : ℝ) ≤ 1 := t.2.2
              have hrad : R + 1 < (1 - (t : ℝ)) * r + (t : ℝ) * ‖w‖ := by
                have hge : min r ‖w‖ ≤ (1 - (t : ℝ)) * r + (t : ℝ) * ‖w‖ := by
                  nlinarith [min_le_left r ‖w‖, min_le_right r ‖w‖]
                exact lt_of_lt_of_le (lt_min hr_gt hw_gt) hge
              have hrad_nn : 0 ≤ (1 - (t : ℝ)) * r + (t : ℝ) * ‖w‖ := by
                nlinarith [hr_pos.le, norm_nonneg w]
              dsimp only [Path.coe_mk_mk]
              rw [mem_compl_iff, mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg hrad_nn, Complex.norm_exp_ofReal_mul_I, mul_one, not_le]
              exact hrad
            exact (h1.trans h2).trans h3
        exact hpath.isConnected.isPreconnected
      have hz_ext : z ∈ (closedBall (0 : ℂ) (R + 1))ᶜ := hz
      have hle := hconn_ext.subset_connectedComponentIn hz_ext hsub_ext
      obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : ℂ)
      let big : ℂ := ((max (max R 0 + 2) (max M 0 + 2) : ℝ) : ℂ)
      have hbig_ext : big ∈ (closedBall (0 : ℂ) (R + 1))ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), not_le]
        have : max R 0 + 2 ≤ max (max R 0 + 2) (max M 0 + 2) := le_max_left _ _
        linarith [le_max_left R 0]
      have hbig_le : ‖big‖ ≤ M := mem_closedBall_zero_iff.mp (hM (hle hbig_ext))
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hbig_le
      have : max M 0 + 2 ≤ max (max R 0 + 2) (max M 0 + 2) := le_max_right _ _
      linarith [le_max_left M 0]
    exact (hh_V z ⟨hz_compl, axisWind_eq_zero_of_unbounded_component γ hclosed hz_compl hunb⟩).symm
  -- By Liouville's theorem, `h ≡ 0`!
  have hh_eq0 : ∀ z, h z = 0 := fun z =>
    congrFun (hh_entire.eq_const_of_tendsto_cocompact hh_zero_inf) z
  -- Evaluating at `z₀ ∈ U`: `0 = h z₀ = h₁ z₀ = ∫_γ dslope F z₀ = ∫_γ f`!
  have hval := hh_eq0 z₀
  rw [hh_U z₀ hz₀] at hval
  have heq_f : h₁ z₀ = AxisPath.integral γ f := by
    simp only [h₁, hdslope_F]
  exact heq_f.symm.trans hval

/-! ### Part 4: Axis-Aligned Path Connectedness, Global Primitives & Square Roots -/

/-- Every open connected subset `U ⊆ ℂ` is connected by axis-aligned polygonal paths inside `U`. -/
lemma exists_axisPath_of_isOpen_isConnected {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    {p q : ℂ} (hp : p ∈ U) (hq : q ∈ U) :
    ∃ γ : AxisPath, AxisPath.IsChain p q γ ∧ γ.trace ⊆ U := by
  let S : Set ℂ := {z ∈ U | ∃ γ : AxisPath, AxisPath.IsChain p z γ ∧ γ.trace ⊆ U}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, γ, hγ, hγU⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
    filter_upwards [ball_mem_nhds z (half_pos hr)] with w hw
    have hwU : w ∈ U := hball (ball_subset_ball (by linarith) hw)
    refine ⟨hwU, γ ++ [.horiz z.re w.re z.im, .vert w.re z.im w.im], ?_, ?_⟩
    · refine AxisPath.isChain_append hγ ⟨?_, ?_, ?_⟩
      · simp [AxisSeg.start, Complex.re_add_im]
      · simp [AxisSeg.start, AxisSeg.stop]
      · simp [AxisPath.IsChain, AxisSeg.stop, Complex.re_add_im]
    · rw [AxisPath.trace_append]
      refine union_subset hγU ?_
      intro u hu
      have hdist_wz : ‖w - z‖ < r / 2 := mem_ball_iff_norm.mp hw
      have hre_diff : |w.re - z.re| < r / 2 :=
        lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hdist_wz
      have him_diff : |w.im - z.im| < r / 2 :=
        lt_of_le_of_lt (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)) hdist_wz
      rcases mem_iUnion₂.mp hu with ⟨seg, hseg, huseg⟩
      have hseg_cases : seg = .horiz z.re w.re z.im ∨ seg = .vert w.re z.im w.im := by
        simpa using hseg
      rcases hseg_cases with rfl | rfl
      · rcases huseg with ⟨t, ht, rfl⟩
        apply hball
        rw [mem_ball, dist_eq_norm]
        have hsub : ((t : ℂ) + (z.im : ℂ) * I) - z = ((t - z.re : ℝ) : ℂ) := by
          apply Complex.ext <;> simp
        rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |t - z.re| ≤ |w.re - z.re| := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
            linarith [le_abs_self (w.re - z.re), neg_abs_le (w.re - z.re)]
        linarith
      · rcases huseg with ⟨t, ht, rfl⟩
        apply hball
        rw [mem_ball, dist_eq_norm]
        have hsub : ((w.re : ℂ) + (t : ℂ) * I) - z = ((w.re - z.re : ℝ) : ℂ) + ((t - z.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hsub]
        have h1 : |t - z.im| ≤ |w.im - z.im| := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
            linarith [le_abs_self (w.im - z.im), neg_abs_le (w.im - z.im)]
        calc ‖((w.re - z.re : ℝ) : ℂ) + ((t - z.im : ℝ) : ℂ) * I‖
            ≤ ‖((w.re - z.re : ℝ) : ℂ)‖ + ‖((t - z.im : ℝ) : ℂ) * I‖ := norm_add_le _ _
          _ = |w.re - z.re| + |t - z.im| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ < r := by linarith
  have hSc_open : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hznotS⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
    filter_upwards [ball_mem_nhds z (half_pos hr)] with w hw
    have hwU : w ∈ U := hball (ball_subset_ball (by linarith) hw)
    refine ⟨hwU, fun hwS => hznotS ⟨hzU, ?_⟩⟩
    rcases hwS.2 with ⟨γ, hγ, hγU⟩
    -- Append the 2-segment wedge from `w` to `z` inside `ball z r ⊆ U`!
    refine ⟨γ ++ [.horiz w.re z.re w.im, .vert z.re w.im z.im], ?_, ?_⟩
    · refine AxisPath.isChain_append hγ ⟨?_, ?_, ?_⟩
      · simp [AxisSeg.start, Complex.re_add_im]
      · simp [AxisSeg.start, AxisSeg.stop]
      · simp [AxisPath.IsChain, AxisSeg.stop, Complex.re_add_im]
    · rw [AxisPath.trace_append]
      refine union_subset hγU ?_
      intro u hu
      have hdist_wz : ‖w - z‖ < r / 2 := mem_ball_iff_norm.mp hw
      have hre_diff : |w.re - z.re| < r / 2 :=
        lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)) hdist_wz
      have him_diff : |w.im - z.im| < r / 2 :=
        lt_of_le_of_lt (by simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)) hdist_wz
      rcases mem_iUnion₂.mp hu with ⟨seg, hseg, huseg⟩
      have hseg_cases : seg = .horiz w.re z.re w.im ∨ seg = .vert z.re w.im z.im := by
        simpa using hseg
      rcases hseg_cases with rfl | rfl
      · rcases huseg with ⟨t, ht, rfl⟩
        apply hball
        rw [mem_ball, dist_eq_norm]
        have hsub : ((t : ℂ) + (w.im : ℂ) * I) - z = ((t - z.re : ℝ) : ℂ) + ((w.im - z.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hsub]
        have h1 : |t - z.re| ≤ |w.re - z.re| := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
            linarith [le_abs_self (w.re - z.re), neg_abs_le (w.re - z.re)]
        calc ‖((t - z.re : ℝ) : ℂ) + ((w.im - z.im : ℝ) : ℂ) * I‖
            ≤ ‖((t - z.re : ℝ) : ℂ)‖ + ‖((w.im - z.im : ℝ) : ℂ) * I‖ := norm_add_le _ _
          _ = |t - z.re| + |w.im - z.im| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ < r := by linarith
      · rcases huseg with ⟨t, ht, rfl⟩
        apply hball
        rw [mem_ball, dist_eq_norm]
        have hsub : ((z.re : ℂ) + (t : ℂ) * I) - z = ((t - z.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |t - z.im| ≤ |w.im - z.im| := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
            linarith [le_abs_self (w.im - z.im), neg_abs_le (w.im - z.im)]
        linarith
  by_contra hnot
  have hq_notS : q ∉ S := fun hqS => hnot hqS.2
  have hp_S : p ∈ S := ⟨hp, [], rfl, by simp [AxisPath.trace]⟩
  have hcov : U ⊆ S ∪ (U \ S) := fun z hz => by by_cases h : z ∈ S <;> simp [hz, h]
  obtain ⟨w, _, hwS, _, hwnotS⟩ :=
    hUc.isPreconnected S (U \ S) hS_open hSc_open hcov ⟨p, hp, hp_S⟩ ⟨q, hq, hq, hq_notS⟩
  exact hwnotS hwS

/-- Every holomorphic function on an open connected no-holes set `U ⊆ ℂ` has a global primitive. -/
theorem exists_primitive_of_hasNoHoles {U : Set ℂ} (hU : HasNoHoles U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  obtain ⟨z₀, hz₀⟩ := hU.2.1.nonempty
  have hpath : ∀ z ∈ U, ∃ γ : AxisPath, AxisPath.IsChain z₀ z γ ∧ γ.trace ⊆ U :=
    fun z hz => exists_axisPath_of_isOpen_isConnected hU.1 hU.2.1 hz₀ hz
  let F : ℂ → ℂ := fun z =>
    if hz : z ∈ U then AxisPath.integral (hpath z hz).choose f else 0
  have hF_eq : ∀ z ∈ U, ∀ γ : AxisPath, AxisPath.IsChain z₀ z γ → γ.trace ⊆ U →
      F z = AxisPath.integral γ f := by
    intro z hz γ hγ hγU
    simp only [F, hz, ↓reduceDIte]
    set γ₀ := (hpath z hz).choose
    have hγ₀ := (hpath z hz).choose_spec
    have hclosed : AxisPath.IsChain z₀ z₀ (γ₀ ++ γ.rev) :=
      AxisPath.isChain_append hγ₀.1 (AxisPath.isChain_rev hγ)
    have htr : (γ₀ ++ γ.rev).trace ⊆ U := by
      rw [AxisPath.trace_append, AxisPath.trace_rev]
      exact union_subset hγ₀.2 hγU
    have hzero := axisPath_integral_eq_zero_of_hasNoHoles hU (γ₀ ++ γ.rev) hclosed htr hf
    rw [AxisPath.integral_append, AxisPath.integral_rev] at hzero
    linear_combination hzero
  refine ⟨F, fun z hz => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.1.mem_nhds hz)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hfcont : ContinuousAt f z := (hf.differentiableAt (hU.1.mem_nhds hz)).continuousAt
  obtain ⟨δ₀, hδ₀, hδ₀_cont⟩ := Metric.continuousAt_iff.mp hfcont (ε / 2) (half_pos hε)
  let δ : ℝ := min (r / 2) (δ₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos hδ₀)
  filter_upwards [ball_mem_nhds z hδ] with w hw
  have hdist_wz : ‖w - z‖ < δ := mem_ball_iff_norm.mp hw
  have hw_ball : w ∈ ball z r := by
    rw [mem_ball_iff_norm]
    exact lt_of_lt_of_le hdist_wz ((min_le_left _ _).trans (by linarith))
  have hwU : w ∈ U := hball hw_ball
  obtain ⟨γz, hγz, hγzU⟩ := hpath z hz
  let seg1 : AxisSeg := .horiz z.re w.re z.im
  let seg2 : AxisSeg := .vert w.re z.im w.im
  let wedge : AxisPath := [seg1, seg2]
  have hwedge_chain : AxisPath.IsChain z w wedge := by
    refine ⟨?_, ?_, ?_⟩
    · simp [seg1, AxisSeg.start, Complex.re_add_im]
    · simp [seg1, seg2, AxisSeg.start, AxisSeg.stop]
    · simp [AxisPath.IsChain, seg2, AxisSeg.stop, Complex.re_add_im]
  have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
  have him_le : |w.im - z.im| ≤ ‖w - z‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
  have hwedge_dist : ∀ u ∈ wedge.trace, ‖u - z‖ < 2 * δ := by
    intro u hu
    rcases mem_iUnion₂.mp hu with ⟨seg, hseg, huseg⟩
    have hcases : seg = seg1 ∨ seg = seg2 := by simpa [wedge] using hseg
    rcases hcases with rfl | rfl
    · rcases huseg with ⟨t, ht, rfl⟩
      have hsub : ((t : ℂ) + (z.im : ℂ) * I) - z = ((t - z.re : ℝ) : ℂ) := by apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |t - z.re| ≤ |w.re - z.re| := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (w.re - z.re), neg_abs_le (w.re - z.re)]
      linarith
    · rcases huseg with ⟨t, ht, rfl⟩
      have hsub : ((w.re : ℂ) + (t : ℂ) * I) - z = ((w.re - z.re : ℝ) : ℂ) + ((t - z.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hsub]
      have h1 : |t - z.im| ≤ |w.im - z.im| := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (w.im - z.im), neg_abs_le (w.im - z.im)]
      calc ‖((w.re - z.re : ℝ) : ℂ) + ((t - z.im : ℝ) : ℂ) * I‖
          ≤ ‖((w.re - z.re : ℝ) : ℂ)‖ + ‖((t - z.im : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = |w.re - z.re| + |t - z.im| := by
            rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs]
        _ < 2 * δ := by linarith
  have hwedge_ball : wedge.trace ⊆ ball z r := fun u hu => by
    rw [mem_ball_iff_norm]
    exact lt_of_lt_of_le (hwedge_dist u hu) (by linarith [min_le_left (r / 2) (δ₀ / 2)])
  have hFw := hF_eq w hwU (γz ++ wedge) (AxisPath.isChain_append hγz hwedge_chain)
    (by rw [AxisPath.trace_append]; exact union_subset hγzU (hwedge_ball.trans hball))
  have hFz := hF_eq z hz γz hγz hγzU
  rw [AxisPath.integral_append] at hFw
  have hconst_int : AxisPath.integral wedge (fun _ => f z) = (w - z) * f z := by
    have hftc := wedge.integral_deriv_eq_sub hwedge_chain
      (F := fun u => u * f z) (F' := fun _ => f z)
      (fun u _ => by simpa using (hasDerivAt_id' u).mul_const (f z))
      continuousOn_const
    rw [hftc]; ring
  have hdiff_eq : F w - F z - (w - z) • f z = AxisPath.integral wedge (fun u => f u - f z) := by
    rw [smul_eq_mul, ← hconst_int, wedge.integral_sub (hf.continuousOn.mono (hwedge_ball.trans hball)) continuousOn_const]
    linear_combination hFw - hFz
  rw [hdiff_eq]
  have hbound : ∀ u ∈ wedge.trace, ‖f u - f z‖ ≤ ε / 2 := fun u hu => by
    have hlt : dist u z < δ₀ := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le (hwedge_dist u hu) (by linarith [min_le_right (r / 2) (δ₀ / 2)])
    exact (dist_eq_norm (f u) (f z) ▸ hδ₀_cont hlt).le
  have hlen : wedge.len ≤ 2 * ‖w - z‖ := by
    simp only [wedge, seg1, seg2, AxisPath.len, AxisSeg.len, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    linarith
  calc ‖AxisPath.integral wedge (fun u => f u - f z)‖
      ≤ (ε / 2) * wedge.len := wedge.norm_integral_le (half_pos hε).le hbound
    _ ≤ (ε / 2) * (2 * ‖w - z‖) := mul_le_mul_of_nonneg_left hlen (half_pos hε).le
    _ = ε * ‖w - z‖ := by ring

/-- Every open connected no-holes domain `U ⊆ ℂ` is analytically simply connected (every
    nonvanishing holomorphic function admits a holomorphic logarithm and square root). -/
theorem isAnalyticallySimplyConnected_of_hasNoHoles {U : Set ℂ} (hU : HasNoHoles U) :
    IsAnalyticallySimplyConnected U := by
  refine ⟨hU.1, hU.2.1, fun g hg hgnz => ?_⟩
  have hlog_deriv : DifferentiableOn ℂ (fun z => deriv g z / g z) U :=
    (hg.deriv hU.1).div hg hgnz
  obtain ⟨L, hL⟩ := exists_primitive_of_hasNoHoles hU hlog_deriv
  obtain ⟨z₀, hz₀⟩ := hU.2.1.nonempty
  -- `q z := g z * exp (-L z)` has derivative `0` on open connected `U`, hence is constant!
  let q : ℂ → ℂ := fun z => g z * Complex.exp (-L z)
  have hq_deriv : ∀ z ∈ U, HasDerivAt q 0 z := by
    intro z hz
    have h1 := (hg.differentiableAt (hU.1.mem_nhds hz)).hasDerivAt
    have h2 := ((hL z hz).neg.cexp)
    have h3 := h1.mul h2
    convert h3 using 1
    have hnz : g z ≠ 0 := hgnz z hz
    field_simp [hnz]
    ring
  have hq_const : ∀ z ∈ U, q z = q z₀ :=
    eq_const_of_hasDerivAt_zero_on_open hU.1 hU.2.1.isPreconnected hq_deriv hz₀
  -- Pick a complex square root `s` of `q z₀` via `Complex.exp (Complex.log (q z₀) / 2)`.
  have hqz0_ne : q z₀ ≠ 0 := mul_ne_zero (hgnz z₀ hz₀) (Complex.exp_ne_zero _)
  let s : ℂ := Complex.exp (Complex.log (q z₀) / 2)
  have hs_sq : s ^ 2 = q z₀ := by
    rw [show s = Complex.exp (Complex.log (q z₀) / 2) from rfl, sq, ← Complex.exp_add, add_halves,
      Complex.exp_log hqz0_ne]
  let h : ℂ → ℂ := fun z => s * Complex.exp (L z / 2)
  refine ⟨h, fun z hz => ?_, fun z hz => ?_⟩
  · exact (((hL z hz).div_const 2).cexp.const_mul s).differentiableAt.differentiableWithinAt
  · rw [show h z = s * Complex.exp (L z / 2) from rfl, mul_pow, hs_sq, sq, ← Complex.exp_add,
      add_halves, ← hq_const z hz]
    simp [q, mul_assoc, ← Complex.exp_add]

/-! ### Part 5: Maximum-Modulus No-Holes Criterion for Polynomial Preimage Components -/

/-- Any connected component `U` of `{z | ‖P.eval z - w₀‖ < r}` (for a nonconstant polynomial `P`)
    has no holes, hence admits a full biholomorphic Riemann map `φ : U ≃ 𝔻`. -/
theorem hasNoHoles_polySublevel_component (P : ℂ[X]) (w₀ : ℂ) (r : ℝ)
    (hdeg : 1 ≤ P.natDegree) {c : ℂ} (hc : ‖P.eval c - w₀‖ < r) :
    HasNoHoles (connectedComponentIn {z : ℂ | ‖P.eval z - w₀‖ < r} c) := by
  set S : Set ℂ := {z : ℂ | ‖P.eval z - w₀‖ < r}
  set U : Set ℂ := connectedComponentIn S c
  have hS_open : IsOpen S := isOpen_lt (continuous_norm.comp (P.continuous.sub continuous_const)) continuous_const
  have hU_open : IsOpen U := hS_open.connectedComponentIn
  have hU_conn : IsConnected U := ⟨⟨c, mem_connectedComponentIn hc⟩, isPreconnected_connectedComponentIn⟩
  refine ⟨hU_open, hU_conn, fun W hW_open hW_conn hW_bdd hW_front => ?_⟩
  -- On `frontier W ⊆ U ⊆ S`, `‖P z - w₀‖ < r`. By compactness of `frontier W`, `max_{frontier W} ‖P - w₀‖ < r`!
  have hW_ne : W.Nonempty := hW_conn.nonempty
  have hfront_ne : (frontier W).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    -- In connected `ℂ`, a nonempty proper open set has nonempty frontier; bounded `W` is proper!
    have hW_closed : IsClosed W := by
      rw [← closure_eq_iff_isClosed]
      refine Subset.antisymm (fun x hx => ?_) subset_closure
      by_contra hxW
      have hxfr : x ∈ frontier W := ⟨hx, by rwa [hW_open.interior_eq]⟩
      rw [hempty] at hxfr; exact hxfr
    have hclopen : IsClopen W := ⟨hW_closed, hW_open⟩
    have hW_univ : W = univ := isClopen_iff.mp hclopen |>.resolve_left hW_ne.ne_empty
    obtain ⟨M, hM⟩ := hW_bdd.subset_closedBall (0 : ℂ)
    have hbig : ((max M 0 + 1 : ℝ) : ℂ) ∈ W := by rw [hW_univ]; trivial
    have hle := mem_closedBall_zero_iff.mp (hM hbig)
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hle
    linarith [le_max_left M 0]
  have hfront_comp : IsCompact (frontier W) := (Metric.isCompact_of_isClosed_isBounded isClosed_closure hW_bdd.closure).of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcont : ContinuousOn (fun z => ‖P.eval z - w₀‖) (frontier W) :=
    (continuous_norm.comp (P.continuous.sub continuous_const)).continuousOn
  obtain ⟨zmax, hzmax, hmax⟩ := hfront_comp.exists_isMaxOn hfront_ne hcont
  have hzmax_lt : ‖P.eval zmax - w₀‖ < r := connectedComponentIn_subset S c (hW_front hzmax)
  have hW_sub_S : W ⊆ S := fun z hz => by
    have hdiff : DiffContOnCl ℂ (fun u => P.eval u - w₀) W :=
      (P.differentiable.sub (differentiable_const w₀)).diffContOnCl
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hW_bdd hdiff
      (fun u hu => hmax hu) (subset_closure hz)
    exact lt_of_le_of_lt hle hzmax_lt
  -- `W ∪ U` is connected (since `zmax ∈ frontier W ⊆ closure W ∩ U`) and contained in `S`, so `W ⊆ U`!
  have hcl_inter : (closure W ∩ U).Nonempty := ⟨zmax, frontier_subset_closure hzmax, hW_front hzmax⟩
  have hWU_conn : IsPreconnected (W ∪ U) := by
    have hW_cl : IsPreconnected (W ∪ {zmax}) :=
      hW_conn.isPreconnected.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.mpr (frontier_subset_closure hzmax)))
    have h1 := hW_cl.union zmax (Or.inr rfl) (hW_front hzmax) hU_conn.isPreconnected
    have heq : (W ∪ {zmax}) ∪ U = W ∪ U := by
      ext x; constructor
      · rintro ((hx | rfl) | hx)
        · exact Or.inl hx
        · exact Or.inr (hW_front hzmax)
        · exact Or.inr hx
      · rintro (hx | hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr hx
    rwa [heq] at h1
  have hWU_sub : W ∪ U ⊆ S := union_subset hW_sub_S (connectedComponentIn_subset S c)
  have hle := hWU_conn.subset_connectedComponentIn (Or.inr (mem_connectedComponentIn hc)) hWU_sub
  exact subset_union_left.trans hle

end DualSmale.Proofs
end
end
