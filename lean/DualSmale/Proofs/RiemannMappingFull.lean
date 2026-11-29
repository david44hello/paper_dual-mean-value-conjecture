/-
DualSmale — Montel's theorem, Hurwitz's theorem, and the planar Riemann mapping theorem
for analytically simply connected open subsets of ℂ.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open Complex Filter Metric Set Topology
open scoped Topology Classical

/-- An open connected subset `U ⊆ ℂ` is analytically simply connected if every nonvanishing
    holomorphic function on `U` admits a holomorphic square root on `U`. -/
def IsAnalyticallySimplyConnected (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsConnected U ∧
  ∀ g : ℂ → ℂ, DifferentiableOn ℂ g U → (∀ z ∈ U, g z ≠ 0) →
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ ∀ z ∈ U, h z ^ 2 = g z

/-! ### Part 1: Möbius Automorphisms of the Unit Disc -/

/-- Möbius automorphism `z ↦ (z - a) / (1 - conj a * z)` of the open unit disc. -/
def mobiusDisk (a z : ℂ) : ℂ :=
  (z - a) / (1 - star a * z)

lemma mobiusDisk_denom_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - star a * z ≠ 0 := by
  intro h
  have h1 : ‖star a * z‖ = 1 := by
    have : star a * z = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one]
  rw [norm_mul, norm_star] at h1
  have : ‖a‖ * ‖z‖ < 1 := by nlinarith [norm_nonneg a, norm_nonneg z]
  linarith

lemma mobiusDisk_norm_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖mobiusDisk a z‖ < 1 := by
  have hd : 1 - star a * z ≠ 0 := mobiusDisk_denom_ne_zero ha hz.le
  rw [mobiusDisk, norm_div, div_lt_one (norm_pos_iff.mpr hd)]
  have hsq : ‖z - a‖ ^ 2 < ‖1 - star a * z‖ ^ 2 := by
    have hdiff : ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have ha2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    linarith [mul_pos ha2 hz2]
  nlinarith [norm_nonneg (z - a), norm_nonneg (1 - star a * z)]

lemma mobiusDisk_inv {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    mobiusDisk (-a) (mobiusDisk a z) = z := by
  have hd1 : 1 - star a * z ≠ 0 := mobiusDisk_denom_ne_zero ha hz.le
  have h1a : (1 : ℂ) - star a * a ≠ 0 := mobiusDisk_denom_ne_zero ha ha.le
  have hnum : (z - a) / (1 - star a * z) + a = z * (1 - star a * a) / (1 - star a * z) := by
    rw [div_add' _ _ _ hd1]; congr 1; ring
  have hden : 1 + star a * ((z - a) / (1 - star a * z)) = (1 - star a * a) / (1 - star a * z) := by
    rw [mul_div_assoc', one_add_div hd1]; congr 1; ring
  simp only [mobiusDisk, star_neg, neg_mul, sub_neg_eq_add, hnum, hden]
  rw [div_div_div_cancel_right₀ hd1, mul_div_cancel_right₀ z h1a]

lemma mobiusDisk_self (a : ℂ) : mobiusDisk a a = 0 := by
  simp [mobiusDisk]

lemma mobiusDisk_zero (a : ℂ) : mobiusDisk a 0 = -a := by
  simp [mobiusDisk]

lemma hasDerivAt_mobiusDisk {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    HasDerivAt (mobiusDisk a) ((1 - star a * a) / (1 - star a * z) ^ 2) z := by
  have hd : 1 - star a * z ≠ 0 := mobiusDisk_denom_ne_zero ha hz
  have hnum : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have hmul : HasDerivAt (fun w : ℂ => star a * w) (star a) z := by
    simpa using (hasDerivAt_id z).const_mul (star a)
  have hden : HasDerivAt (fun w : ℂ => 1 - star a * w) (-star a) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub hmul
  have hq : HasDerivAt (fun w : ℂ => (w - a) / (1 - star a * w))
      ((1 * (1 - star a * z) - (z - a) * -star a) / (1 - star a * z) ^ 2) z :=
    hnum.fun_div hden hd
  have hval : (1 * (1 - star a * z) - (z - a) * -star a) / (1 - star a * z) ^ 2 =
      (1 - star a * a) / (1 - star a * z) ^ 2 := by ring
  rw [hval] at hq
  exact hq

lemma differentiableOn_mobiusDisk {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mobiusDisk a) (ball 0 1) := fun z hz =>
  (hasDerivAt_mobiusDisk ha (mem_ball_zero_iff.mp hz).le).differentiableAt.differentiableWithinAt

lemma norm_deriv_mobiusDisk_self {a : ℂ} (ha : ‖a‖ < 1) :
    ‖deriv (mobiusDisk a) a‖ = (1 - ‖a‖ ^ 2)⁻¹ := by
  have hd := hasDerivAt_mobiusDisk ha ha.le
  rw [hd.deriv]
  have h1 : (1 : ℂ) - star a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hdiv : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ 2 =
      (((1 - ‖a‖ ^ 2 : ℝ) : ℂ))⁻¹ := by
    field_simp [hne]
  rw [h1, hdiv, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]

lemma norm_deriv_mobiusDisk_zero {a : ℂ} (ha : ‖a‖ < 1) :
    ‖deriv (mobiusDisk a) 0‖ = 1 - ‖a‖ ^ 2 := by
  have hd := hasDerivAt_mobiusDisk ha (by norm_num : ‖(0 : ℂ)‖ ≤ 1)
  rw [hd.deriv, mul_zero, sub_zero, one_pow, div_one]
  have h1 : (1 : ℂ) - star a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [h1, Complex.norm_real, Real.norm_of_nonneg hpos.le]

/-! ### Part 2: Montel's Theorem on Open Subsets of `ℂ` -/

/-- Uniform Lipschitz bound on a ball inside `U` for holomorphic functions bounded by `M`. -/
lemma norm_sub_le_of_holomorphic_bounded {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} {M r : ℝ}
    (_hM : 0 ≤ M) (hr : 0 < r) (hf : DifferentiableOn ℂ f U)
    (hbound : ∀ z ∈ U, ‖f z‖ ≤ M) {c : ℂ} (hball : closedBall c r ⊆ U)
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ ball c (r / 2)) (hw₂ : w₂ ∈ ball c (r / 2)) :
    ‖f w₁ - f w₂‖ ≤ (2 * M / r) * ‖w₁ - w₂‖ := by
  have hhalf : 0 < r / 2 := half_pos hr
  have hdiff_ball : ∀ w ∈ ball c (r / 2), DifferentiableAt ℂ f w := fun w hw =>
    hf.differentiableAt (hU.mem_nhds (hball (ball_subset_closedBall (ball_subset_ball (by linarith) hw))))
  have hderiv_le : ∀ w ∈ ball c (r / 2), ‖deriv f w‖ ≤ 2 * M / r := by
    intro w hw
    have hsub : closedBall w (r / 2) ⊆ U := by
      refine Subset.trans (fun u hu => ?_) hball
      rw [mem_closedBall] at hu ⊢
      have hwc : dist w c < r / 2 := mem_ball.mp hw
      linarith [dist_triangle u w c]
    have hcderiv := Complex.cderiv_eq_deriv hU hf hhalf hsub
    rw [← hcderiv]
    have hle := Complex.norm_cderiv_le (f := f) (z := w) (M := M) hhalf
      (fun u hu => hbound u (hsub (sphere_subset_closedBall hu)))
    rwa [div_div_eq_mul_div, mul_comm M 2] at hle
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le hdiff_ball hderiv_le
    (convex_ball c (r / 2)) hw₂ hw₁
  simpa only [mul_comm] using hmvt

/-- Uniformly bounded holomorphic functions on an open set `U` have a subsequence converging
    uniformly on any compact subset `K ⊆ U`. -/
lemma montel_on_compact {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {M : ℝ} (hM : 0 ≤ M) (f : ℕ → ℂ → ℂ)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U) (hbound : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ ContinuousOn g K ∧
      TendstoUniformlyOn (fun n => f (φ n)) g atTop K := by
  obtain ⟨r, hr, hthick⟩ : ∃ r > 0, ∀ z ∈ K, closedBall z r ⊆ U := by
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU hKU
    refine ⟨δ / 2, half_pos hδ, fun z hz w hw => hsub ?_⟩
    rw [Metric.mem_thickening_iff]
    exact ⟨z, hz, lt_of_le_of_lt (mem_closedBall.mp hw) (half_lt_self hδ)⟩
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  haveI : CompactSpace (closedBall (0 : ℂ) M) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 M)
  let F : ℕ → BoundedContinuousFunction K (closedBall (0 : ℂ) M) := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z => ⟨f n z.1, mem_closedBall_zero_iff.mpr (hbound n z.1 (hKU z.2))⟩,
        ((hf n).continuousOn.mono hKU).restrict.subtype_mk _⟩
  let A : Set (BoundedContinuousFunction K (closedBall (0 : ℂ) M)) := closure (range F)
  have hEquiRange : Equicontinuous (fun i : A => (i.1 : K → closedBall (0 : ℂ) M)) := by
    intro z
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    let L : ℝ := 2 * M / r + 1
    have hL : 0 < L := by positivity
    refine ⟨ball z (min (r / 2) (ε / (4 * L))),
      ball_mem_nhds z (lt_min (half_pos hr) (div_pos hε (by positivity))),
      fun w₁ hw₁ w₂ hw₂ ⟨h, hh⟩ => ?_⟩
    have hw₁' : w₁.1 ∈ ball z.1 (r / 2) := lt_of_lt_of_le (mem_ball.mp hw₁) (min_le_left _ _)
    have hw₂' : w₂.1 ∈ ball z.1 (r / 2) := lt_of_lt_of_le (mem_ball.mp hw₂) (min_le_left _ _)
    have hw₁e : dist w₁.1 z.1 < ε / (4 * L) := lt_of_lt_of_le (mem_ball.mp hw₁) (min_le_right _ _)
    have hw₂e : dist w₂.1 z.1 < ε / (4 * L) := lt_of_lt_of_le (mem_ball.mp hw₂) (min_le_right _ _)
    have hw12 : ‖w₁.1 - w₂.1‖ < ε / (2 * L) := by
      have htri : dist w₁.1 w₂.1 ≤ dist w₁.1 z.1 + dist w₂.1 z.1 := dist_triangle_right w₁.1 w₂.1 z.1
      rw [dist_eq_norm] at htri
      have h1 : dist w₁.1 z.1 < ε / (4 * L) := hw₁e
      have h2 : dist w₂.1 z.1 < ε / (4 * L) := hw₂e
      have h3 : ε / (4 * L) + ε / (4 * L) = ε / (2 * L) := by ring
      linarith
    obtain ⟨g, ⟨n, rfl⟩, hdist_hg⟩ := Metric.mem_closure_iff.mp hh (ε / 4) (by positivity)
    have hd1 : dist (h w₁) (F n w₁) < ε / 4 :=
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist w₁) hdist_hg
    have hd2 : dist (h w₂) (F n w₂) < ε / 4 :=
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist w₂) hdist_hg
    have hlip := norm_sub_le_of_holomorphic_bounded hU hM hr (hf n) (hbound n)
      (hthick z.1 z.2) hw₁' hw₂'
    have hdFn : dist (F n w₁) (F n w₂) ≤ (2 * M / r) * ‖w₁.1 - w₂.1‖ := by
      change dist (f n w₁.1) (f n w₂.1) ≤ (2 * M / r) * ‖w₁.1 - w₂.1‖
      rw [dist_eq_norm]; exact hlip
    have hmid : (2 * M / r) * ‖w₁.1 - w₂.1‖ < ε / 2 := by
      have h1 : 2 * M / r < L := by linarith
      have h2 : (2 * M / r) * ‖w₁.1 - w₂.1‖ ≤ L * ‖w₁.1 - w₂.1‖ :=
        mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
      have h3 : L * ‖w₁.1 - w₂.1‖ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left hw12 hL
      have h4 : L * (ε / (2 * L)) = ε / 2 := by field_simp [hL.ne']
      linarith
    have htri : dist (h w₁) (h w₂) ≤ dist (h w₁) (F n w₁) + dist (F n w₁) (F n w₂) + dist (F n w₂) (h w₂) :=
      dist_triangle4 _ _ _ _
    rw [dist_comm (F n w₂) (h w₂)] at htri
    linarith
  have hComp : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₁ A isClosed_closure hEquiRange
  obtain ⟨g0, _, φ, hφ, hlim⟩ := hComp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let g : ℂ → ℂ := fun z => if hz : z ∈ K then (g0 ⟨z, hz⟩).1 else 0
  refine ⟨φ, g, hφ, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hfun : K.domRestrict g = fun z : K => (g0 z).1 := by
      ext z; simp [g, z.2]
    rw [hfun]
    exact continuous_subtype_val.comp g0.continuous
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ε hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z hz
    have hle := BoundedContinuousFunction.dist_coe_le_dist (f := F (φ n)) (g := g0) ⟨z, hz⟩
    have hlt : dist (f (φ n) z) (g0 ⟨z, hz⟩).1 < ε := lt_of_le_of_lt hle (hN n hn)
    rw [show g z = (g0 ⟨z, hz⟩).1 by simp [g, hz], dist_comm]
    exact hlt

/-- Compact exhaustion of an open set `U ⊆ ℂ` with `K k ⊆ interior (K (k + 1))` and `⋃ k, K k = U`. -/
lemma exists_open_compact_exhaustion {U : Set ℂ} (hU : IsOpen U) :
    ∃ K : ℕ → Set ℂ, (∀ k, IsCompact (K k)) ∧ (∀ k, K k ⊆ U) ∧
      (∀ k, K k ⊆ interior (K (k + 1))) ∧ (⋃ k, K k) = U := by
  by_cases hUuniv : U = univ
  · refine ⟨fun k => closedBall 0 (k + 1 : ℝ), fun k => isCompact_closedBall _ _,
      fun _ => by simp [hUuniv], fun k z hz => ?_, ?_⟩
    · refine interior_mono ball_subset_closedBall ?_
      rw [isOpen_ball.interior_eq, mem_ball_zero_iff]
      have : ‖z‖ ≤ (k : ℝ) + 1 := mem_closedBall_zero_iff.mp hz
      push_cast; linarith
    · ext z
      simp only [hUuniv, mem_iUnion, mem_closedBall_zero_iff, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
      exact ⟨k, by linarith⟩
  · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (by simpa [Set.compl_empty_iff] using hUuniv)
    let K : ℕ → Set ℂ := fun k =>
      closedBall (0 : ℂ) ((k : ℝ) + 1) ∩ {z : ℂ | (1 : ℝ) / ((k : ℝ) + 1) ≤ Metric.infDist z Uᶜ}
    refine ⟨K, ?_, ?_, ?_, ?_⟩
    · intro k
      refine (isCompact_closedBall (0 : ℂ) ((k : ℝ) + 1)).inter_right ?_
      exact isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
    · intro k z hz
      have hpos : 0 < Metric.infDist z Uᶜ := lt_of_lt_of_le (by positivity) hz.2
      exact of_not_not fun hnot => hpos.ne' (Metric.infDist_zero_of_mem hnot)
    · intro k z hz
      let V : Set ℂ := ball (0 : ℂ) ((k : ℝ) + 2) ∩ {w : ℂ | (1 : ℝ) / ((k : ℝ) + 2) < Metric.infDist w Uᶜ}
      have hVopen : IsOpen V :=
        isOpen_ball.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt Uᶜ))
      have hVsub : V ⊆ K (k + 1) := by
        rintro w ⟨hw1, hw2⟩
        have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
        refine ⟨?_, ?_⟩
        · rw [mem_closedBall_zero_iff, hcast]
          exact (mem_ball_zero_iff.mp hw1).le
        · change (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤ Metric.infDist w Uᶜ
          rw [hcast]
          exact le_of_lt hw2
      have hzV : z ∈ V := by
        refine ⟨?_, ?_⟩
        · rw [mem_ball_zero_iff]
          have : ‖z‖ ≤ (k : ℝ) + 1 := mem_closedBall_zero_iff.mp hz.1
          linarith
        · have hlt : (1 : ℝ) / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) := by gcongr; linarith
          exact lt_of_lt_of_le hlt hz.2
      have hz_int : z ∈ interior V := by rw [hVopen.interior_eq]; exact hzV
      exact interior_mono hVsub hz_int
    · ext z
      simp only [mem_iUnion, K, mem_inter_iff, mem_closedBall_zero_iff, mem_setOf_eq]
      constructor
      · rintro ⟨k, _, hk2⟩
        have hpos : 0 < Metric.infDist z Uᶜ := lt_of_lt_of_le (by positivity) hk2
        exact of_not_not fun hnot => hpos.ne' (Metric.infDist_zero_of_mem hnot)
      · intro hzU
        have hpos : 0 < Metric.infDist z Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (fun h => h hzU)
        obtain ⟨k₁, hk₁⟩ := exists_nat_gt ‖z‖
        obtain ⟨k₂, hk₂⟩ := exists_nat_gt (Metric.infDist z Uᶜ)⁻¹
        refine ⟨max k₁ k₂, ?_, ?_⟩
        · have : (k₁ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left k₁ k₂
          linarith
        · have h1 : (k₂ : ℝ) ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_right k₁ k₂
          have h2 : (Metric.infDist z Uᶜ)⁻¹ < ((max k₁ k₂ : ℕ) : ℝ) + 1 := by linarith
          rw [div_le_iff₀ (by positivity)]
          have h3 := (inv_lt_iff_one_lt_mul₀ hpos).mp h2
          linarith

/-- Recursive Cantor-diagonal tower of strictly increasing subsequences for Montel's theorem. -/
private def montelTower {U : Set ℂ} (hU : IsOpen U) {M : ℝ} (hM : 0 ≤ M)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbound : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ M)
    (K : ℕ → Set ℂ) (hKcomp : ∀ k, IsCompact (K k)) (hKU : ∀ k, K k ⊆ U) :
    (k : ℕ) → {p : (ℕ → ℕ) × (ℂ → ℂ) // StrictMono p.1 ∧
      TendstoUniformlyOn (fun n => f (p.1 n)) p.2 atTop (K k)}
  | 0 =>
    let h := montel_on_compact hU (hKcomp 0) (hKU 0) hM f hf hbound
    ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.2⟩
  | k + 1 =>
    let prev := montelTower hU hM f hf hbound K hKcomp hKU k
    let h := montel_on_compact hU (hKcomp (k + 1)) (hKU (k + 1)) hM
      (fun n => f (prev.1.1 n)) (fun n => hf (prev.1.1 n)) (fun n => hbound (prev.1.1 n))
    ⟨(prev.1.1 ∘ h.choose, h.choose_spec.choose),
      prev.2.1.comp h.choose_spec.choose_spec.1,
      h.choose_spec.choose_spec.2.2⟩

private lemma montelTower_sub {U : Set ℂ} (hU : IsOpen U) {M : ℝ} (hM : 0 ≤ M)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbound : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ M)
    (K : ℕ → Set ℂ) (hKcomp : ∀ k, IsCompact (K k)) (hKU : ∀ k, K k ⊆ U) :
    ∀ k j, k ≤ j → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ n, (montelTower hU hM f hf hbound K hKcomp hKU j).1.1 n =
        (montelTower hU hM f hf hbound K hKcomp hKU k).1.1 (τ n) := by
  intro k j hkj
  induction hkj with
  | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
  | @step m _ ih =>
    rcases ih with ⟨τ, hτ, heq⟩
    let prev := montelTower hU hM f hf hbound K hKcomp hKU m
    let h := montel_on_compact hU (hKcomp (m + 1)) (hKU (m + 1)) hM
      (fun n => f (prev.1.1 n)) (fun n => hf (prev.1.1 n)) (fun n => hbound (prev.1.1 n))
    refine ⟨τ ∘ h.choose, hτ.comp h.choose_spec.choose_spec.1, fun n => ?_⟩
    exact heq (h.choose n)

/-- **Montel's Theorem:** Every uniformly bounded sequence of holomorphic functions on an open set
    `U ⊆ ℂ` has a subsequence converging locally uniformly on `U` to a holomorphic function. -/
theorem montel_subseq {U : Set ℂ} (hU : IsOpen U) {M : ℝ} (hM : 0 ≤ M)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hbound : ∀ n, ∀ z ∈ U, ‖f n z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ g U ∧
      (∀ z ∈ U, ‖g z‖ ≤ M) ∧ TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U := by
  obtain ⟨K, hKcomp, hKU, hKint, hKunion⟩ := exists_open_compact_exhaustion hU
  let T := montelTower hU hM f hf hbound K hKcomp hKU
  let φ : ℕ → ℕ := fun n => (T n).1.1 n
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    obtain ⟨τ, hτ, heq⟩ := montelTower_sub hU hM f hf hbound K hKcomp hKU n (n + 1) (Nat.le_succ n)
    have hφ1 : φ (n + 1) = (T n).1.1 (τ (n + 1)) := heq (n + 1)
    have hlt : n < τ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (hτ.id_le (n + 1))
    rw [hφ1]
    exact (T n).2.1 hlt
  have hdiag_lim : ∀ k, TendstoUniformlyOn (fun n => f (φ n)) (T k).1.2 atTop (K k) := by
    intro k
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hk := Metric.tendstoUniformlyOn_iff.mp (T k).2.2 ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hk
    filter_upwards [Filter.eventually_ge_atTop (max k N)] with n hn z hz
    have hkn : k ≤ n := le_trans (le_max_left k N) hn
    have hNn : N ≤ n := le_trans (le_max_right k N) hn
    obtain ⟨τ, hτ, heq⟩ := montelTower_sub hU hM f hf hbound K hKcomp hKU k n hkn
    have hφn : φ n = (T k).1.1 (τ n) := heq n
    rw [hφn]
    exact hN (τ n) (le_trans hNn (hτ.id_le n)) z hz
  let g : ℂ → ℂ := fun z =>
    if hz : z ∈ U then (T (mem_iUnion.mp (hKunion.symm ▸ hz)).choose).1.2 z else 0
  have hg_eq : ∀ k, ∀ z ∈ K k, g z = (T k).1.2 z := by
    intro k z hz
    have hzU : z ∈ U := hKU k hz
    let m := (mem_iUnion.mp (hKunion.symm ▸ hzU)).choose
    have hzm : z ∈ K m := (mem_iUnion.mp (hKunion.symm ▸ hzU)).choose_spec
    have h1 : Tendsto (fun n => f (φ n) z) atTop (𝓝 ((T k).1.2 z)) := (hdiag_lim k).tendsto_at hz
    have h2 : Tendsto (fun n => f (φ n) z) atTop (𝓝 ((T m).1.2 z)) := (hdiag_lim m).tendsto_at hzm
    simp only [g, hzU, ↓reduceDIte]
    exact tendsto_nhds_unique h2 h1
  have hloc : TendstoLocallyUniformlyOn (fun n => f (φ n)) g atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro S hSU hScomp
    have hcov : S ⊆ ⋃ k, interior (K (k + 1)) := by
      intro z hz
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hKunion.symm ▸ hSU hz)
      exact mem_iUnion.mpr ⟨k, hKint k hk⟩
    obtain ⟨FinS, hFinS⟩ := hScomp.elim_finite_subcover (fun k => interior (K (k + 1)))
      (fun _ => isOpen_interior) hcov
    let kmax : ℕ := FinS.sup id + 1
    have hSK : S ⊆ K kmax := by
      intro z hz
      obtain ⟨k, hkT, hzk⟩ := mem_iUnion₂.mp (hFinS hz)
      have hle : k + 1 ≤ kmax := Nat.add_le_add_right (Finset.le_sup (f := id) hkT) 1
      have hmono : ∀ a b, a ≤ b → K a ⊆ K b := by
        intro a b hab
        induction hab with
        | refl => exact Subset.rfl
        | @step m _ ih => exact ih.trans ((hKint m).trans interior_subset)
      exact hmono (k + 1) kmax hle (interior_subset hzk)
    exact ((hdiag_lim kmax).mono hSK).congr_right fun z hz => (hg_eq kmax z (hSK hz)).symm
  have hg_diff : DifferentiableOn ℂ g U :=
    hloc.differentiableOn (Eventually.of_forall fun n => hf (φ n)) hU
  have hg_bound : ∀ z ∈ U, ‖g z‖ ≤ M := by
    intro z hz
    have ht : Tendsto (fun n => ‖f (φ n) z‖) atTop (𝓝 ‖g z‖) :=
      (continuous_norm.tendsto _).comp (hloc.tendsto_at hz)
    exact le_of_tendsto ht (Eventually.of_forall fun n => hbound (φ n) z hz)
  exact ⟨φ, g, hφ_strict, hg_diff, hg_bound, hloc⟩

/-! ### Part 3: Hurwitz's Theorem for Injective Holomorphic Maps -/

/-- **Hurwitz's Theorem (injective version):** If a sequence of injective holomorphic functions
    on an open connected set `U ⊆ ℂ` converges locally uniformly to a nonconstant holomorphic
    function `g`, then `g` is injective on `U`. -/
theorem hurwitz_injOn {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (hinj : ∀ n, InjOn (f n) U)
    (hlim : TendstoLocallyUniformlyOn f g atTop U)
    (hnc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, g z₁ ≠ g z₂) :
    InjOn g U := by
  have hg : DifferentiableOn ℂ g U := hlim.differentiableOn (Eventually.of_forall hf) hU
  have hga : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hU
  intro z₁ hz₁ z₂ hz₂ hgeq
  by_contra hne
  have hfreq : ∀ z ∈ U, ∃ᶠ w in 𝓝[≠] z, g w ≠ g z := by
    intro z hz
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    have heq_nhds : ∀ᶠ w in 𝓝 z, g w = g z := by
      rw [eventually_nhdsWithin_iff] at hnot
      filter_upwards [hnot] with w hw
      by_cases hwz : w = z
      · simp [hwz]
      · exact not_not.mp (hw hwz)
    have hconst := hga.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hUc hz
      ((heq_nhds.filter_mono nhdsWithin_le_nhds).frequently)
    rcases hnc with ⟨u₁, hu₁, u₂, hu₂, hneq⟩
    exact hneq (by rw [hconst hu₁, hconst hu₂])
  have hiso₁ := ((hga z₁ hz₁).sub (analyticAt_const (v := g z₁))).eventually_eq_zero_or_eventually_ne_zero
  have hne₁ : ∀ᶠ w in 𝓝[≠] z₁, g w ≠ g z₁ := by
    rcases hiso₁ with hzero | hnz
    · exfalso
      have : ∀ᶠ w in 𝓝[≠] z₁, g w = g z₁ := by
        filter_upwards [hzero.filter_mono nhdsWithin_le_nhds] with w hw using sub_eq_zero.mp hw
      exact (Filter.not_eventually.mpr (hfreq z₁ hz₁)) this
    · filter_upwards [hnz] with w hw using sub_ne_zero.mp hw
  have hiso₂ := ((hga z₂ hz₂).sub (analyticAt_const (v := g z₂))).eventually_eq_zero_or_eventually_ne_zero
  have hne₂ : ∀ᶠ w in 𝓝[≠] z₂, g w ≠ g z₁ := by
    rw [hgeq]
    rcases hiso₂ with hzero | hnz
    · exfalso
      have : ∀ᶠ w in 𝓝[≠] z₂, g w = g z₂ := by
        filter_upwards [hzero.filter_mono nhdsWithin_le_nhds] with w hw using sub_eq_zero.mp hw
      exact (Filter.not_eventually.mpr (hfreq z₂ hz₂)) this
    · filter_upwards [hnz] with w hw using sub_ne_zero.mp hw
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz₁)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz₂)
  obtain ⟨r₃, hr₃, hne₁'⟩ := Metric.mem_nhdsWithin_iff.mp hne₁
  obtain ⟨r₄, hr₄, hne₂'⟩ := Metric.mem_nhdsWithin_iff.mp hne₂
  have hdist_pos : 0 < dist z₁ z₂ := dist_pos.mpr hne
  let r : ℝ := min (min (r₁ / 2) (r₂ / 2)) (min (min (r₃ / 2) (r₄ / 2)) (dist z₁ z₂ / 3))
  have hr : 0 < r := by positivity
  have hcb₁ : closedBall z₁ r ⊆ U :=
    (closedBall_subset_ball (by grind : r < r₁)).trans hball₁
  have hcb₂ : closedBall z₂ r ⊆ U :=
    (closedBall_subset_ball (by grind : r < r₂)).trans hball₂
  have hdisj : Disjoint (closedBall z₁ r) (closedBall z₂ r) := by
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    have h1 : dist w z₁ ≤ r := mem_closedBall.mp hw₁
    have h2 : dist w z₂ ≤ r := mem_closedBall.mp hw₂
    have h3 : r ≤ dist z₁ z₂ / 3 := by grind
    linarith [dist_triangle_left z₁ z₂ w]
  have hsph₁ : ∀ w ∈ sphere z₁ r, 0 < ‖g w - g z₁‖ := fun w hw => by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr (hne₁' ⟨?_, ?_⟩))
    · rw [mem_ball, mem_sphere.mp hw]; grind
    · intro heq; rw [heq, mem_sphere, dist_self] at hw; linarith
  have hsph₂ : ∀ w ∈ sphere z₂ r, 0 < ‖g w - g z₁‖ := fun w hw => by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr (hne₂' ⟨?_, ?_⟩))
    · rw [mem_ball, mem_sphere.mp hw]; grind
    · intro heq; rw [heq, mem_sphere, dist_self] at hw; linarith
  have hcont₁ : ContinuousOn (fun w => ‖g w - g z₁‖) (sphere z₁ r) :=
    continuous_norm.comp_continuousOn
      ((hg.continuousOn.mono (sphere_subset_closedBall.trans hcb₁)).sub continuousOn_const)
  have hcont₂ : ContinuousOn (fun w => ‖g w - g z₁‖) (sphere z₂ r) :=
    continuous_norm.comp_continuousOn
      ((hg.continuousOn.mono (sphere_subset_closedBall.trans hcb₂)).sub continuousOn_const)
  obtain ⟨w₁, hw₁, hmin₁⟩ :=
    (isCompact_sphere z₁ r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr.le) hcont₁
  obtain ⟨w₂, hw₂, hmin₂⟩ :=
    (isCompact_sphere z₂ r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr.le) hcont₂
  let ε : ℝ := min ‖g w₁ - g z₁‖ ‖g w₂ - g z₁‖
  have hε : 0 < ε := lt_min (hsph₁ w₁ hw₁) (hsph₂ w₂ hw₂)
  have hK : IsCompact (closedBall z₁ r ∪ closedBall z₂ r) :=
    (isCompact_closedBall z₁ r).union (isCompact_closedBall z₂ r)
  have hKU : closedBall z₁ r ∪ closedBall z₂ r ⊆ U := union_subset hcb₁ hcb₂
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim _ hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨n, hn⟩ := (hunif (ε / 6) (by positivity)).exists
  have hclose : ∀ w ∈ closedBall z₁ r ∪ closedBall z₂ r, ‖g w - f n w‖ < ε / 6 := fun w hw => by
    simpa [dist_eq_norm] using hn w hw
  have hfn_nc : ∀ z ∈ U, ∃ᶠ w in 𝓝 z, f n w ≠ f n z := by
    intro z hz
    have : ∀ᶠ w in 𝓝[≠] z, f n w ≠ f n z := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hz)] with w hwne hwU heq
      exact hwne (hinj n hwU hz heq)
    exact this.frequently.filter_mono nhdsWithin_le_nhds
  have himg₁ : g z₁ ∈ f n '' closedBall z₁ r := by
    have hsub := DiffContOnCl.ball_subset_image_closedBall
      (f := f n) (z₀ := z₁) (r := r) (ε := 2 * ε / 3)
      ⟨(hf n).mono (ball_subset_closedBall.trans hcb₁),
        ((hf n).mono hcb₁).continuousOn.mono closure_ball_subset_closedBall⟩ hr
      (fun w hw => by
        have hgw : ε ≤ ‖g w - g z₁‖ := (min_le_left _ _).trans (hmin₁ hw)
        have h1 := hclose w (Or.inl (sphere_subset_closedBall hw))
        have h2 := hclose z₁ (Or.inl (mem_closedBall_self hr.le))
        have htri : ‖g w - g z₁‖ ≤ ‖g w - f n w‖ + ‖f n w - f n z₁‖ + ‖f n z₁ - g z₁‖ := by
          calc ‖g w - g z₁‖ = ‖(g w - f n w) + (f n w - f n z₁) + (f n z₁ - g z₁)‖ := by ring_nf
            _ ≤ ‖(g w - f n w) + (f n w - f n z₁)‖ + ‖f n z₁ - g z₁‖ := norm_add_le _ _
            _ ≤ ‖g w - f n w‖ + ‖f n w - f n z₁‖ + ‖f n z₁ - g z₁‖ := by gcongr; exact norm_add_le _ _
        rw [norm_sub_rev (f n z₁) (g z₁)] at htri
        linarith)
      (hfn_nc z₁ hz₁)
    apply hsub
    rw [mem_ball, dist_eq_norm]
    have := hclose z₁ (Or.inl (mem_closedBall_self hr.le))
    linarith
  have himg₂ : g z₁ ∈ f n '' closedBall z₂ r := by
    have hsub := DiffContOnCl.ball_subset_image_closedBall
      (f := f n) (z₀ := z₂) (r := r) (ε := 2 * ε / 3)
      ⟨(hf n).mono (ball_subset_closedBall.trans hcb₂),
        ((hf n).mono hcb₂).continuousOn.mono closure_ball_subset_closedBall⟩ hr
      (fun w hw => by
        have hgw : ε ≤ ‖g w - g z₁‖ := (min_le_right _ _).trans (hmin₂ hw)
        have h1 := hclose w (Or.inr (sphere_subset_closedBall hw))
        have h2 := hclose z₂ (Or.inr (mem_closedBall_self hr.le))
        rw [← hgeq] at h2
        have htri : ‖g w - g z₁‖ ≤ ‖g w - f n w‖ + ‖f n w - f n z₂‖ + ‖f n z₂ - g z₁‖ := by
          calc ‖g w - g z₁‖ = ‖(g w - f n w) + (f n w - f n z₂) + (f n z₂ - g z₁)‖ := by ring_nf
            _ ≤ ‖(g w - f n w) + (f n w - f n z₂)‖ + ‖f n z₂ - g z₁‖ := norm_add_le _ _
            _ ≤ ‖g w - f n w‖ + ‖f n w - f n z₂‖ + ‖f n z₂ - g z₁‖ := by gcongr; exact norm_add_le _ _
        rw [norm_sub_rev (f n z₂) (g z₁)] at htri
        linarith)
      (hfn_nc z₂ hz₂)
    apply hsub
    rw [mem_ball, dist_eq_norm]
    have := hclose z₂ (Or.inr (mem_closedBall_self hr.le))
    rw [← hgeq] at this
    linarith
  rcases himg₁ with ⟨u₁, hu₁, hfu₁⟩
  rcases himg₂ with ⟨u₂, hu₂, hfu₂⟩
  have hu_eq : u₁ = u₂ := hinj n (hcb₁ hu₁) (hcb₂ hu₂) (hfu₁.trans hfu₂.symm)
  exact Set.disjoint_left.mp hdisj hu₁ (hu_eq ▸ hu₂)

/-! ### Part 4: Derivative Nonvanishing and Holomorphic Inverse of Injective Maps -/

/-- Every injective holomorphic function on an open subset of `ℂ` has nowhere-vanishing derivative. -/
theorem deriv_ne_zero_of_injOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    ∀ z ∈ U, deriv f z ≠ 0 := by
  intro z₀ hz₀ hdz₀
  have hfa : AnalyticAt ℂ (fun z => f z - f z₀) z₀ :=
    (hf.analyticAt (hU.mem_nhds hz₀)).sub analyticAt_const
  have hne_top : analyticOrderAt (fun z => f z - f z₀) z₀ ≠ ⊤ := by
    intro htop
    have hzero := analyticOrderAt_eq_top.mp htop
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds hz₀) hzero)
    have hz1 : z₀ + ((δ / 2 : ℝ) : ℂ) ∈ ball z₀ δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hδ).le]
      linarith
    have hmem := hsub hz1
    have hfeq : f (z₀ + ((δ / 2 : ℝ) : ℂ)) = f z₀ := sub_eq_zero.mp hmem.2
    have heq := hinj hmem.1 hz₀ hfeq
    have : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination heq
    have : δ / 2 = 0 := Complex.ofReal_eq_zero.mp this
    linarith
  have hne_zero_ev : ¬ ∀ᶠ z in 𝓝 z₀, f z - f z₀ = 0 := fun hzero =>
    hne_top (analyticOrderAt_eq_top.mpr hzero)
  obtain ⟨k, q, hqa, hqz₀, hfac⟩ := hfa.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne_zero_ev
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    have hval := hfac.self_of_nhds
    simp [hk0] at hval
    exact hqz₀ hval.symm
  have hk_ne1 : k ≠ 1 := by
    intro hk1
    have hderiv_eq : deriv (fun z => f z - f z₀) z₀ = q z₀ := by
      have h1 : deriv (fun z => f z - f z₀) z₀ = deriv (fun z => (z - z₀) * q z) z₀ := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hfac] with z hz
        simpa [hk1, smul_eq_mul] using hz
      rw [h1]
      have hd : HasDerivAt (fun z => (z - z₀) * q z) (1 * q z₀ + (z₀ - z₀) * deriv q z₀) z₀ :=
        ((hasDerivAt_id z₀).sub_const z₀).mul hqa.differentiableAt.hasDerivAt
      simpa using hd.deriv
    have : deriv (fun z => f z - f z₀) z₀ = 0 := by
      rw [deriv_sub_const]; exact hdz₀
    exact hqz₀ (hderiv_eq.symm.trans this)
  have hk2 : 2 ≤ k := by omega
  have hq_nhds : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ f z - f z₀ = (z - z₀) ^ k * q z := by
    filter_upwards [hU.mem_nhds hz₀, (isOpen_analyticAt ℂ q).mem_nhds hqa,
      hqa.continuousAt.eventually_ne hqz₀, hfac] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, by simpa [smul_eq_mul] using h4⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hq_nhds
  have hsc : IsSimplyConnected (ball z₀ δ) := by
    rw [IsSimplyConnected]
    have : ContractibleSpace (ball z₀ δ) := (convex_ball z₀ δ).contractibleSpace (nonempty_ball.mpr hδ)
    exact inferInstance
  have hq_cont : ContinuousOn q (ball z₀ δ) := fun z hz =>
    (hball hz).2.1.continuousAt.continuousWithinAt
  have hq_nz : (0 : ℂ) ∉ q '' ball z₀ δ := by
    rintro ⟨z, hz, hqz⟩; exact (hball hz).2.2.1 hqz
  obtain ⟨r, hr_cont, hr_pow⟩ :=
    Complex.exists_continuousOn_pow_eq hsc isOpen_ball hq_cont hq_nz hk_ne0
  have hr_nz : ∀ z ∈ ball z₀ δ, r z ≠ 0 := fun z hz hrz => by
    have := hr_pow z
    rw [hrz, zero_pow hk_ne0] at this
    exact (hball hz).2.2.1 this.symm
  have hr_diff : ∀ z ∈ ball z₀ δ, DifferentiableAt ℂ r z := by
    intro z hz
    have hpow : HasStrictDerivAt (fun w : ℂ => w ^ k) ((k : ℂ) * (r z) ^ (k - 1)) (r z) :=
      hasStrictDerivAt_pow k (r z)
    have hne : (k : ℂ) * (r z) ^ (k - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hk_ne0) (pow_ne_zero _ (hr_nz z hz))
    have hq_sd : HasStrictDerivAt q (deriv q z) z :=
      (hball hz).2.1.hasStrictDerivAt
    have h1 := hpow.to_localInverse hne
    rw [hr_pow z] at h1
    have hcomp : HasStrictDerivAt (hpow.localInverse (fun w : ℂ => w ^ k) _ (r z) hne ∘ q)
        (((k : ℂ) * (r z) ^ (k - 1))⁻¹ * deriv q z) z := h1.comp z hq_sd
    have hev : r =ᶠ[𝓝 z] (hpow.localInverse (fun w : ℂ => w ^ k) _ (r z) hne ∘ q) := by
      have hleft := hpow.eventually_left_inverse hne
      have hrc : ContinuousAt r z := hr_cont.continuousAt (isOpen_ball.mem_nhds hz)
      filter_upwards [hrc.eventually hleft] with w hw
      simpa [Function.comp_def, hr_pow w] using hw.symm
    exact hcomp.hasDerivAt.differentiableAt.congr_of_eventuallyEq hev
  let h : ℂ → ℂ := fun z => (z - z₀) * r z
  have hh_sd : HasStrictDerivAt h (r z₀) z₀ := by
    have h1 : HasStrictDerivAt (fun z : ℂ => z - z₀) 1 z₀ := (hasStrictDerivAt_id z₀).sub_const z₀
    have h2 : HasStrictDerivAt r (deriv r z₀) z₀ :=
      (DifferentiableOn.analyticAt (fun z hz => (hr_diff z hz).differentiableWithinAt)
        (isOpen_ball.mem_nhds (mem_ball_self hδ))).hasStrictDerivAt
    simpa [h] using h1.fun_mul h2
  have hnhds : h '' ball z₀ δ ∈ 𝓝 (h z₀) := by
    rw [← hh_sd.map_nhds_eq (hr_nz z₀ (mem_ball_self hδ))]
    exact Filter.image_mem_map (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hh0 : h z₀ = 0 := by simp [h]
  rw [hh0] at hnhds
  obtain ⟨ε, hε, hballε⟩ := Metric.mem_nhds_iff.mp hnhds
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    have harg : (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) = ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    change ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ))‖ = 1
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    change Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) = 1 at h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have hre : (2 * Real.pi / (k : ℝ)) = (m : ℝ) * (2 * Real.pi) := by
      have := congrArg Complex.im hm
      have h1 : (2 * Real.pi * Complex.I / (k : ℂ)).im = 2 * Real.pi / (k : ℝ) := by
        have : 2 * Real.pi * Complex.I / (k : ℂ) = ((2 * Real.pi / (k : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this]; simp
      have h2 : ((m : ℂ) * (2 * Real.pi * Complex.I)).im = (m : ℝ) * (2 * Real.pi) := by
        have : (m : ℂ) * (2 * Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this]; simp
      linarith
    have hmk : (m : ℝ) * (k : ℝ) = 1 := by
      have hpi : (2 * Real.pi) ≠ 0 := by positivity
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      field_simp [hkpos.ne'] at hre
      nlinarith
    have hm_int : m * (k : ℤ) = 1 := by exact_mod_cast hmk
    have hk_dvd : (k : ℤ) ∣ 1 := ⟨m, by linarith⟩
    have hk_eq : (k : ℤ) = 1 ∨ (k : ℤ) = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one hk_dvd)
    omega
  have hζ_pow : ζ ^ k = 1 := by
    rw [show ζ = Complex.exp (2 * Real.pi * Complex.I / (k : ℂ)) from rfl, ← Complex.exp_nat_mul]
    have : (k : ℂ) * (2 * Real.pi * Complex.I / (k : ℂ)) = 2 * Real.pi * Complex.I := by
      field_simp [Nat.cast_ne_zero.mpr hk_ne0]
    rw [this, Complex.exp_two_pi_mul_I]
  have hw1_mem : ((ε / 2 : ℝ) : ℂ) ∈ h '' ball z₀ δ := by
    apply hballε
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    linarith
  have hw2_mem : ((ε / 2 : ℝ) : ℂ) * ζ ∈ h '' ball z₀ δ := by
    apply hballε
    rw [mem_ball_zero_iff, norm_mul, hζ_norm, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (half_pos hε).le]
    linarith
  rcases hw1_mem with ⟨z₁, hz₁, hz₁_eq⟩
  rcases hw2_mem with ⟨z₂, hz₂, hz₂_eq⟩
  have hz_ne : z₁ ≠ z₂ := by
    intro heq
    rw [heq] at hz₁_eq
    have h1 : ((ε / 2 : ℝ) : ℂ) = ((ε / 2 : ℝ) : ℂ) * ζ := hz₁_eq.symm.trans hz₂_eq
    have hε0 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
    exact hζ_ne1 (mul_left_cancel₀ hε0 (by simpa using h1.symm))
  have hf_eq : f z₁ = f z₂ := by
    have h1 : f z₁ - f z₀ = (h z₁) ^ k := by
      rw [(hball hz₁).2.2.2, show h z₁ = (z₁ - z₀) * r z₁ from rfl, mul_pow, hr_pow z₁]
    have h2 : f z₂ - f z₀ = (h z₂) ^ k := by
      rw [(hball hz₂).2.2.2, show h z₂ = (z₂ - z₀) * r z₂ from rfl, mul_pow, hr_pow z₂]
    have hp : (h z₁) ^ k = (h z₂) ^ k := by
      rw [hz₁_eq, hz₂_eq, mul_pow, hζ_pow, mul_one]
    linear_combination h1 - h2 + hp
  exact hz_ne (hinj (hball hz₁).1 (hball hz₂).1 hf_eq)

/-- Holomorphic inverse of a bijective holomorphic map between open subsets of `ℂ`. -/
theorem differentiableOn_invFunOn_of_bijOn {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hbij : BijOn f U V) :
    let g := Function.invFunOn f U
    DifferentiableOn ℂ g V ∧
    (∀ z ∈ U, g (f z) = z) ∧
    (∀ w ∈ V, f (g w) = w) ∧
    (∀ w ∈ V, g w ∈ U) := by
  intro g
  have hderiv_nz : ∀ z ∈ U, deriv f z ≠ 0 := deriv_ne_zero_of_injOn hU hf hbij.injOn
  have hleft : ∀ z ∈ U, g (f z) = z := fun z hz => hbij.injOn.leftInvOn_invFunOn hz
  have hright : ∀ w ∈ V, f (g w) = w := fun w hw => Function.invFunOn_eq (hbij.surjOn hw)
  have hmem : ∀ w ∈ V, g w ∈ U := fun w hw => Function.invFunOn_mem (hbij.surjOn hw)
  refine ⟨?_, hleft, hright, hmem⟩
  intro w hw
  set z := g w
  have hzU : z ∈ U := hmem w hw
  have hfz : f z = w := hright w hw
  have hfsd : HasStrictDerivAt f (deriv f z) z :=
    (hf.analyticAt (hU.mem_nhds hzU)).hasStrictDerivAt
  have hne : deriv f z ≠ 0 := hderiv_nz z hzU
  have hloc := hfsd.to_localInverse hne
  rw [hfz] at hloc
  have hev : g =ᶠ[𝓝 w] hfsd.localInverse f (deriv f z) z hne := by
    have hli_mem : ∀ᶠ y in 𝓝 w, hfsd.localInverse f (deriv f z) z hne y ∈ U := by
      have hcont : ContinuousAt (hfsd.localInverse f (deriv f z) z hne) w :=
        hloc.hasDerivAt.continuousAt
      have h0 : hfsd.localInverse f (deriv f z) z hne w = z := by
        have hself := (hfsd.eventually_left_inverse hne).self_of_nhds
        rwa [hfz] at hself
      exact hcont.eventually (h0.symm ▸ hU.mem_nhds hzU)
    have hright_loc := hfsd.eventually_right_inverse hne
    rw [hfz] at hright_loc
    filter_upwards [hV.mem_nhds hw, hli_mem, hright_loc] with y _ hyU hry
    calc g y = g (f (hfsd.localInverse f (deriv f z) z hne y)) := congrArg g hry.symm
      _ = hfsd.localInverse f (deriv f z) z hne y := hleft _ hyU
  exact (hloc.hasDerivAt.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt

/-! ### Part 5: Planar Riemann Mapping Theorem -/

/-- **Planar Riemann Mapping Theorem** for any proper open connected analytically simply connected
    subset `U ⊂ ℂ`: given `z₀ ∈ U`, there exist mutually inverse biholomorphic maps `φ : U → 𝔻`
    and `ψ : 𝔻 → U` with `φ z₀ = 0`, `(deriv φ z₀).re > 0`, and `(deriv φ z₀).im = 0`. -/
theorem riemann_mapping_of_hasSqrt {U : Set ℂ} (hU : IsAnalyticallySimplyConnected U)
    (hproper : U ≠ univ) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ (φ ψ : ℂ → ℂ),
      DifferentiableOn ℂ φ U ∧ DifferentiableOn ℂ ψ (ball 0 1) ∧
      BijOn φ U (ball 0 1) ∧ BijOn ψ (ball 0 1) U ∧
      (∀ z ∈ U, ψ (φ z) = z) ∧ (∀ w ∈ ball 0 1, φ (ψ w) = w) ∧
      φ z₀ = 0 ∧ 0 < (deriv φ z₀).re ∧ (deriv φ z₀).im = 0 := by
  rcases hU with ⟨hUopen, hUconn, hSqrt⟩
  let ℱ : Set (ℂ → ℂ) :=
    {f | DifferentiableOn ℂ f U ∧ InjOn f U ∧ MapsTo f U (ball 0 1) ∧ f z₀ = 0}
  have hF_nonempty : ∃ f₀ ∈ ℱ, 0 < ‖deriv f₀ z₀‖ := by
    rw [ne_univ_iff_exists_notMem] at hproper
    rcases hproper with ⟨a, ha⟩
    have hdiff_sub : DifferentiableOn ℂ (fun z => z - a) U :=
      differentiableOn_id.sub (differentiableOn_const a)
    have hnz_sub : ∀ z ∈ U, z - a ≠ 0 := fun z hz h => ha (sub_eq_zero.mp h ▸ hz)
    obtain ⟨h, hh_diff, hh_sq⟩ := hSqrt (fun z => z - a) hdiff_sub hnz_sub
    have hh_inj : InjOn h U := fun z₁ hz₁ z₂ hz₂ heq => by
      have h1 : z₁ - a = z₂ - a := by rw [← hh_sq z₁ hz₁, ← hh_sq z₂ hz₂, heq]
      linear_combination h1
    have hh_nz : ∀ z ∈ U, h z ≠ 0 := fun z hz h0 =>
      hnz_sub z hz (by rw [← hh_sq z hz, h0]; simp)
    have hh_d_nz : deriv h z₀ ≠ 0 := deriv_ne_zero_of_injOn hUopen hh_diff hh_inj z₀ hz₀
    have hh_open : IsOpen (h '' U) := by
      have h1 := (hh_diff.analyticOnNhd hUopen).is_constant_or_isOpen hUconn.isPreconnected
      have hopen_fn : ∀ s ⊆ U, IsOpen s → IsOpen (h '' s) := h1.resolve_left fun ⟨c, hc⟩ => by
        have hev : h =ᶠ[𝓝 z₀] fun _ => c := Filter.eventually_of_mem (hUopen.mem_nhds hz₀) hc
        have hd0 : deriv h z₀ = 0 := by rw [hev.deriv_eq, deriv_const]
        exact hh_d_nz hd0
      exact hopen_fn U Subset.rfl hUopen
    have hmem_img : h z₀ ∈ h '' U := mem_image_of_mem h hz₀
    obtain ⟨ε, hε, hballε⟩ := Metric.mem_nhds_iff.mp (hh_open.mem_nhds hmem_img)
    have hdisj : ∀ z ∈ U, ε ≤ ‖h z + h z₀‖ := by
      intro z hz
      by_contra hlt
      push_neg at hlt
      have hneg : -h z ∈ ball (h z₀) ε := by
        rw [mem_ball, dist_eq_norm]
        have : -h z - h z₀ = -(h z + h z₀) := by ring
        rw [this, norm_neg]
        exact hlt
      obtain ⟨w, hwU, hweq⟩ := hballε hneg
      have hzw : w = z := by
        have : w - a = z - a := by
          rw [← hh_sq w hwU, ← hh_sq z hz, hweq, neg_sq]
        linear_combination this
      subst hzw
      have : h w = 0 := by linear_combination hweq / 2
      exact hh_nz w hwU this
    let g₁ : ℂ → ℂ := fun z => ((ε / 2 : ℝ) : ℂ) / (h z + h z₀)
    have hg₁_maps : MapsTo g₁ U (ball 0 1) := fun z hz => by
      have hnz : h z + h z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε (hdisj z hz))
      rw [mem_ball_zero_iff, show g₁ z = ((ε / 2 : ℝ) : ℂ) / (h z + h z₀) from rfl,
        norm_div, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le,
        div_lt_one (norm_pos_iff.mpr hnz)]
      linarith [hdisj z hz]
    have hg₁_diff : DifferentiableOn ℂ g₁ U := fun z hz => by
      have hnz : h z + h z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε (hdisj z hz))
      exact (differentiableWithinAt_const _).div ((hh_diff z hz).add (differentiableWithinAt_const _)) hnz
    have hg₁_inj : InjOn g₁ U := fun z₁ hz₁ z₂ hz₂ heq => by
      have hnz₁ : h z₁ + h z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε (hdisj z₁ hz₁))
      have hnz₂ : h z₂ + h z₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hε (hdisj z₂ hz₂))
      have hε0 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε).ne'
      have h1 : ((ε / 2 : ℝ) : ℂ) / (h z₁ + h z₀) = ((ε / 2 : ℝ) : ℂ) / (h z₂ + h z₀) := heq
      have h1' : ((ε / 2 : ℝ) : ℂ) * (h z₂ + h z₀) = ((ε / 2 : ℝ) : ℂ) * (h z₁ + h z₀) := by
        rwa [div_eq_div_iff hnz₁ hnz₂] at h1
      have h2 : h z₁ + h z₀ = h z₂ + h z₀ := (mul_left_cancel₀ hε0 h1').symm
      exact hh_inj hz₁ hz₂ (by linear_combination h2)
    let f₀ : ℂ → ℂ := fun z => mobiusDisk (g₁ z₀) (g₁ z)
    have hgz₀ : ‖g₁ z₀‖ < 1 := mem_ball_zero_iff.mp (hg₁_maps hz₀)
    have hf₀_diff : DifferentiableOn ℂ f₀ U :=
      (differentiableOn_mobiusDisk hgz₀).comp hg₁_diff hg₁_maps
    have hf₀_maps : MapsTo f₀ U (ball 0 1) := fun z hz =>
      mem_ball_zero_iff.mpr (mobiusDisk_norm_lt_one hgz₀ (mem_ball_zero_iff.mp (hg₁_maps hz)))
    have hf₀_inj : InjOn f₀ U := fun z₁ hz₁ z₂ hz₂ heq => by
      have h1 := mobiusDisk_inv hgz₀ (mem_ball_zero_iff.mp (hg₁_maps hz₁))
      have h2 := mobiusDisk_inv hgz₀ (mem_ball_zero_iff.mp (hg₁_maps hz₂))
      have h3 : mobiusDisk (g₁ z₀) (g₁ z₁) = mobiusDisk (g₁ z₀) (g₁ z₂) := heq
      exact hg₁_inj hz₁ hz₂ (by rw [← h1, ← h2, h3])
    have hf₀_zero : f₀ z₀ = 0 := mobiusDisk_self _
    have hf₀_mem : f₀ ∈ ℱ := ⟨hf₀_diff, hf₀_inj, hf₀_maps, hf₀_zero⟩
    refine ⟨f₀, hf₀_mem, norm_pos_iff.mpr (deriv_ne_zero_of_injOn hUopen hf₀_diff hf₀_inj z₀ hz₀)⟩
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (hUopen.mem_nhds hz₀)
  let S : Set ℝ := (fun f => ‖deriv f z₀‖) '' ℱ
  have hS_ne : S.Nonempty := by
    rcases hF_nonempty with ⟨f₀, hf₀, _⟩
    exact ⟨‖deriv f₀ z₀‖, f₀, hf₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨1 / r₀, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hmaps_cl : MapsTo f (ball z₀ r₀) (closedBall (f z₀) 1) := by
      rw [hf.2.2.2]
      exact (hf.2.2.1.mono_left hball₀).mono_right ball_subset_closedBall
    exact Complex.norm_deriv_le_div_of_mapsTo_ball (hf.1.mono hball₀) hmaps_cl hr₀
  let M : ℝ := sSup S
  have hM_pos : 0 < M := by
    rcases hF_nonempty with ⟨f₀, hf₀, hpos⟩
    exact lt_of_lt_of_le hpos (le_csSup hS_bdd ⟨f₀, hf₀, rfl⟩)
  have hseq : ∀ n : ℕ, ∃ f ∈ ℱ, M - 1 / ((n : ℝ) + 1) < ‖deriv f z₀‖ := by
    intro n
    have hlt : M - 1 / ((n : ℝ) + 1) < sSup S := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨y, ⟨f, hf, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hS_ne hlt
    exact ⟨f, hf, hy⟩
  choose fseq hfseq hfseq_gt using hseq
  obtain ⟨α, f, hα, hf_diff, hf_le1, hlim⟩ :=
    montel_subseq hUopen zero_le_one fseq (fun n => (hfseq n).1)
      (fun n z hz => (mem_ball_zero_iff.mp ((hfseq n).2.2.1 hz)).le)
  have hf_zero : f z₀ = 0 := by
    have ht := hlim.tendsto_at hz₀
    have hconst : (fun n => fseq (α n) z₀) = fun _ => (0 : ℂ) := by
      ext n; exact (hfseq (α n)).2.2.2
    rw [hconst] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds
  have hlim_deriv : Tendsto (fun n => deriv (fseq (α n)) z₀) atTop (𝓝 (deriv f z₀)) :=
    (hlim.deriv (Eventually.of_forall fun n => (hfseq (α n)).1) hUopen).tendsto_at hz₀
  have hf_deriv_norm : ‖deriv f z₀‖ = M := by
    have ht_norm : Tendsto (fun n => ‖deriv (fseq (α n)) z₀‖) atTop (𝓝 ‖deriv f z₀‖) :=
      (continuous_norm.tendsto _).comp hlim_deriv
    have hge : M ≤ ‖deriv f z₀‖ := by
      have hlo : Tendsto (fun n : ℕ => M - 1 / ((α n : ℝ) + 1)) atTop (𝓝 M) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((α n : ℝ) + 1)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat).comp hα.tendsto_atTop
        simpa using tendsto_const_nhds.sub hinv
      exact le_of_tendsto_of_tendsto hlo ht_norm (Eventually.of_forall fun n => (hfseq_gt (α n)).le)
    have hle : ‖deriv f z₀‖ ≤ M :=
      le_of_tendsto ht_norm (Eventually.of_forall fun n => le_csSup hS_bdd ⟨fseq (α n), hfseq (α n), rfl⟩)
    linarith
  have hf_nc : ∃ z₁ ∈ U, ∃ z₂ ∈ U, f z₁ ≠ f z₂ := by
    by_contra hconst
    push_neg at hconst
    have hev : f =ᶠ[𝓝 z₀] fun _ => f z₀ :=
      Filter.eventually_of_mem (hUopen.mem_nhds hz₀) (fun z hz => hconst z hz z₀ hz₀)
    have hd0 : deriv f z₀ = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [hd0, norm_zero] at hf_deriv_norm
    linarith
  have hf_inj : InjOn f U :=
    hurwitz_injOn hUopen hUconn.isPreconnected (fun n => fseq (α n)) f
      (fun n => (hfseq (α n)).1) (fun n => (hfseq (α n)).2.1) hlim hf_nc
  have hf_open : IsOpen (f '' U) := by
    have h1 := (hf_diff.analyticOnNhd hUopen).is_constant_or_isOpen hUconn.isPreconnected
    have hopen_fn : ∀ s ⊆ U, IsOpen s → IsOpen (f '' s) := h1.resolve_left fun ⟨c, hc⟩ => by
      rcases hf_nc with ⟨z₁, hz₁, z₂, hz₂, hne⟩
      have hfz1 : f z₁ = c := hc z₁ hz₁
      have hfz2 : f z₂ = c := hc z₂ hz₂
      exact hne (hfz1.trans hfz2.symm)
    exact hopen_fn U Subset.rfl hUopen
  have hf_maps : MapsTo f U (ball 0 1) := by
    intro z hz
    rw [mem_ball_zero_iff]
    by_contra hge
    push_neg at hge
    have heq1 : ‖f z‖ = 1 := le_antisymm (hf_le1 z hz) hge
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hf_open.mem_nhds (mem_image_of_mem f hz))
    let w : ℂ := ((1 + ε / 2 : ℝ) : ℂ) * f z
    have hw_mem : w ∈ ball (f z) ε := by
      rw [mem_ball, dist_eq_norm, show w - f z = ((ε / 2 : ℝ) : ℂ) * f z by simp [w]; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le, heq1, mul_one]
      linarith
    obtain ⟨u, huU, hfu⟩ := hball hw_mem
    have hnorm_w : ‖w‖ = 1 + ε / 2 := by
      rw [show w = ((1 + ε / 2 : ℝ) : ℂ) * f z from rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), heq1, mul_one]
    have := hf_le1 u huU
    linarith [hfu.symm ▸ hnorm_w]
  have hf_surj : SurjOn f U (ball 0 1) := by
    intro a ha
    by_contra hnot
    have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have ha_ne0 : a ≠ 0 := fun h0 => hnot ⟨z₀, hz₀, by rw [hf_zero, h0]⟩
    let g₁ : ℂ → ℂ := fun z => mobiusDisk a (f z)
    have hg₁_diff : DifferentiableOn ℂ g₁ U :=
      (differentiableOn_mobiusDisk ha_norm).comp hf_diff hf_maps
    have hg₁_nz : ∀ z ∈ U, g₁ z ≠ 0 := fun z hz h0 => by
      have hd : 1 - star a * f z ≠ 0 := mobiusDisk_denom_ne_zero ha_norm (mem_ball_zero_iff.mp (hf_maps hz)).le
      have hfz : f z = a := sub_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hd)
      exact hnot ⟨z, hz, hfz⟩
    obtain ⟨h₁, hh₁_diff, hh₁_sq⟩ := hSqrt g₁ hg₁_diff hg₁_nz
    have hh₁_maps : MapsTo h₁ U (ball 0 1) := fun z hz => by
      rw [mem_ball_zero_iff]
      have hsq : ‖h₁ z‖ ^ 2 < 1 := by
        rw [← norm_pow, hh₁_sq z hz]
        exact mobiusDisk_norm_lt_one ha_norm (mem_ball_zero_iff.mp (hf_maps hz))
      nlinarith [norm_nonneg (h₁ z)]
    have hh₁_inj : InjOn h₁ U := fun z₁ hz₁ z₂ hz₂ heq => by
      have h1 : mobiusDisk a (f z₁) = mobiusDisk a (f z₂) := by
        change g₁ z₁ = g₁ z₂
        rw [← hh₁_sq z₁ hz₁, ← hh₁_sq z₂ hz₂, heq]
      have h2 := mobiusDisk_inv ha_norm (mem_ball_zero_iff.mp (hf_maps hz₁))
      have h3 := mobiusDisk_inv ha_norm (mem_ball_zero_iff.mp (hf_maps hz₂))
      exact hf_inj hz₁ hz₂ (by rw [← h2, ← h3, h1])
    set b : ℂ := h₁ z₀
    have hb_norm : ‖b‖ < 1 := mem_ball_zero_iff.mp (hh₁_maps hz₀)
    have hb_sq : b ^ 2 = -a := by
      have := hh₁_sq z₀ hz₀
      simpa [b, g₁, hf_zero, mobiusDisk_zero] using this
    have hb_norm_sq : ‖b‖ ^ 2 = ‖a‖ := by
      rw [← norm_pow, hb_sq, norm_neg]
    have hb_pos : 0 < ‖b‖ := by
      have : 0 < ‖a‖ := norm_pos_iff.mpr ha_ne0
      nlinarith [norm_nonneg b]
    let h : ℂ → ℂ := fun z => mobiusDisk b (h₁ z)
    have hh_mem : h ∈ ℱ := by
      refine ⟨(differentiableOn_mobiusDisk hb_norm).comp hh₁_diff hh₁_maps, ?_, ?_, mobiusDisk_self b⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        have h1 := mobiusDisk_inv hb_norm (mem_ball_zero_iff.mp (hh₁_maps hz₁))
        have h2 := mobiusDisk_inv hb_norm (mem_ball_zero_iff.mp (hh₁_maps hz₂))
        have h3 : mobiusDisk b (h₁ z₁) = mobiusDisk b (h₁ z₂) := heq
        exact hh₁_inj hz₁ hz₂ (by rw [← h1, ← h2, h3])
      · intro z hz
        exact mem_ball_zero_iff.mpr (mobiusDisk_norm_lt_one hb_norm (mem_ball_zero_iff.mp (hh₁_maps hz)))
    have hdh₁_sq : 2 * b * deriv h₁ z₀ = deriv g₁ z₀ := by
      have hd_h1 : HasDerivAt h₁ (deriv h₁ z₀) z₀ :=
        (hh₁_diff.differentiableAt (hUopen.mem_nhds hz₀)).hasDerivAt
      have hd1 : HasDerivAt (fun z => h₁ z ^ 2) (2 * b * deriv h₁ z₀) z₀ := by
        have hpow := hd_h1.pow 2
        convert hpow using 1; ring
      have hev : (fun z => h₁ z ^ 2) =ᶠ[𝓝 z₀] g₁ :=
        Filter.eventually_of_mem (hUopen.mem_nhds hz₀) hh₁_sq
      rw [← hd1.deriv, hev.deriv_eq]
    have hdg₁ : deriv g₁ z₀ = deriv (mobiusDisk a) 0 * deriv f z₀ := by
      have hmb := hasDerivAt_mobiusDisk ha_norm (by norm_num : ‖(0 : ℂ)‖ ≤ 1)
      have hfd := (hf_diff.differentiableAt (hUopen.mem_nhds hz₀)).hasDerivAt
      rw [← hf_zero] at hmb
      have hcomp := hmb.comp z₀ hfd
      have heq_f : mobiusDisk a ∘ f = g₁ := rfl
      rw [heq_f] at hcomp
      rw [hcomp.deriv, (hasDerivAt_mobiusDisk ha_norm (by norm_num : ‖(0 : ℂ)‖ ≤ 1)).deriv, hf_zero]
    have hdh : deriv h z₀ = deriv (mobiusDisk b) b * deriv h₁ z₀ := by
      have hmb := hasDerivAt_mobiusDisk hb_norm hb_norm.le
      have hd_h1 := (hh₁_diff.differentiableAt (hUopen.mem_nhds hz₀)).hasDerivAt
      have hcomp := hmb.comp z₀ hd_h1
      have heq_h : mobiusDisk b ∘ h₁ = h := rfl
      rw [heq_h] at hcomp
      rw [hcomp.deriv, hmb.deriv]
    have hnorm_dh₁ : 2 * ‖b‖ * ‖deriv h₁ z₀‖ = (1 - ‖a‖ ^ 2) * M := by
      have h1 := congrArg (fun w : ℂ => ‖w‖) hdh₁_sq
      simp only [norm_mul, Complex.norm_ofNat, hdg₁, norm_deriv_mobiusDisk_zero ha_norm,
        hf_deriv_norm] at h1
      linarith
    have hnorm_dh : ‖deriv h z₀‖ = ((1 + ‖a‖) / (2 * ‖b‖)) * M := by
      rw [hdh, norm_mul, norm_deriv_mobiusDisk_self hb_norm, hb_norm_sq]
      have h1a : 0 < 1 - ‖a‖ := by linarith
      have h2b : 0 < 2 * ‖b‖ := by positivity
      have hfact : 1 - ‖a‖ ^ 2 = (1 - ‖a‖) * (1 + ‖a‖) := by ring
      have hdh1_val : ‖deriv h₁ z₀‖ = ((1 - ‖a‖ ^ 2) * M) / (2 * ‖b‖) := by
        rw [eq_div_iff h2b.ne']; linarith
      rw [hdh1_val, hfact]
      field_simp [h1a.ne', h2b.ne']
    have hratio_gt : 1 < (1 + ‖a‖) / (2 * ‖b‖) := by
      rw [one_lt_div (by positivity : 0 < 2 * ‖b‖)]
      have : 0 < (1 - ‖b‖) ^ 2 := sq_pos_of_pos (by linarith)
      nlinarith [hb_norm_sq]
    have hgt_M : M < ‖deriv h z₀‖ := by rw [hnorm_dh]; nlinarith
    have hle_M : ‖deriv h z₀‖ ≤ M := le_csSup hS_bdd ⟨h, hh_mem, rfl⟩
    linarith
  have hdz_ne : deriv f z₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hf_deriv_norm; linarith
  let rot : ℂ := ((‖deriv f z₀‖ : ℝ) : ℂ) / deriv f z₀
  have hrot_norm : ‖rot‖ = 1 := by
    rw [show rot = _ from rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hdz_ne)]
  let φ : ℂ → ℂ := fun z => rot * f z
  have hφ_diff : DifferentiableOn ℂ φ U := (differentiableOn_const rot).mul hf_diff
  have hφ_bij : BijOn φ U (ball 0 1) := by
    refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ heq => ?_, fun w hw => ?_⟩
    · rw [mem_ball_zero_iff, show φ z = rot * f z from rfl, norm_mul, hrot_norm, one_mul]
      exact mem_ball_zero_iff.mp (hf_maps hz)
    · have hrot_ne : rot ≠ 0 := norm_ne_zero_iff.mp (by rw [hrot_norm]; exact one_ne_zero)
      exact hf_inj hz₁ hz₂ (mul_left_cancel₀ hrot_ne heq)
    · have hw' : rot⁻¹ * w ∈ ball 0 1 := by
        rw [mem_ball_zero_iff, norm_mul, norm_inv, hrot_norm, inv_one, one_mul]
        exact mem_ball_zero_iff.mp hw
      obtain ⟨z, hzU, hfz⟩ := hf_surj hw'
      have hrot_ne : rot ≠ 0 := norm_ne_zero_iff.mp (by rw [hrot_norm]; exact one_ne_zero)
      exact ⟨z, hzU, by simp [φ, hfz, mul_inv_cancel_left₀ hrot_ne]⟩
  have hinv := differentiableOn_invFunOn_of_bijOn hUopen isOpen_ball hφ_diff hφ_bij
  let ψ := Function.invFunOn φ U
  have hψ_bij : BijOn ψ (ball 0 1) U := by
    refine ⟨hinv.2.2.2, fun w₁ hw₁ w₂ hw₂ heq => ?_, fun z hz => ⟨φ z, hφ_bij.mapsTo hz, hinv.2.1 z hz⟩⟩
    have h1 := hinv.2.2.1 w₁ hw₁
    have h2 := hinv.2.2.1 w₂ hw₂
    have h3 : Function.invFunOn φ U w₁ = Function.invFunOn φ U w₂ := heq
    rw [← h1, ← h2, h3]
  have hdφ : deriv φ z₀ = ((M : ℝ) : ℂ) := by
    have h1 := ((hf_diff.differentiableAt (hUopen.mem_nhds hz₀)).hasDerivAt.const_mul rot).deriv
    change deriv φ z₀ = _
    rw [show deriv φ z₀ = rot * deriv f z₀ from h1]
    simp [rot, div_mul_cancel₀ _ hdz_ne, hf_deriv_norm]
  refine ⟨φ, ψ, hφ_diff, hinv.1, hφ_bij, hψ_bij, hinv.2.1, hinv.2.2.1,
    by simp [φ, hf_zero], by simp [hdφ, hM_pos], by simp [hdφ]⟩

end DualSmale.Proofs
end
end
