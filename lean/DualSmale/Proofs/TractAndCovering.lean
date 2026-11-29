/-
DualSmale — Proposition 4.4 (convergence domain Ω, simple connectivity via Maximum Modulus,
critical values = 0 via Hurwitz, universal logarithmic tract Ψ : ℍ → Ω via vertical-line
analytic continuation and Liouville exclusion of finite-degree covers) and Theorem 1.2 Step 2
globalization Ω = ℂ.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import DualSmale.Proofs.RiemannMappingFull
public import DualSmale.Proofs.HomologicalCauchy
public import DualSmale.Proofs.SchlichtAndKoebe
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

/-! ### Part 1: Convergence Domain `Ω` and Simple Connectivity (`HasNoHoles Ω`) -/

/-- Open set of points around which the polynomial sequence `F_k` converges uniformly on some
    closed ball. -/
def convOpen (F : ℕ → ℂ[X]) : Set ℂ :=
  {z : ℂ | ∃ r > 0, ∃ g : ℂ → ℂ, TendstoUniformlyOn (fun k => (F k).eval) g atTop (Metric.closedBall z r)}

/-- Connected component containing `0` of `convOpen F`. -/
def convDomain (F : ℕ → ℂ[X]) : Set ℂ :=
  connectedComponentIn (convOpen F) 0

/-- Pointwise limit function of `F_k` (valid and holomorphic on `convOpen F`). -/
def convLimit (F : ℕ → ℂ[X]) (z : ℂ) : ℂ :=
  limUnder atTop (fun k => (F k).eval z)

lemma isOpen_convOpen (F : ℕ → ℂ[X]) : IsOpen (convOpen F) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨r, hr, g, hlim⟩
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  have hdist : dist w z < r := Metric.mem_ball.mp hw
  refine ⟨r - dist w z, sub_pos.mpr hdist, g, hlim.mono fun u hu => ?_⟩
  rw [mem_closedBall] at hu ⊢
  linarith [dist_triangle u w z]

lemma tendstoLocallyUniformlyOn_convOpen (F : ℕ → ℂ[X]) :
    TendstoLocallyUniformlyOn (fun k => (F k).eval) (convLimit F) atTop (convOpen F) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_convOpen F)]
  intro K hKsub hKcomp
  have hcov : ∀ z ∈ K, ∃ r > 0, ∃ g : ℂ → ℂ,
      TendstoUniformlyOn (fun k => (F k).eval) g atTop (Metric.closedBall z r) :=
    fun z hz => hKsub hz
  choose r hr g hglim using hcov
  have hopen_cov : K ⊆ ⋃ z : K, Metric.ball z.1 (r z.1 z.2) := fun z hz =>
    mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr z hz)⟩
  obtain ⟨FinS, hFinS⟩ := hKcomp.elim_finite_subcover (fun z : K => Metric.ball z.1 (r z.1 z.2))
    (fun _ => isOpen_ball) hopen_cov
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hfin : ∀ z ∈ FinS, ∀ᶠ k in atTop, ∀ w ∈ Metric.closedBall z.1 (r z.1 z.2),
      dist (convLimit F w) ((F k).eval w) < ε := by
    intro z _
    have heq : Set.EqOn (g z.1 z.2) (convLimit F) (Metric.closedBall z.1 (r z.1 z.2)) := fun w hw =>
      ((hglim z.1 z.2).tendsto_at hw).limUnder_eq.symm
    have h1 := Metric.tendstoUniformlyOn_iff.mp ((hglim z.1 z.2).congr_right fun w hw => heq hw) ε hε
    exact h1
  have hall := (Filter.eventually_all_finset FinS).mpr hfin
  filter_upwards [hall] with k hk w hwK
  obtain ⟨z, hzS, hwz⟩ := mem_iUnion₂.mp (hFinS hwK)
  exact hk z hzS w (ball_subset_closedBall hwz)

lemma differentiableOn_convOpen (F : ℕ → ℂ[X]) :
    DifferentiableOn ℂ (convLimit F) (convOpen F) :=
  (tendstoLocallyUniformlyOn_convOpen F).differentiableOn
    (Eventually.of_forall fun k => (F k).differentiable.differentiableOn) (isOpen_convOpen F)

/-- **Maximum-Modulus Simple Connectivity of `Ω = convDomain F`:**
    If `0 ∈ convOpen F`, then `HasNoHoles (convDomain F)`! -/
theorem hasNoHoles_convDomain {F : ℕ → ℂ[X]} (h0 : (0 : ℂ) ∈ convOpen F) :
    HasNoHoles (convDomain F) := by
  have hopen : IsOpen (convDomain F) := (isOpen_convOpen F).connectedComponentIn
  have hconn : IsConnected (convDomain F) :=
    ⟨⟨0, mem_connectedComponentIn h0⟩, isPreconnected_connectedComponentIn⟩
  refine ⟨hopen, hconn, fun W hWopen hWconn hWbdd hWfront => ?_⟩
  have hfront_comp : IsCompact (frontier W) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hWbdd.closure).of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  have hfront_sub : frontier W ⊆ convOpen F := hWfront.trans (connectedComponentIn_subset _ _)
  have hfront_unif : TendstoUniformlyOn (fun k => (F k).eval) (convLimit F) atTop (frontier W) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_convOpen F)).mp
      (tendstoLocallyUniformlyOn_convOpen F) (frontier W) hfront_sub hfront_comp
  have hcauchy_cl : UniformCauchySeqOn (fun k => (F k).eval) atTop (closure W) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp hfront_unif (ε / 3) (by positivity))
    refine ⟨N, fun m hm n hn z hz => ?_⟩
    have hdiff_front : ∀ w ∈ frontier W, ‖(F m - F n).eval w‖ ≤ 2 * ε / 3 := fun w hw => by
      rw [Polynomial.eval_sub]
      have h1 : ‖(F m).eval w - convLimit F w‖ < ε / 3 := by
        simpa [dist_eq_norm, norm_sub_rev] using hN m hm w hw
      have h2 : ‖convLimit F w - (F n).eval w‖ < ε / 3 := by
        simpa [dist_eq_norm] using hN n hn w hw
      have htri : ‖(F m).eval w - (F n).eval w‖ ≤
          ‖(F m).eval w - convLimit F w‖ + ‖convLimit F w - (F n).eval w‖ := by
        calc ‖(F m).eval w - (F n).eval w‖ =
            ‖((F m).eval w - convLimit F w) + (convLimit F w - (F n).eval w)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hWbdd
      ((F m - F n).differentiable.diffContOnCl (s := W)) hdiff_front hz
    rw [Polynomial.eval_sub] at hmax
    rw [dist_eq_norm]
    linarith
  have hg_ex : ∀ z ∈ closure W, ∃ y : ℂ, Tendsto (fun k => (F k).eval z) atTop (𝓝 y) := fun z hz =>
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => by
      obtain ⟨N, hN⟩ := (Metric.uniformCauchySeqOn_iff.mp hcauchy_cl) ε hε
      exact ⟨N, fun m hm n hn => hN m hm n hn z hz⟩)
  let g : ℂ → ℂ := fun z => limUnder atTop (fun k => (F k).eval z)
  have hgunif : TendstoUniformlyOn (fun k => (F k).eval) g atTop (closure W) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.uniformCauchySeqOn_iff.mp hcauchy_cl) (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop N] with m hm z hz
    obtain ⟨y, hy⟩ := hg_ex z hz
    have hgz : g z = y := hy.limUnder_eq
    rw [hgz, dist_comm]
    have hle : dist ((F m).eval z) y ≤ ε / 2 :=
      le_of_tendsto (tendsto_const_nhds.dist hy) (Filter.eventually_atTop.mpr ⟨N, fun n hn => (hN m hm n hn z hz).le⟩)
    linarith
  have hW_sub_open : W ⊆ convOpen F := by
    intro z hzW
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hzW)
    refine ⟨r / 2, half_pos hr, g, hgunif.mono ?_⟩
    exact ((closedBall_subset_ball (half_lt_self hr)).trans hball).trans subset_closure
  have hfront_ne : (frontier W).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hclopen : IsClopen W :=
      ⟨closure_subset_iff_isClosed.mp (diff_eq_empty.mp (by rwa [frontier, hWopen.interior_eq] at hempty)), hWopen⟩
    have hWuniv : W = univ := hclopen.eq_univ hWconn.nonempty
    obtain ⟨R, hR⟩ := hWbdd.subset_closedBall (0 : ℂ)
    have : ((R + 1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R := hR (by rw [hWuniv]; exact mem_univ _)
    rw [mem_closedBall_zero_iff, Complex.norm_real] at this
    have hRnn : 0 ≤ R := by
      rcases hWconn.nonempty with ⟨w, hw⟩
      exact le_trans (norm_nonneg w) (mem_closedBall_zero_iff.mp (hR hw))
    rw [Real.norm_of_nonneg (by linarith)] at this
    linarith
  rcases hfront_ne with ⟨w₀, hw₀⟩
  have hins_conn : IsPreconnected (insert w₀ W) :=
    hWconn.isPreconnected.subset_closure (subset_insert w₀ W) (fun z hz => by
      rcases hz with rfl | hzW
      · exact frontier_subset_closure hw₀
      · exact subset_closure hzW)
  have hins_sub : insert w₀ W ⊆ convOpen F := insert_subset (hfront_sub hw₀) hW_sub_open
  have hmem_dom : w₀ ∈ convDomain F := hWfront hw₀
  have hcomp_eq : connectedComponentIn (convOpen F) w₀ = convDomain F :=
    (connectedComponentIn_eq hmem_dom).symm
  have hsub_dom : insert w₀ W ⊆ convDomain F := by
    rw [← hcomp_eq]
    exact hins_conn.subset_connectedComponentIn (mem_insert w₀ W) hins_sub
  exact (subset_insert w₀ W).trans hsub_dom

/-- **Inverse-Branch Domain Inclusion (`f '' ball 0 1 ⊆ convDomain F`):**
    If `f_k : ball 0 1 → ℂ` are holomorphic injective right inverses of `F_k` (`F_k(f_k(w)) = w`)
    converging locally uniformly to `f` (`f 0 = 0`, `deriv f 0 = 1`), then `f '' ball 0 1 ⊆ convDomain F`
    and `convLimit F (f w) = w` on `ball 0 1`. -/
theorem image_unit_ball_subset_convDomain
    (F : ℕ → ℂ[X]) (f_seq : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hf_seq : ∀ k, DifferentiableOn ℂ (f_seq k) (Metric.ball 0 1))
    (hinj_seq : ∀ k, InjOn (f_seq k) (Metric.ball 0 1))
    (hinv_seq : ∀ k, ∀ w ∈ Metric.ball (0 : ℂ) 1, (F k).eval (f_seq k w) = w)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hinj : InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hlim : TendstoLocallyUniformlyOn f_seq f atTop (Metric.ball 0 1)) :
    f '' Metric.ball (0 : ℂ) 1 ⊆ convDomain F ∧
    (0 : ℂ) ∈ convOpen F ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 1, convLimit F (f w) = w) ∧
    convLimit F 0 = 0 ∧ deriv (convLimit F) 0 = 1 := by
  have hopen_img : IsOpen (f '' Metric.ball (0 : ℂ) 1) := by
    have h1 := (hf.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected
    have hopen_fn := h1.resolve_left fun ⟨c, hc⟩ => by
      have h0B : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
      have heq := hinj h0B hhalf ((hc 0 h0B).trans (hc _ hhalf).symm)
      norm_num at heq
    exact hopen_fn _ Subset.rfl isOpen_ball
  have hbij : BijOn f (Metric.ball (0 : ℂ) 1) (f '' Metric.ball (0 : ℂ) 1) :=
    ⟨mapsTo_image f _, hinj, surjOn_image f _⟩
  have hinv_f := differentiableOn_invFunOn_of_bijOn isOpen_ball hopen_img hf hbij
  let g := Function.invFunOn f (Metric.ball (0 : ℂ) 1)
  have hsub_open : f '' Metric.ball (0 : ℂ) 1 ⊆ convOpen F := by
    rintro _ ⟨w₀, hw₀, rfl⟩
    have h1mw : 0 < 1 - ‖w₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw₀)
    let r : ℝ := (1 - ‖w₀‖) / 2
    have hr : 0 < r := half_pos h1mw
    have hcb_w : Metric.closedBall w₀ r ⊆ Metric.ball (0 : ℂ) 1 := fun w hw => by
      rw [mem_ball_zero_iff]
      have hdw : ‖w - w₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hw
      have htri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by
        calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
          _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
      dsimp [r] at hdw; linarith
    have hsph_pos : ∀ w ∈ Metric.sphere w₀ r, 0 < ‖f w - f w₀‖ := fun w hw => by
      refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => ?_)
      have hweq := hinj (hcb_w (sphere_subset_closedBall hw)) hw₀ heq
      rw [hweq, mem_sphere, dist_self] at hw; linarith
    have hcont_s : ContinuousOn (fun w => ‖f w - f w₀‖) (Metric.sphere w₀ r) :=
      continuous_norm.comp_continuousOn
        ((hf.continuousOn.mono (sphere_subset_closedBall.trans hcb_w)).sub continuousOn_const)
    obtain ⟨w_min, hw_min, hmin⟩ :=
      (isCompact_sphere w₀ r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr.le) hcont_s
    set m : ℝ := ‖f w_min - f w₀‖
    have hm : 0 < m := hsph_pos w_min hw_min
    have hcover : ∀ᶠ k in atTop, Metric.closedBall (f w₀) (m / 6) ⊆ f_seq k '' Metric.closedBall w₀ r := by
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hlim
        (Metric.closedBall w₀ r) hcb_w (isCompact_closedBall w₀ r)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (m / 8) (by positivity)] with k hk
      have hnc : ∃ᶠ w in 𝓝 w₀, f_seq k w ≠ f_seq k w₀ := by
        have : ∀ᶠ w in 𝓝[≠] w₀, f_seq k w ≠ f_seq k w₀ := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw₀)] with w hwne hwB heq
          exact hwne (hinj_seq k hwB hw₀ heq)
        exact this.frequently.filter_mono nhdsWithin_le_nhds
      have hsub := DiffContOnCl.ball_subset_image_closedBall
        (f := f_seq k) (z₀ := w₀) (r := r) (ε := 3 * m / 4)
        ⟨(hf_seq k).mono (ball_subset_closedBall.trans hcb_w),
          ((hf_seq k).mono hcb_w).continuousOn.mono closure_ball_subset_closedBall⟩ hr
        (fun w hw => by
          have hfw : m ≤ ‖f w - f w₀‖ := hmin hw
          have h1 : ‖f w - f_seq k w‖ < m / 8 := by simpa [dist_eq_norm] using hk w (sphere_subset_closedBall hw)
          have h2 : ‖f w₀ - f_seq k w₀‖ < m / 8 := by simpa [dist_eq_norm] using hk w₀ (mem_closedBall_self hr.le)
          have htri : ‖f w - f w₀‖ ≤ ‖f w - f_seq k w‖ + ‖f_seq k w - f_seq k w₀‖ + ‖f_seq k w₀ - f w₀‖ := by
            calc ‖f w - f w₀‖ = ‖(f w - f_seq k w) + (f_seq k w - f_seq k w₀) + (f_seq k w₀ - f w₀)‖ := by ring_nf
              _ ≤ ‖(f w - f_seq k w) + (f_seq k w - f_seq k w₀)‖ + ‖f_seq k w₀ - f w₀‖ := norm_add_le _ _
              _ ≤ _ := by gcongr; exact norm_add_le _ _
          rw [norm_sub_rev (f_seq k w₀) (f w₀)] at htri
          linarith)
        hnc
      intro z hz
      apply hsub
      rw [mem_ball, dist_eq_norm]
      have hz1 : ‖z - f w₀‖ ≤ m / 6 := by simpa [mem_closedBall, dist_eq_norm] using hz
      have h2 : ‖f w₀ - f_seq k w₀‖ < m / 8 := by simpa [dist_eq_norm] using hk w₀ (mem_closedBall_self hr.le)
      have htri : ‖z - f_seq k w₀‖ ≤ ‖z - f w₀‖ + ‖f w₀ - f_seq k w₀‖ := by
        calc ‖z - f_seq k w₀‖ = ‖(z - f w₀) + (f w₀ - f_seq k w₀)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    obtain ⟨δ₀, hδ₀, hball_img⟩ := Metric.mem_nhds_iff.mp (hopen_img.mem_nhds ⟨w₀, hw₀, rfl⟩)
    let δ : ℝ := min (m / 6) (δ₀ / 2)
    have hδ : 0 < δ := lt_min (by positivity) (half_pos hδ₀)
    have hcb_img : Metric.closedBall (f w₀) δ ⊆ f '' Metric.ball (0 : ℂ) 1 :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀))).trans hball_img
    have hcb_m4 : Metric.closedBall (f w₀) δ ⊆ Metric.closedBall (f w₀) (m / 6) :=
      closedBall_subset_closedBall (min_le_left _ _)
    refine ⟨δ, hδ, g, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hKf_sub : f '' Metric.closedBall w₀ r ⊆ f '' Metric.ball (0 : ℂ) 1 := image_mono hcb_w
    have hKf_comp : IsCompact (f '' Metric.closedBall w₀ r) :=
      (isCompact_closedBall w₀ r).image_of_continuousOn (hf.continuousOn.mono hcb_w)
    let K₂ : Set ℂ := Metric.closedBall (f w₀) δ ∪ f '' Metric.closedBall w₀ r
    have hK₂_comp : IsCompact K₂ := (isCompact_closedBall (f w₀) δ).union hKf_comp
    have hK₂_sub : K₂ ⊆ f '' Metric.ball (0 : ℂ) 1 := union_subset hcb_img hKf_sub
    have hg_uc : UniformContinuousOn g K₂ :=
      hK₂_comp.uniformContinuousOn_of_continuous (hinv_f.1.continuousOn.mono hK₂_sub)
    obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hg_uc ε hε
    have hunif_f := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hlim
      (Metric.closedBall w₀ r) hcb_w (isCompact_closedBall w₀ r)
    filter_upwards [hcover, Metric.tendstoUniformlyOn_iff.mp hunif_f η hη] with k hcov_k hf_k z hz
    obtain ⟨w_k, hw_k, hfk_eq⟩ := hcov_k (hcb_m4 hz)
    have hFk_val : (F k).eval z = w_k := by rw [← hfk_eq]; exact hinv_seq k w_k (hcb_w hw_k)
    have hgw_k : g (f w_k) = w_k := hinv_f.2.1 w_k (hcb_w hw_k)
    have hdist_z : dist z (f w_k) < η := by
      rw [← hfk_eq, dist_comm]
      exact hf_k w_k hw_k
    rw [hFk_val, ← hgw_k]
    exact hη_uc z (Or.inl hz) (f w_k) (Or.inr ⟨w_k, hw_k, rfl⟩) hdist_z
  have h0_open : (0 : ℂ) ∈ convOpen F := hsub_open ⟨0, mem_ball_self zero_lt_one, hf0⟩
  have hsub_dom : f '' Metric.ball (0 : ℂ) 1 ⊆ convDomain F := by
    have hconn_img : IsPreconnected (f '' Metric.ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image f hf.continuousOn
    exact hconn_img.subset_connectedComponentIn ⟨0, mem_ball_self zero_lt_one, hf0⟩ hsub_open
  have hcomp_id : ∀ w ∈ Metric.ball (0 : ℂ) 1, convLimit F (f w) = w := by
    intro w hw
    have hlim_Fk : Tendsto (fun k => (F k).eval (f_seq k w)) atTop (𝓝 w) := by
      have heq : (fun k => (F k).eval (f_seq k w)) = fun _ => w := funext fun k => hinv_seq k w hw
      rw [heq]; exact tendsto_const_nhds
    have hfw_dom : f w ∈ convOpen F := hsub_open ⟨w, hw, rfl⟩
    obtain ⟨r, hr, g₀, hg₀⟩ := hfw_dom
    have hg₀_eq : convLimit F (f w) = g₀ (f w) := (hg₀.tendsto_at (mem_closedBall_self hr.le)).limUnder_eq
    have hf_tend : Tendsto (fun k => f_seq k w) atTop (𝓝 (f w)) := hlim.tendsto_at hw
    have hcont_g₀ : ContinuousAt g₀ (f w) := by
      have hg₀_cont : ContinuousOn g₀ (Metric.closedBall (f w) r) :=
        hg₀.continuousOn (Eventually.of_forall fun k => (F k).continuous.continuousOn).frequently
      exact hg₀_cont.continuousAt (Metric.closedBall_mem_nhds (f w) hr)
    have hlim_comp : Tendsto (fun k => (F k).eval (f_seq k w)) atTop (𝓝 (g₀ (f w))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp hcont_g₀ (ε / 2) (half_pos hε)
      have hev1 := hf_tend.eventually (Metric.ball_mem_nhds (f w) (lt_min hr hδ))
      have hev2 := Metric.tendstoUniformlyOn_iff.mp hg₀ (ε / 2) (half_pos hε)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
      refine ⟨N, fun k hk => ?_⟩
      have h1 := (hN k hk).1
      have h2 := (hN k hk).2 (f_seq k w) (by
        rw [mem_closedBall]; exact (lt_of_lt_of_le (Metric.mem_ball.mp h1) (min_le_left _ _)).le)
      have h3 := hδc (lt_of_lt_of_le (Metric.mem_ball.mp h1) (min_le_right _ _))
      rw [dist_comm] at h2
      linarith [dist_triangle ((F k).eval (f_seq k w)) (g₀ (f_seq k w)) (g₀ (f w))]
    rw [hg₀_eq]
    exact tendsto_nhds_unique hlim_comp hlim_Fk
  have hF0 : convLimit F 0 = 0 := by simpa [hf0] using hcomp_id 0 (mem_ball_self zero_lt_one)
  have hdF0 : deriv (convLimit F) 0 = 1 := by
    have hFd := ((differentiableOn_convOpen F).differentiableAt ((isOpen_convOpen F).mem_nhds h0_open)).hasDerivAt
    have hfd := (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    rw [hdf0] at hfd
    have hcomp := (hf0 ▸ hFd).comp (0 : ℂ) hfd
    have hev : (fun w => convLimit F (f w)) =ᶠ[𝓝 (0 : ℂ)] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hcomp_id
    have h1 : deriv (convLimit F) (f 0) = 1 := by
      simpa [Function.comp_def] using (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (0 : ℂ))
    rwa [hf0] at h1
  exact ⟨hsub_dom, h0_open, hcomp_id, hF0, hdF0⟩

/-! ### Part 2: Every Critical Point of `convLimit F` in `Ω` Has Value `0` (Hurwitz) -/

/-- **Hurwitz Zero-Limit Lemma on `Ω = convDomain F`:**
    If `d_k → ∞`, `d_k * D(F_k) ≤ J`, and `deriv (convLimit F) 0 = 1`, then every critical point
    `z₀ ∈ convDomain F` of `convLimit F` satisfies `convLimit F z₀ = 0`. -/
theorem crit_value_zero_on_convDomain
    (F : ℕ → ℂ[X]) (d_seq : ℕ → ℕ) (J : ℝ)
    (h0 : (0 : ℂ) ∈ convOpen F) (hdF0 : deriv (convLimit F) 0 = 1)
    (hd_inf : Tendsto (fun k => (d_seq k : ℝ)) atTop atTop)
    (hcrit_bd : ∀ k, ∀ c : ℂ, (F k).derivative.eval c = 0 →
      ‖(F k).eval c‖ ≤ J * ‖c‖ / (d_seq k : ℝ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ convDomain F) (hcrit : deriv (convLimit F) z₀ = 0) :
    convLimit F z₀ = 0 := by
  have hdom_open : IsOpen (convDomain F) := (isOpen_convOpen F).connectedComponentIn
  have hdom_conn : IsPreconnected (convDomain F) := isPreconnected_connectedComponentIn
  have hlim_dom : TendstoLocallyUniformlyOn (fun k => (F k).eval) (convLimit F) atTop (convDomain F) :=
    (tendstoLocallyUniformlyOn_convOpen F).mono (connectedComponentIn_subset _ _)
  have hlim_deriv : TendstoLocallyUniformlyOn (fun k => (F k).derivative.eval) (deriv (convLimit F)) atTop (convDomain F) := by
    have h1 := hlim_dom.deriv (Eventually.of_forall fun k => (F k).differentiable.differentiableOn) hdom_open
    have heq_fn : (deriv ∘ fun k x => (F k).eval x) = fun k => (F k).derivative.eval := by
      funext k z; exact ((F k).hasDerivAt z).deriv
    rwa [heq_fn] at h1
  have hF'_an : AnalyticOnNhd ℂ (deriv (convLimit F)) (convDomain F) :=
    ((differentiableOn_convOpen F).mono (connectedComponentIn_subset _ _)).analyticOnNhd hdom_open |>.deriv
  -- `deriv (convLimit F)` is not identically zero on `convDomain F` since `deriv (convLimit F) 0 = 1`!
  have hnz_ev : ∀ᶠ w in 𝓝[≠] z₀, deriv (convLimit F) w ≠ 0 := by
    rcases (hF'_an z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with hzero | hnz
    · exfalso
      have h0_all := hF'_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hdom_conn hz₀ hzero
      have h0dom : (0 : ℂ) ∈ convDomain F := mem_connectedComponentIn h0
      have := h0_all h0dom
      rw [hdF0] at this; exact one_ne_zero this
    · exact hnz
  -- For every small `r > 0`, Hurwitz produces a critical point `c_k ∈ closedBall z₀ r` of `F k` for large `k`!
  have happrox : ∀ ε > 0, ‖convLimit F z₀‖ < ε := by
    intro ε hε
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hdom_open.mem_nhds hz₀)
    obtain ⟨r₂, hr₂, hnz₂⟩ := Metric.mem_nhdsWithin_iff.mp hnz_ev
    have hcont_F : ContinuousAt (convLimit F) z₀ :=
      ((differentiableOn_convOpen F).differentiableAt ((isOpen_convOpen F).mem_nhds
        (connectedComponentIn_subset _ _ hz₀))).continuousAt
    obtain ⟨r₃, hr₃, hclose_F⟩ := Metric.continuousAt_iff.mp hcont_F (ε / 3) (by positivity)
    let r : ℝ := min (min (r₁ / 2) (r₂ / 2)) (r₃ / 2)
    have hr : 0 < r := by positivity
    have hcb_dom : Metric.closedBall z₀ r ⊆ convDomain F :=
      (closedBall_subset_ball (by grind : r < r₁)).trans hball₁
    have hsph_pos : ∀ w ∈ Metric.sphere z₀ r, 0 < ‖deriv (convLimit F) w‖ := fun w hw => by
      refine norm_pos_iff.mpr (hnz₂ ⟨?_, ?_⟩)
      · rw [mem_ball, mem_sphere.mp hw]; grind
      · intro heq; rw [heq, mem_sphere, dist_self] at hw; linarith
    have hcont_s : ContinuousOn (fun w => ‖deriv (convLimit F) w‖) (Metric.sphere z₀ r) :=
      continuous_norm.comp_continuousOn
        (hF'_an.continuousOn.mono (sphere_subset_closedBall.trans hcb_dom))
    obtain ⟨w_min, hw_min, hmin⟩ :=
      (isCompact_sphere z₀ r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr.le) hcont_s
    set m : ℝ := ‖deriv (convLimit F) w_min‖
    have hm : 0 < m := hsph_pos w_min hw_min
    have hunif_F := (tendstoLocallyUniformlyOn_iff_forall_isCompact hdom_open).mp hlim_dom
      (Metric.closedBall z₀ r) hcb_dom (isCompact_closedBall z₀ r)
    have hunif_F' := (tendstoLocallyUniformlyOn_iff_forall_isCompact hdom_open).mp hlim_deriv
      (Metric.closedBall z₀ r) hcb_dom (isCompact_closedBall z₀ r)
    have hev_F := Metric.tendstoUniformlyOn_iff.mp hunif_F (ε / 3) (by positivity)
    have hev_F' := Metric.tendstoUniformlyOn_iff.mp hunif_F' (m / 4) (by positivity)
    have hev_d : ∀ᶠ k in atTop, J * (‖z₀‖ + r) / (d_seq k : ℝ) < ε / 3 := by
      have hdiv : Tendsto (fun k => J * (‖z₀‖ + r) / (d_seq k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hd_inf
      exact hdiv.eventually (gt_mem_nhds (by positivity))
    obtain ⟨k, hkF, hkF', hkd⟩ := (hev_F.and (hev_F'.and hev_d)).exists
    -- Show `0 ∈ (F k).derivative.eval '' closedBall z₀ r`!
    have hnc : ∃ᶠ w in 𝓝 z₀, (F k).derivative.eval w ≠ (F k).derivative.eval z₀ := by
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      have hconst_ev : ∀ᶠ w in 𝓝 z₀, (F k).derivative.eval w = (F k).derivative.eval z₀ :=
        hnot.mono fun w hw => not_not.mp hw
      have hpoly_eq : (F k).derivative = C ((F k).derivative.eval z₀) := by
        have h1 := ((AnalyticOnNhd.eval_polynomial (F k).derivative).eqOn_of_preconnected_of_eventuallyEq
          (analyticOnNhd_const (𝕜 := ℂ)) isPreconnected_univ (mem_univ z₀) hconst_ev)
        apply Polynomial.funext
        intro w; simpa using h1 (mem_univ w)
      have hw_sph : w_min ∈ Metric.closedBall z₀ r := sphere_subset_closedBall hw_min
      have h1 : ‖deriv (convLimit F) w_min - (F k).derivative.eval w_min‖ < m / 4 := by
        simpa [dist_eq_norm] using hkF' w_min hw_sph
      have h2 : ‖deriv (convLimit F) z₀ - (F k).derivative.eval z₀‖ < m / 4 := by
        simpa [dist_eq_norm] using hkF' z₀ (mem_closedBall_self hr.le)
      rw [hcrit, zero_sub, norm_neg] at h2
      have hval_eq : (F k).derivative.eval w_min = (F k).derivative.eval z₀ := by rw [hpoly_eq]; simp
      rw [hval_eq] at h1
      have htri : m ≤ ‖deriv (convLimit F) w_min - (F k).derivative.eval z₀‖ + ‖(F k).derivative.eval z₀‖ := by
        calc m = ‖deriv (convLimit F) w_min‖ := rfl
          _ = ‖(deriv (convLimit F) w_min - (F k).derivative.eval z₀) + (F k).derivative.eval z₀‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    have hsub := DiffContOnCl.ball_subset_image_closedBall
      (f := (F k).derivative.eval) (z₀ := z₀) (r := r) (ε := m / 2)
      ((F k).derivative.differentiable.diffContOnCl) hr
      (fun w hw => by
        have hgw : m ≤ ‖deriv (convLimit F) w‖ := hmin hw
        have h1 : ‖deriv (convLimit F) w - (F k).derivative.eval w‖ < m / 4 := by
          simpa [dist_eq_norm] using hkF' w (sphere_subset_closedBall hw)
        have h2 : ‖deriv (convLimit F) z₀ - (F k).derivative.eval z₀‖ < m / 4 := by
          simpa [dist_eq_norm] using hkF' z₀ (mem_closedBall_self hr.le)
        rw [hcrit, zero_sub, norm_neg] at h2
        have htri : ‖deriv (convLimit F) w‖ ≤
            ‖deriv (convLimit F) w - (F k).derivative.eval w‖ +
            ‖(F k).derivative.eval w - (F k).derivative.eval z₀‖ + ‖(F k).derivative.eval z₀‖ := by
          calc ‖deriv (convLimit F) w‖ =
              ‖(deriv (convLimit F) w - (F k).derivative.eval w) +
                ((F k).derivative.eval w - (F k).derivative.eval z₀) + (F k).derivative.eval z₀‖ := by ring_nf
            _ ≤ ‖(deriv (convLimit F) w - (F k).derivative.eval w) +
                ((F k).derivative.eval w - (F k).derivative.eval z₀)‖ + ‖(F k).derivative.eval z₀‖ := norm_add_le _ _
            _ ≤ _ := by gcongr; exact norm_add_le _ _
        linarith)
      hnc
    have h0_in : (0 : ℂ) ∈ Metric.ball ((F k).derivative.eval z₀) (m / 2 / 2) := by
      rw [mem_ball, dist_eq_norm, zero_sub, norm_neg]
      have h2 : ‖deriv (convLimit F) z₀ - (F k).derivative.eval z₀‖ < m / 4 := by
        simpa [dist_eq_norm] using hkF' z₀ (mem_closedBall_self hr.le)
      rw [hcrit, zero_sub, norm_neg] at h2
      linarith
    obtain ⟨c, hc_cb, hc_crit⟩ := hsub h0_in
    have hc_norm : ‖c‖ ≤ ‖z₀‖ + r := by
      have h1 : ‖c - z₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hc_cb
      calc ‖c‖ = ‖(c - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖c - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + r := by linarith
    have hFkc : ‖(F k).eval c‖ < ε / 3 := by
      have h1 := hcrit_bd k c hc_crit
      have hd_pos : 0 ≤ (d_seq k : ℝ) := Nat.cast_nonneg _
      by_cases hJ_nn : 0 ≤ J
      · have h2 : J * ‖c‖ / (d_seq k : ℝ) ≤ J * (‖z₀‖ + r) / (d_seq k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_norm hJ_nn) hd_pos
        linarith
      · push_neg at hJ_nn
        have h2 : J * ‖c‖ / (d_seq k : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hJ_nn.le (norm_nonneg c)) hd_pos
        linarith
    have hFc_Fkc : ‖convLimit F c - (F k).eval c‖ < ε / 3 := by
      simpa [dist_eq_norm] using hkF c hc_cb
    have hFc_Fz0 : ‖convLimit F c - convLimit F z₀‖ < ε / 3 := by
      have hc_r3 : dist c z₀ < r₃ := lt_of_le_of_lt (mem_closedBall.mp hc_cb) (by grind)
      simpa [dist_eq_norm] using hclose_F hc_r3
    have htri : ‖convLimit F z₀‖ ≤
        ‖convLimit F z₀ - convLimit F c‖ + ‖convLimit F c - (F k).eval c‖ + ‖(F k).eval c‖ := by
      calc ‖convLimit F z₀‖ =
          ‖(convLimit F z₀ - convLimit F c) + (convLimit F c - (F k).eval c) + (F k).eval c‖ := by ring_nf
        _ ≤ ‖(convLimit F z₀ - convLimit F c) + (convLimit F c - (F k).eval c)‖ + ‖(F k).eval c‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    rw [norm_sub_rev (convLimit F z₀) (convLimit F c)] at htri
    linarith
  by_contra hne
  have hpos : 0 < ‖convLimit F z₀‖ := norm_pos_iff.mpr hne
  linarith [happrox ‖convLimit F z₀‖ hpos]

/-! ### Part 3: Uniqueness of Holomorphic Lifts & Universal Logarithmic Tract `Ψ : ℍ → Ω` -/

/-- Twice-punctured disc-lifting property for `F : Ω → ℂ` over `ℂ \ {0, A}`. -/
def HasTwicePuncturedDiscLifting (Ω : Set ℂ) (F : ℂ → ℂ) (A : ℂ) : Prop :=
  ∀ y ∈ Ω, F y ≠ 0 → F y ≠ A →
    ∃ h : ℂ → ℂ,
      DifferentiableOn ℂ h (Metric.ball (F y) (min ‖F y‖ ‖F y - A‖)) ∧
      MapsTo h (Metric.ball (F y) (min ‖F y‖ ‖F y - A‖)) Ω ∧
      h (F y) = y ∧
      ∀ w ∈ Metric.ball (F y) (min ‖F y‖ ‖F y - A‖), F (h w) = w

/-- **Uniqueness of Continuous Lifts:**
    If `h₁, h₂ : U → Ω` are continuous on an open connected set `U`, lift the same map `Φ`
    (`F ∘ h₁ = F ∘ h₂ = Φ` with `Φ(U) ⊆ ℂ \ {0, A}`), and agree at one point `s₀ ∈ U`, then
    `h₁ = h₂` on all of `U`. -/
lemma eqOn_lift_of_eq {Ω U : Set ℂ} {F Φ : ℂ → ℂ} {A : ℂ}
    (hΩ : IsOpen Ω) (hF : DifferentiableOn ℂ F Ω)
    (hlift : HasTwicePuncturedDiscLifting Ω F A)
    (hU : IsOpen U) (hUc : IsPreconnected U)
    {h₁ h₂ : ℂ → ℂ} (hh₁c : ContinuousOn h₁ U) (hh₂c : ContinuousOn h₂ U)
    (hh₁m : MapsTo h₁ U Ω) (hh₂m : MapsTo h₂ U Ω)
    (hF₁ : ∀ s ∈ U, F (h₁ s) = Φ s) (hF₂ : ∀ s ∈ U, F (h₂ s) = Φ s)
    (hΦnz : ∀ s ∈ U, Φ s ≠ 0 ∧ Φ s ≠ A)
    {s₀ : ℂ} (hs₀ : s₀ ∈ U) (heq₀ : h₁ s₀ = h₂ s₀) :
    Set.EqOn h₁ h₂ U := by
  have hopen_eq : IsOpen (U ∩ {s | h₁ s = h₂ s}) := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨hsU, hseq⟩
    set y : ℂ := h₁ s
    have hyΩ : y ∈ Ω := hh₁m hsU
    have hFy : F y = Φ s := hF₁ s hsU
    have hFy_nz : F y ≠ 0 ∧ F y ≠ A := hFy.symm ▸ hΦnz s hsU
    obtain ⟨h, hh_diff, _, hhy, hhF⟩ := hlift y hyΩ hFy_nz.1 hFy_nz.2
    -- Differentiate `F (h w) = w` at `F y` → `deriv F y ≠ 0`, so `F` is locally injective at `y`!
    have hr_pos : 0 < min ‖F y‖ ‖F y - A‖ :=
      lt_min (norm_pos_iff.mpr hFy_nz.1) (norm_pos_iff.mpr (sub_ne_zero.mpr hFy_nz.2))
    have hFd := (hF.differentiableAt (hΩ.mem_nhds hyΩ)).hasDerivAt
    have hhd := (hh_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr_pos))).hasDerivAt
    have hcomp := (hhy ▸ hFd).comp (F y) hhd
    have hev : (fun w => F (h w)) =ᶠ[𝓝 (F y)] id :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr_pos)) hhF
    have hprod1 : deriv F y * deriv h (F y) = 1 := by
      have h0 : deriv F (h (F y)) * deriv h (F y) = 1 := by
        simpa [Function.comp_def] using (hcomp.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id (F y))
      rwa [hhy] at h0
    have hdF_ne : deriv F y ≠ 0 := left_ne_zero_of_mul_eq_one hprod1
    have hFsd : HasStrictDerivAt F (deriv F y) y := (hF.analyticAt (hΩ.mem_nhds hyΩ)).hasStrictDerivAt
    have hleft := hFsd.eventually_left_inverse hdF_ne
    obtain ⟨ε, hε, hball_inv⟩ := Metric.eventually_nhds_iff_ball.mp hleft
    have h1_ev : ∀ᶠ u in 𝓝 s, h₁ u ∈ Metric.ball y ε :=
      (hh₁c.continuousAt (hU.mem_nhds hsU)).tendsto.eventually (Metric.ball_mem_nhds y hε)
    have h2_ev : ∀ᶠ u in 𝓝 s, h₂ u ∈ Metric.ball y ε :=
      (hh₂c.continuousAt (hU.mem_nhds hsU)).tendsto.eventually (by rw [← hseq]; exact Metric.ball_mem_nhds y hε)
    filter_upwards [hU.mem_nhds hsU, h1_ev, h2_ev] with u huU hu1 hu2
    refine ⟨huU, ?_⟩
    have hinv1 := hball_inv (h₁ u) hu1
    have hinv2 := hball_inv (h₂ u) hu2
    change h₁ u = h₂ u
    rw [← hinv1, ← hinv2, hF₁ u huU, hF₂ u huU]
  have hopen_ne : IsOpen (U ∩ {s | h₁ s ≠ h₂ s}) := by
    rw [isOpen_iff_mem_nhds]
    rintro s ⟨hsU, hsne⟩
    have hcont : ContinuousAt (fun u => h₁ u - h₂ u) s :=
      (hh₁c.continuousAt (hU.mem_nhds hsU)).sub (hh₂c.continuousAt (hU.mem_nhds hsU))
    have hne_ev := hcont.eventually_ne (sub_ne_zero.mpr hsne)
    filter_upwards [hU.mem_nhds hsU, hne_ev] with u huU hune
    exact ⟨huU, sub_ne_zero.mp hune⟩
  intro s hs
  by_contra hne
  have hcov : U ⊆ (U ∩ {u | h₁ u = h₂ u}) ∪ (U ∩ {u | h₁ u ≠ h₂ u}) :=
    fun u hu => by by_cases h : h₁ u = h₂ u <;> simp [hu, h]
  obtain ⟨u, _, ⟨_, heq⟩, ⟨_, hune⟩⟩ :=
    hUc _ _ hopen_eq hopen_ne hcov ⟨s₀, hs₀, hs₀, heq₀⟩ ⟨s, hs, hs, hne⟩
  exact hune heq

/-- Elementary exponential lipshitz bound: for `‖w‖ ≤ 1 / 2`, `‖Complex.exp w - 1‖ ≤ 2 * ‖w‖`. -/
private lemma norm_exp_sub_one_le_two_mul {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * w)) (Complex.exp ((t : ℂ) * w) * w) t := fun t _ => by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    simpa [Function.comp_def, mul_comm] using h1.cexp
  have hcont : Continuous (fun t : ℝ => Complex.exp ((t : ℂ) * w) * w) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hftc
  rw [← hftc]
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖Complex.exp ((t : ℂ) * w) * w‖ ≤ 2 * ‖w‖ := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * w).re ≤ 1 / 2 := by
      calc ((t : ℂ) * w).re ≤ ‖(t : ℂ) * w‖ := Complex.re_le_norm _
        _ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        _ ≤ 1 * (1 / 2) := mul_le_mul ht.2 hw (norm_nonneg w) zero_le_one
        _ = 1 / 2 := one_mul _
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hre).trans hexp_half) (norm_nonneg w)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

/-- **Proposition 4.4 Core (Universal Logarithmic Tract `Ψ : ℍ → Ω`):**
    Under `HasNoHoles Ω` and `HasTwicePuncturedDiscLifting Ω F A`, with radial escape
    `‖f(t A)‖ → ∞` as `t ↑ 1`, there exists a holomorphic map `Ψ` on `{Re s > 0} ∪ ball 0 (1/2)`
    such that `Ψ` maps `ℍ = {Re s > 0}` **injectively** into `Ω`, `F (Ψ s) = A (1 - exp (-s))`
    on `ℍ`, `Ψ x = f ((1 - exp (-x)) A)` for `x > 0`, `Ψ 0 = 0`, and `‖deriv Ψ 0‖ = 1`! -/
theorem logarithmic_tract_of_disc_lifting
    {Ω : Set ℂ} (hΩ : HasNoHoles Ω) (h0Ω : (0 : ℂ) ∈ Ω)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) (hF0 : F 0 = 0) (hdF0 : deriv F 0 = 1)
    {A : ℂ} (hA : ‖A‖ = 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hfinj : InjOn f (Metric.ball 0 1))
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 1)
    (hf_maps : MapsTo f (Metric.ball 0 1) Ω) (hf_inv : ∀ w ∈ Metric.ball (0 : ℂ) 1, F (f w) = w)
    (hescape : Tendsto (fun t : ℝ => ‖f ((t : ℂ) * A)‖) (𝓝[<] 1) atTop)
    (hlift : HasTwicePuncturedDiscLifting Ω F A) :
    ∃ Ψ : ℂ → ℂ,
      DifferentiableOn ℂ Ψ ({s : ℂ | 0 < s.re} ∪ Metric.ball (0 : ℂ) (1 / 2)) ∧
      MapsTo Ψ {s : ℂ | 0 < s.re} Ω ∧
      InjOn Ψ {s : ℂ | 0 < s.re} ∧
      (∀ s : ℂ, 0 < s.re → F (Ψ s) = A * (1 - Complex.exp (-s))) ∧
      (∀ x : ℝ, 0 < x → Ψ (x : ℂ) = f (((1 - Real.exp (-x) : ℝ) : ℂ) * A)) ∧
      Ψ 0 = 0 ∧ ‖deriv Ψ 0‖ = 1 := by
  let Φ : ℂ → ℂ := fun s => A * (1 - Complex.exp (-s))
  let ℍ : Set ℂ := {s : ℂ | 0 < s.re}
  have hℍ_open : IsOpen ℍ := isOpen_lt continuous_const Complex.continuous_re
  have hℍ_conv : Convex ℝ ℍ := fun s₁ hs₁ s₂ hs₂ a b ha hb hab => by
    change 0 < (a • s₁ + b • s₂).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    change 0 < s₁.re at hs₁; change 0 < s₂.re at hs₂
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hΦ_diff : Differentiable ℂ Φ :=
    (differentiable_const A).mul ((differentiable_const 1).sub (Complex.differentiable_exp.comp differentiable_neg))
  have hΦ_nz : ∀ s ∈ ℍ, Φ s ≠ 0 ∧ Φ s ≠ A := by
    intro s hs
    have hexp_lt1 : ‖Complex.exp (-s)‖ < 1 := by
      rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
    have hA_ne : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; exact one_ne_zero)
    constructor
    · intro h0
      have h1 : 1 - Complex.exp (-s) = 0 := (mul_eq_zero.mp h0).resolve_left hA_ne
      have : Complex.exp (-s) = 1 := (sub_eq_zero.mp h1).symm
      rw [this, norm_one] at hexp_lt1; exact lt_irrefl 1 hexp_lt1
    · intro hEq
      have h1 : A * Complex.exp (-s) = 0 := by linear_combination -hEq
      exact Complex.exp_ne_zero (-s) ((mul_eq_zero.mp h1).resolve_left hA_ne)
  -- For any `x > 0`, define uniform step radius `δ x > 0` on the vertical line `Re s = x`.
  let rx : ℝ → ℝ := fun x => min (Real.exp (-x)) (1 - Real.exp (-x))
  have hrx_pos : ∀ x : ℝ, 0 < x → 0 < rx x := fun x hx =>
    lt_min (Real.exp_pos _) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)))
  let δx : ℝ → ℝ := fun x => min (x / 2) (min (1 / 2) (rx x / (4 * Real.exp (-x))))
  have hδx_pos : ∀ x : ℝ, 0 < x → 0 < δx x := fun x hx =>
    lt_min (half_pos hx) (lt_min (by norm_num) (div_pos (hrx_pos x hx) (by positivity)))
  -- Key step lemma: for `s₁` with `s₁.re = x > 0`, `Φ` maps `ball s₁ (δx x)` into `ball (Φ s₁) (min ‖Φ s₁‖ ‖Φ s₁ - A‖)`!
  have hΦ_ball : ∀ {x : ℝ} (hx : 0 < x) {s₁ : ℂ} (hs₁ : s₁.re = x),
      MapsTo Φ (Metric.ball s₁ (δx x)) (Metric.ball (Φ s₁) (min ‖Φ s₁‖ ‖Φ s₁ - A‖)) := by
    intro x hx s₁ hs₁ u hu
    have hdu : ‖u - s₁‖ < δx x := by simpa [mem_ball, dist_eq_norm] using hu
    have hdu_half : ‖-(u - s₁)‖ ≤ 1 / 2 := by
      rw [norm_neg]; exact (hdu.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hdiff : Φ u - Φ s₁ = A * Complex.exp (-s₁) * (1 - Complex.exp (-(u - s₁))) := by
      dsimp [Φ]
      have : -u = -s₁ + -(u - s₁) := by ring
      rw [this, Complex.exp_add]; ring
    have hnorm_diff : ‖Φ u - Φ s₁‖ ≤ Real.exp (-x) * (2 * ‖u - s₁‖) := by
      rw [hdiff, norm_mul, norm_mul, hA, one_mul, Complex.norm_exp, Complex.neg_re, hs₁, norm_sub_rev]
      have h1 := norm_exp_sub_one_le_two_mul hdu_half
      rw [norm_neg] at h1
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hlt_rx : ‖Φ u - Φ s₁‖ < rx x := by
      have h1 : ‖u - s₁‖ < rx x / (4 * Real.exp (-x)) :=
        hdu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : Real.exp (-x) * (2 * ‖u - s₁‖) < rx x / 2 := by
        have h3 := (lt_div_iff₀ (by positivity : 0 < 4 * Real.exp (-x))).mp h1
        linarith
      linarith [hrx_pos x hx]
    have hrx_le : rx x ≤ min ‖Φ s₁‖ ‖Φ s₁ - A‖ := by
      refine le_min ?_ ?_
      · refine (min_le_right _ _).trans ?_
        dsimp [Φ]; rw [norm_mul, hA, one_mul]
        have htri := norm_sub_norm_le (1 : ℂ) (Complex.exp (-s₁))
        rw [norm_one, Complex.norm_exp, Complex.neg_re, hs₁] at htri
        exact htri
      · refine (min_le_left _ _).trans ?_
        have hsub : Φ s₁ - A = -A * Complex.exp (-s₁) := by dsimp [Φ]; ring
        rw [hsub, norm_mul, norm_neg, hA, one_mul, Complex.norm_exp, Complex.neg_re, hs₁]
    rw [mem_ball, dist_eq_norm]
    exact lt_of_lt_of_le hlt_rx hrx_le
  -- Symmetric open rectangles `R x Y := {s | |s.re - x| < δx x / 2 ∧ |s.im| < Y}`!
  let Rect : ℝ → ℝ → Set ℂ := fun x Y => {s : ℂ | |s.re - x| < δx x / 2 ∧ |s.im| < Y}
  have hRect_open : ∀ x Y, IsOpen (Rect x Y) := fun x Y =>
    (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hRect_conv : ∀ x Y, Convex ℝ (Rect x Y) := fun x Y => by
    intro s₁ hs₁ s₂ hs₂ a b ha hb hab
    refine ⟨?_, ?_⟩
    · have h1 : (a • s₁ + b • s₂).re - x = a * (s₁.re - x) + b * (s₂.re - x) := by
        simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        linear_combination x * hab
      rw [h1]
      calc |a * (s₁.re - x) + b * (s₂.re - x)|
          ≤ |a * (s₁.re - x)| + |b * (s₂.re - x)| := abs_add_le _ _
        _ = a * |s₁.re - x| + b * |s₂.re - x| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * (δx x / 2) + b * (δx x / 2) := by
            by_cases ha0 : a = 0
            · rw [ha0, zero_add] at hab; rw [ha0, hab]; simp [hs₂.1]
            · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              have hlt1 : a * |s₁.re - x| < a * (δx x / 2) := mul_lt_mul_of_pos_left hs₁.1 ha_pos
              have hle2 : b * |s₂.re - x| ≤ b * (δx x / 2) := mul_le_mul_of_nonneg_left hs₂.1.le hb
              linarith
        _ = δx x / 2 := by linear_combination (δx x / 2) * hab
    · have h1 : (a • s₁ + b • s₂).im = a * s₁.im + b * s₂.im := by
        simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero]
      rw [h1]
      calc |a * s₁.im + b * s₂.im|
          ≤ |a * s₁.im| + |b * s₂.im| := abs_add_le _ _
        _ = a * |s₁.im| + b * |s₂.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ < a * Y + b * Y := by
            by_cases ha0 : a = 0
            · rw [ha0, zero_add] at hab; rw [ha0, hab]; simp [hs₂.2]
            · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
              have hlt1 : a * |s₁.im| < a * Y := mul_lt_mul_of_pos_left hs₁.2 ha_pos
              have hle2 : b * |s₂.im| ≤ b * Y := mul_le_mul_of_nonneg_left hs₂.2.le hb
              linarith
        _ = Y := by linear_combination Y * hab
  have hRect_sub_ℍ : ∀ {x : ℝ} (hx : 0 < x) (Y : ℝ), Rect x Y ⊆ ℍ := fun {x} hx Y s hs => by
    have h1 : |s.re - x| < x / 4 := lt_of_lt_of_le hs.1 (by linarith [min_le_left (x / 2) (min (1 / 2) (rx x / (4 * Real.exp (-x))))])
    have h2 := (abs_lt.mp h1).1
    change 0 < s.re; linarith
  -- Construct a holomorphic lift on `Rect x ((n + 1) * (δx x / 4))` for every `x > 0` and `n : ℕ` by induction on `n`!
  have hRect_lift : ∀ {x : ℝ} (hx : 0 < x) (n : ℕ),
      ∃ g : ℂ → ℂ,
        DifferentiableOn ℂ g (Rect x (((n + 1 : ℕ) : ℝ) * (δx x / 4))) ∧
        MapsTo g (Rect x (((n + 1 : ℕ) : ℝ) * (δx x / 4))) Ω ∧
        (∀ s ∈ Rect x (((n + 1 : ℕ) : ℝ) * (δx x / 4)), F (g s) = Φ s) ∧
        g (x : ℂ) = f (((1 - Real.exp (-x) : ℝ) : ℂ) * A) := by
    intro x hx n
    have hδ : 0 < δx x := hδx_pos x hx
    induction n with
    | zero =>
      -- `Rect x (δx x / 4) ⊆ ball (x : ℂ) (δx x)`, so a single `hlift` call works!
      have hx_mem : (((1 - Real.exp (-x) : ℝ) : ℂ) * A) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, hA, mul_one,
          Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
        linarith [Real.exp_pos (-x)]
      set y₀ : ℂ := f (((1 - Real.exp (-x) : ℝ) : ℂ) * A)
      have hy₀Ω : y₀ ∈ Ω := hf_maps hx_mem
      have hFy₀ : F y₀ = Φ (x : ℂ) := by
        rw [hf_inv _ hx_mem]; dsimp [Φ]; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; ring
      have hFy₀_nz : F y₀ ≠ 0 ∧ F y₀ ≠ A := hFy₀.symm ▸ hΦ_nz (x : ℂ) (by simpa [ℍ] using hx)
      obtain ⟨h, hh_diff, hh_maps, hhy₀, hhF⟩ := hlift y₀ hy₀Ω hFy₀_nz.1 hFy₀_nz.2
      have hsub_ball : Rect x (((0 + 1 : ℕ) : ℝ) * (δx x / 4)) ⊆ Metric.ball (x : ℂ) (δx x) := by
        intro s hs
        rw [mem_ball, dist_eq_norm]
        have hre : |s.re - x| < δx x / 2 := hs.1
        have him : |s.im| < δx x / 4 := by simpa using hs.2
        have hsq : ‖s - (x : ℂ)‖ ^ 2 < (δx x) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
          have h1 : (s.re - x) * (s.re - x) = |s.re - x| ^ 2 := by rw [sq_abs]; ring
          have h2 : s.im * s.im = |s.im| ^ 2 := by rw [sq_abs]; ring
          rw [h1, h2]
          nlinarith [abs_nonneg (s.re - x), abs_nonneg s.im]
        nlinarith [norm_nonneg (s - (x : ℂ))]
      refine ⟨h ∘ Φ, ?_, ?_, ?_, ?_⟩
      · exact hh_diff.comp hΦ_diff.differentiableOn
          (fun s hs => hFy₀.symm ▸ hΦ_ball hx (by simp) (hsub_ball hs))
      · exact fun s hs => hh_maps (hFy₀.symm ▸ hΦ_ball hx (by simp) (hsub_ball hs))
      · exact fun s hs => hhF _ (hFy₀.symm ▸ hΦ_ball hx (by simp) (hsub_ball hs))
      · change h (Φ (x : ℂ)) = y₀; rw [← hFy₀, hhy₀]
    | succ k ih =>
      rcases ih with ⟨g, hg_diff, hg_maps, hgF, hgx⟩
      let Yk : ℝ := ((k + 1 : ℕ) : ℝ) * (δx x / 4)
      let Yk1 : ℝ := ((k + 2 : ℕ) : ℝ) * (δx x / 4)
      -- Extend upward from `s_top := x + i * (Yk - δx x / 8)` and downward from `s_bot := x - i * (Yk - δx x / 8)`!
      let s_top : ℂ := ⟨x, Yk - δx x / 8⟩
      let s_bot : ℂ := ⟨x, -(Yk - δx x / 8)⟩
      have hYk_ge : δx x / 4 ≤ Yk := by
        dsimp [Yk]
        have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
      have hstop_mem : s_top ∈ Rect x Yk := by
        refine ⟨by simp [s_top, hδ], ?_⟩
        dsimp [s_top]
        rw [abs_of_pos (by linarith)]
        linarith
      have hsbot_mem : s_bot ∈ Rect x Yk := by
        refine ⟨by simp [s_bot, hδ], ?_⟩
        dsimp [s_bot]
        rw [abs_neg, abs_of_pos (by linarith)]
        linarith
      have htop_nz := hΦ_nz s_top (hRect_sub_ℍ hx Yk hstop_mem)
      have hbot_nz := hΦ_nz s_bot (hRect_sub_ℍ hx Yk hsbot_mem)
      obtain ⟨h_top, hht_diff, hht_maps, hht_at, hht_F⟩ :=
        hlift (g s_top) (hg_maps hstop_mem) (by rw [hgF s_top hstop_mem]; exact htop_nz.1)
          (by rw [hgF s_top hstop_mem]; exact htop_nz.2)
      obtain ⟨h_bot, hhb_diff, hhb_maps, hhb_at, hhb_F⟩ :=
        hlift (g s_bot) (hg_maps hsbot_mem) (by rw [hgF s_bot hsbot_mem]; exact hbot_nz.1)
          (by rw [hgF s_bot hsbot_mem]; exact hbot_nz.2)
      let g_top : ℂ → ℂ := h_top ∘ Φ
      let g_bot : ℂ → ℂ := h_bot ∘ Φ
      -- Both `g_top` and `g_bot` agree with `g` on the convex intersections `Rect x Yk ∩ ball s_top (δx x)` and `Rect x Yk ∩ ball s_bot (δx x)`!
      have hg_top_diff : DifferentiableOn ℂ g_top (Metric.ball s_top (δx x)) :=
        hht_diff.comp hΦ_diff.differentiableOn (fun s hs => by
          rw [hgF s_top hstop_mem]; exact hΦ_ball hx rfl hs)
      have hg_top_maps : MapsTo g_top (Metric.ball s_top (δx x)) Ω := fun s hs =>
        hht_maps (by rw [hgF s_top hstop_mem]; exact hΦ_ball hx rfl hs)
      have hg_top_F : ∀ s ∈ Metric.ball s_top (δx x), F (g_top s) = Φ s := fun s hs =>
        hht_F _ (by rw [hgF s_top hstop_mem]; exact hΦ_ball hx rfl hs)
      have hg_top_eq : Set.EqOn g_top g (Rect x Yk ∩ Metric.ball s_top (δx x)) :=
        eqOn_lift_of_eq hΩ.1 hF hlift
          ((hRect_open x Yk).inter isOpen_ball)
          ((hRect_conv x Yk).inter (convex_ball s_top (δx x))).isPreconnected
          (hg_top_diff.continuousOn.mono inter_subset_right)
          (hg_diff.continuousOn.mono inter_subset_left)
          (hg_top_maps.mono_left inter_subset_right) (hg_maps.mono_left inter_subset_left)
          (fun s hs => hg_top_F s hs.2) (fun s hs => hgF s hs.1)
          (fun s hs => hΦ_nz s (hRect_sub_ℍ hx Yk hs.1))
          ⟨hstop_mem, mem_ball_self hδ⟩ (by dsimp [g_top]; rw [← hgF s_top hstop_mem, hht_at])
      have hg_bot_diff : DifferentiableOn ℂ g_bot (Metric.ball s_bot (δx x)) :=
        hhb_diff.comp hΦ_diff.differentiableOn (fun s hs => by
          rw [hgF s_bot hsbot_mem]; exact hΦ_ball hx rfl hs)
      have hg_bot_maps : MapsTo g_bot (Metric.ball s_bot (δx x)) Ω := fun s hs =>
        hhb_maps (by rw [hgF s_bot hsbot_mem]; exact hΦ_ball hx rfl hs)
      have hg_bot_F : ∀ s ∈ Metric.ball s_bot (δx x), F (g_bot s) = Φ s := fun s hs =>
        hhb_F _ (by rw [hgF s_bot hsbot_mem]; exact hΦ_ball hx rfl hs)
      have hg_bot_eq : Set.EqOn g_bot g (Rect x Yk ∩ Metric.ball s_bot (δx x)) :=
        eqOn_lift_of_eq hΩ.1 hF hlift
          ((hRect_open x Yk).inter isOpen_ball)
          ((hRect_conv x Yk).inter (convex_ball s_bot (δx x))).isPreconnected
          (hg_bot_diff.continuousOn.mono inter_subset_right)
          (hg_diff.continuousOn.mono inter_subset_left)
          (hg_bot_maps.mono_left inter_subset_right) (hg_maps.mono_left inter_subset_left)
          (fun s hs => hg_bot_F s hs.2) (fun s hs => hgF s hs.1)
          (fun s hs => hΦ_nz s (hRect_sub_ℍ hx Yk hs.1))
          ⟨hsbot_mem, mem_ball_self hδ⟩ (by dsimp [g_bot]; rw [← hgF s_bot hsbot_mem, hhb_at])
      -- Cover `Rect x Yk1` by three open pieces: `Rect x Yk`, `Rect x Yk1 ∩ {s.im > Yk - δx x / 4}`, `Rect x Yk1 ∩ {s.im < -(Yk - δx x / 4)}`!
      have htop_cov : ∀ s ∈ Rect x Yk1, Yk - δx x / 4 < s.im → s ∈ Metric.ball s_top (δx x) := by
        intro s hs him
        rw [mem_ball, dist_eq_norm]
        have hre : |s.re - x| < δx x / 2 := hs.1
        have hYk1_eq : Yk1 = Yk + δx x / 4 := by dsimp [Yk, Yk1]; push_cast; ring
        have him_lt : s.im < Yk + δx x / 4 := hYk1_eq ▸ (abs_lt.mp hs.2).2
        have him_diff : |s.im - (Yk - δx x / 8)| < 3 * δx x / 8 := by
          rw [abs_lt]; constructor <;> linarith
        have hsq : ‖s - s_top‖ ^ 2 < (δx x) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, s_top]
          have h1 : (s.re - x) * (s.re - x) = |s.re - x| ^ 2 := by rw [sq_abs]; ring
          have h2 : (s.im - (Yk - δx x / 8)) * (s.im - (Yk - δx x / 8)) = |s.im - (Yk - δx x / 8)| ^ 2 := by
            rw [sq_abs]; ring
          rw [h1, h2]
          nlinarith [abs_nonneg (s.re - x), abs_nonneg (s.im - (Yk - δx x / 8))]
        nlinarith [norm_nonneg (s - s_top)]
      have hbot_cov : ∀ s ∈ Rect x Yk1, s.im < -(Yk - δx x / 4) → s ∈ Metric.ball s_bot (δx x) := by
        intro s hs him
        rw [mem_ball, dist_eq_norm]
        have hre : |s.re - x| < δx x / 2 := hs.1
        have hYk1_eq : Yk1 = Yk + δx x / 4 := by dsimp [Yk, Yk1]; push_cast; ring
        have him_gt : -(Yk + δx x / 4) < s.im := hYk1_eq ▸ (abs_lt.mp hs.2).1
        have him_diff : |s.im - (-(Yk - δx x / 8))| < 3 * δx x / 8 := by
          rw [abs_lt]; constructor <;> linarith
        have hsq : ‖s - s_bot‖ ^ 2 < (δx x) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, s_bot]
          have h1 : (s.re - x) * (s.re - x) = |s.re - x| ^ 2 := by rw [sq_abs]; ring
          have h2 : (s.im - -(Yk - δx x / 8)) * (s.im - -(Yk - δx x / 8)) = |s.im - -(Yk - δx x / 8)| ^ 2 := by
            rw [sq_abs]; ring
          rw [h1, h2]
          nlinarith [abs_nonneg (s.re - x), abs_nonneg (s.im - -(Yk - δx x / 8))]
        nlinarith [norm_nonneg (s - s_bot)]
      -- Glue cleanly on `Rect x Yk1`!
      let g' : ℂ → ℂ := fun s =>
        if s.im ≥ Yk then g_top s else if s.im ≤ -Yk then g_bot s else g s
      have hg'_eq_mid : ∀ s ∈ Rect x Yk, g' s = g s := fun s hs => by
        have habs := abs_lt.mp hs.2
        dsimp [g']; rw [if_neg (by linarith), if_neg (by linarith)]
      have hg'_eq_top : ∀ s ∈ Rect x Yk1, Yk - δx x / 4 < s.im → g' s = g_top s := fun s hs him => by
        dsimp [g']
        split_ifs with h1 h2
        · rfl
        · exfalso; linarith
        · have hsYk : s ∈ Rect x Yk := ⟨hs.1, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          exact (hg_top_eq ⟨hsYk, htop_cov s hs him⟩).symm
      have hg'_eq_bot : ∀ s ∈ Rect x Yk1, s.im < -(Yk - δx x / 4) → g' s = g_bot s := fun s hs him => by
        dsimp [g']
        split_ifs with h1 h2
        · exfalso; linarith
        · rfl
        · have hsYk : s ∈ Rect x Yk := ⟨hs.1, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          exact (hg_bot_eq ⟨hsYk, hbot_cov s hs him⟩).symm
      refine ⟨g', ?_, ?_, ?_, ?_⟩
      · intro s hs
        by_cases h1 : |s.im| < Yk
        · have hsYk : s ∈ Rect x Yk := ⟨hs.1, h1⟩
          have hev : g' =ᶠ[𝓝 s] g := Filter.eventually_of_mem ((hRect_open x Yk).mem_nhds hsYk) hg'_eq_mid
          exact ((hg_diff.differentiableAt ((hRect_open x Yk).mem_nhds hsYk)).congr_of_eventuallyEq hev).differentiableWithinAt
        · by_cases h2 : 0 ≤ s.im
          · have him : Yk - δx x / 4 < s.im := by
              rw [abs_of_nonneg h2] at h1; linarith
            have hopen_t : IsOpen (Rect x Yk1 ∩ {u : ℂ | Yk - δx x / 4 < u.im}) :=
              (hRect_open x Yk1).inter (isOpen_lt continuous_const Complex.continuous_im)
            have hev : g' =ᶠ[𝓝 s] g_top :=
              Filter.eventually_of_mem (hopen_t.mem_nhds ⟨hs, him⟩) (fun u hu => hg'_eq_top u hu.1 hu.2)
            exact ((hg_top_diff.differentiableAt (isOpen_ball.mem_nhds (htop_cov s hs him))).congr_of_eventuallyEq hev).differentiableWithinAt
          · have him : s.im < -(Yk - δx x / 4) := by
              rw [abs_of_neg (lt_of_not_ge h2)] at h1; linarith
            have hopen_b : IsOpen (Rect x Yk1 ∩ {u : ℂ | u.im < -(Yk - δx x / 4)}) :=
              (hRect_open x Yk1).inter (isOpen_lt Complex.continuous_im continuous_const)
            have hev : g' =ᶠ[𝓝 s] g_bot :=
              Filter.eventually_of_mem (hopen_b.mem_nhds ⟨hs, him⟩) (fun u hu => hg'_eq_bot u hu.1 hu.2)
            exact ((hg_bot_diff.differentiableAt (isOpen_ball.mem_nhds (hbot_cov s hs him))).congr_of_eventuallyEq hev).differentiableWithinAt
      · intro s hs
        dsimp [g']
        split_ifs with h1 h2
        · exact hg_top_maps (htop_cov s hs (by linarith))
        · exact hg_bot_maps (hbot_cov s hs (by linarith))
        · push_neg at h1 h2; exact hg_maps ⟨hs.1, abs_lt.mpr ⟨h2, h1⟩⟩
      · intro s hs
        dsimp [g']
        split_ifs with h1 h2
        · exact hg_top_F s (htop_cov s hs (by linarith))
        · exact hg_bot_F s (hbot_cov s hs (by linarith))
        · push_neg at h1 h2; exact hgF s ⟨hs.1, abs_lt.mpr ⟨h2, h1⟩⟩
      · have hx_mem : (x : ℂ) ∈ Rect x Yk := ⟨by simp [hδ], by simp; linarith⟩
        rw [hg'_eq_mid (x : ℂ) hx_mem, hgx]
  -- For EVERY `x > 0` and `Y > 0`, pick `n` large enough that `Y ≤ (n + 1) * (δx x / 4)`, giving a canonical lift on `Rect x Y`!
  -- Every pair of overlapping rectangles shares a real point `x₃ > 0`, where BOTH agree with `f (Φ x₃)`!
  have hRect_real : ∀ {x : ℝ} (hx : 0 < x) {Y : ℝ} (hY : 0 < Y) {g : ℂ → ℂ},
      DifferentiableOn ℂ g (Rect x Y) → MapsTo g (Rect x Y) Ω →
      (∀ s ∈ Rect x Y, F (g s) = Φ s) →
      g (x : ℂ) = f (((1 - Real.exp (-x) : ℝ) : ℂ) * A) →
      ∀ t : ℝ, (t : ℂ) ∈ Rect x Y → g (t : ℂ) = f (((1 - Real.exp (-t) : ℝ) : ℂ) * A) := by
    intro x hx Y hY g hg_diff hg_maps hgF hgx t ht
    -- On `U_real := Rect x Y ∩ {s | ‖Φ s‖ < 1}` (connected component of `x` contains the real segment `[min x t, max x t]`!),
    -- `f ∘ Φ` is a lift agreeing with `g` at `x`!
    let U0 : Set ℂ := connectedComponentIn (Rect x Y ∩ {s : ℂ | ‖Φ s‖ < 1}) (x : ℂ)
    have hopen_int : IsOpen (Rect x Y ∩ {s : ℂ | ‖Φ s‖ < 1}) :=
      (hRect_open x Y).inter (isOpen_lt (continuous_norm.comp hΦ_diff.continuous) continuous_const)
    have hΦ_real_lt1 : ∀ r : ℝ, 0 < r → ‖Φ (r : ℂ)‖ < 1 := fun r hr => by
      dsimp [Φ]; rw [norm_mul, hA, one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))]
      linarith [Real.exp_pos (-r)]
    have hx_in : (x : ℂ) ∈ Rect x Y ∩ {s : ℂ | ‖Φ s‖ < 1} :=
      ⟨⟨by simp [hδx_pos x hx], by simp [hY]⟩, hΦ_real_lt1 x hx⟩
    have hseg_sub : (fun r : ℝ => (r : ℂ)) '' Set.uIcc x t ⊆ Rect x Y ∩ {s : ℂ | ‖Φ s‖ < 1} := by
      rintro _ ⟨r, hr, rfl⟩
      have hr_rect : (r : ℂ) ∈ Rect x Y := by
        have hconv := hRect_conv x Y
        -- Any real `r` between `x` and `t` lies in the convex set `Rect x Y`!
        rcases le_total x t with hxt | htx
        · rw [Set.uIcc_of_le hxt] at hr
          have hxR : (x : ℂ) ∈ Rect x Y := hx_in.1
          have hre_le : |r - x| ≤ |t - x| := by
            rw [abs_of_nonneg (by linarith [hr.1]), abs_of_nonneg (by linarith)]; linarith [hr.2]
          exact ⟨lt_of_le_of_lt (by simpa using hre_le) ht.1, by simp [hY]⟩
        · rw [Set.uIcc_of_ge htx] at hr
          have hre_le : |r - x| ≤ |t - x| := by
            rw [abs_of_nonpos (by linarith [hr.2]), abs_of_nonpos (by linarith)]; linarith [hr.1]
          exact ⟨lt_of_le_of_lt (by simpa using hre_le) ht.1, by simp [hY]⟩
      exact ⟨hr_rect, hΦ_real_lt1 r (hRect_sub_ℍ hx Y hr_rect)⟩
    have ht_in_U0 : (t : ℂ) ∈ U0 := by
      have hconn_seg : IsPreconnected ((fun r : ℝ => (r : ℂ)) '' Set.uIcc x t) :=
        isPreconnected_uIcc.image _ Complex.continuous_ofReal.continuousOn
      exact hconn_seg.subset_connectedComponentIn ⟨x, left_mem_uIcc, rfl⟩ hseg_sub ⟨t, right_mem_uIcc, rfl⟩
    have hU0_sub : U0 ⊆ Rect x Y ∩ {s : ℂ | ‖Φ s‖ < 1} := connectedComponentIn_subset _ _
    have heq := eqOn_lift_of_eq hΩ.1 hF hlift hopen_int.connectedComponentIn isPreconnected_connectedComponentIn
      (hg_diff.continuousOn.mono (hU0_sub.trans inter_subset_left))
      ((hf.comp hΦ_diff.differentiableOn (fun s hs => mem_ball_zero_iff.mpr (hU0_sub hs).2)).continuousOn)
      (hg_maps.mono_left (hU0_sub.trans inter_subset_left))
      (fun s hs => hf_maps (mem_ball_zero_iff.mpr (hU0_sub hs).2))
      (fun s hs => hgF s (hU0_sub hs).1)
      (fun s hs => hf_inv _ (mem_ball_zero_iff.mpr (hU0_sub hs).2))
      (fun s hs => hΦ_nz s (hRect_sub_ℍ hx Y (hU0_sub hs).1))
      (mem_connectedComponentIn hx_in)
      (by
        rw [hgx]; dsimp [Φ]; congr 1
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; ring)
    have hval := heq ht_in_U0
    rw [hval]; dsimp [Φ]; congr 1
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; ring
  -- Define `Ψ` globally on `ℍ ∪ ball 0 (1/2)`: on `ℍ` use the canonical rectangle lift, on `ball 0 (1/2)` use `f ∘ Φ`!
  have hΦ_half_ball : MapsTo Φ (Metric.ball (0 : ℂ) (1 / 2)) (Metric.ball (0 : ℂ) 1) := fun s hs => by
    rw [mem_ball_zero_iff] at hs ⊢
    dsimp [Φ]; rw [norm_mul, hA, one_mul, norm_sub_rev]
    have h1 := norm_exp_sub_one_le_two_mul (w := -s) (by rw [norm_neg]; exact hs.le)
    rw [norm_neg] at h1
    linarith
  have hrect_for : ∀ s ∈ ℍ, ∃ n : ℕ, s ∈ Rect s.re (((n + 1 : ℕ) : ℝ) * (δx s.re / 4)) := fun s hs => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|s.im| / (δx s.re / 4))
    refine ⟨n, ⟨by simp [hδx_pos s.re hs], ?_⟩⟩
    have h1 : |s.im| < (n : ℝ) * (δx s.re / 4) := (div_lt_iff₀ (div_pos (hδx_pos s.re hs) (by norm_num))).mp hn
    have h2 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith [hδx_pos s.re hs]
  let Ψ : ℂ → ℂ := fun s =>
    if hs : s ∈ ℍ then (hRect_lift hs (hrect_for s hs).choose).choose s else f (Φ s)
  -- Show `Ψ` agrees with EVERY rectangle lift `g` on `Rect x Y`!
  have hΨ_eq_rect : ∀ {x : ℝ} (hx : 0 < x) {Y : ℝ} (hY : 0 < Y) {g : ℂ → ℂ},
      DifferentiableOn ℂ g (Rect x Y) → MapsTo g (Rect x Y) Ω →
      (∀ s ∈ Rect x Y, F (g s) = Φ s) →
      g (x : ℂ) = f (((1 - Real.exp (-x) : ℝ) : ℂ) * A) →
      ∀ s ∈ Rect x Y, Ψ s = g s := by
    intro x hx Y hY g hg_diff hg_maps hgF hgx s hs
    have hsℍ : s ∈ ℍ := hRect_sub_ℍ hx Y hs
    simp only [Ψ, hsℍ, ↓reduceDIte]
    let n := (hrect_for s hsℍ).choose
    have hs_rect2 : s ∈ Rect s.re (((n + 1 : ℕ) : ℝ) * (δx s.re / 4)) := (hrect_for s hsℍ).choose_spec
    let g₂ := (hRect_lift hsℍ n).choose
    have hg₂ := (hRect_lift hsℍ n).choose_spec
    -- The intersection `Rect x Y ∩ Rect s.re Y₂` is convex, open, contains `s`, AND contains `(s.re : ℂ)`!
    let Y₂ : ℝ := ((n + 1 : ℕ) : ℝ) * (δx s.re / 4)
    have hY₂_pos : 0 < Y₂ := by dsimp [Y₂]; have := hδx_pos s.re hsℍ; positivity
    have hsre_in1 : (s.re : ℂ) ∈ Rect x Y := ⟨by simpa using hs.1, by simp [hY]⟩
    have hsre_in2 : (s.re : ℂ) ∈ Rect s.re Y₂ := ⟨by simp [hδx_pos s.re hsℍ], by simp [hY₂_pos]⟩
    have heq_at_sre : g₂ (s.re : ℂ) = g (s.re : ℂ) := by
      dsimp [g₂]
      rw [hg₂.2.2.2, hRect_real hx hY hg_diff hg_maps hgF hgx s.re hsre_in1]
    have heq_inter := eqOn_lift_of_eq hΩ.1 hF hlift
      ((hRect_open x Y).inter (hRect_open s.re Y₂))
      ((hRect_conv x Y).inter (hRect_conv s.re Y₂)).isPreconnected
      (hg₂.1.continuousOn.mono inter_subset_right) (hg_diff.continuousOn.mono inter_subset_left)
      (hg₂.2.1.mono_left inter_subset_right) (hg_maps.mono_left inter_subset_left)
      (fun u hu => hg₂.2.2.1 u hu.2) (fun u hu => hgF u hu.1)
      (fun u hu => hΦ_nz u (hRect_sub_ℍ hx Y hu.1))
      ⟨hsre_in1, hsre_in2⟩ heq_at_sre
    exact heq_inter ⟨hs, hs_rect2⟩
  -- Agreement of `Ψ` with `f ∘ Φ` on `ball 0 (1/2)`!
  have hΨ_on_half : ∀ s ∈ Metric.ball (0 : ℂ) (1 / 2), Ψ s = f (Φ s) := by
    intro s hs
    by_cases hsℍ : s ∈ ℍ
    · -- On `U := ball 0 (1/2) ∩ ℍ` (convex!), both `Ψ` and `f ∘ Φ` are lifts agreeing at `1/4`!
      have hΨ_diff_ℍ : DifferentiableOn ℂ Ψ ℍ := by
        intro u hu
        obtain ⟨n, hn⟩ := hrect_for u hu
        obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hRect_lift hu n
        have hY_pos : 0 < ((n + 1 : ℕ) : ℝ) * (δx u.re / 4) := by have := hδx_pos u.re hu; positivity
        have hev : Ψ =ᶠ[𝓝 u] g :=
          Filter.eventually_of_mem ((hRect_open u.re _).mem_nhds hn) (hΨ_eq_rect hu hY_pos hg1 hg2 hg3 hg4)
        exact ((hg1.differentiableAt ((hRect_open u.re _).mem_nhds hn)).congr_of_eventuallyEq hev).differentiableWithinAt
      have hΨ_maps_ℍ : MapsTo Ψ ℍ Ω := fun u hu => by
        obtain ⟨n, hn⟩ := hrect_for u hu
        obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hRect_lift hu n
        have hY_pos : 0 < ((n + 1 : ℕ) : ℝ) * (δx u.re / 4) := by have := hδx_pos u.re hu; positivity
        rw [hΨ_eq_rect hu hY_pos hg1 hg2 hg3 hg4 u hn]; exact hg2 hn
      have hΨ_F_ℍ : ∀ u ∈ ℍ, F (Ψ u) = Φ u := fun u hu => by
        obtain ⟨n, hn⟩ := hrect_for u hu
        obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hRect_lift hu n
        have hY_pos : 0 < ((n + 1 : ℕ) : ℝ) * (δx u.re / 4) := by have := hδx_pos u.re hu; positivity
        rw [hΨ_eq_rect hu hY_pos hg1 hg2 hg3 hg4 u hn]; exact hg3 u hn
      have hq_mem : ((1 / 4 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 2) ∩ ℍ :=
        ⟨by simp [mem_ball_zero_iff]; norm_num, by simp [ℍ]⟩
      have hq_eq : Ψ ((1 / 4 : ℝ) : ℂ) = f (Φ ((1 / 4 : ℝ) : ℂ)) := by
        obtain ⟨n, hn⟩ := hrect_for ((1 / 4 : ℝ) : ℂ) hq_mem.2
        obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hRect_lift hq_mem.2 n
        have hY_pos : 0 < ((n + 1 : ℕ) : ℝ) * (δx (1 / 4) / 4) := by
          have := hδx_pos (1 / 4) (by norm_num); positivity
        have h1 := hΨ_eq_rect (x := 1 / 4) (by norm_num) hY_pos hg1 hg2 hg3 hg4 ((1 / 4 : ℝ) : ℂ) (by simpa using hn)
        have hg4' : g ((1 / 4 : ℝ) : ℂ) = f (((1 - Real.exp (-(1 / 4 : ℝ)) : ℝ) : ℂ) * A) := by simpa using hg4
        rw [h1, hg4']; dsimp [Φ]; congr 1
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp]; push_cast; ring
      exact eqOn_lift_of_eq hΩ.1 hF hlift
        (isOpen_ball.inter hℍ_open)
        ((convex_ball (0 : ℂ) (1 / 2)).inter hℍ_conv).isPreconnected
        (hΨ_diff_ℍ.continuousOn.mono inter_subset_right)
        ((hf.comp hΦ_diff.differentiableOn hΦ_half_ball).continuousOn.mono inter_subset_left)
        (hΨ_maps_ℍ.mono_left inter_subset_right)
        (fun u hu => hf_maps (hΦ_half_ball hu.1))
        (fun u hu => hΨ_F_ℍ u hu.2)
        (fun u hu => hf_inv _ (hΦ_half_ball hu.1))
        (fun u hu => hΦ_nz u hu.2)
        hq_mem hq_eq ⟨hs, hsℍ⟩
    · simp [Ψ, hsℍ]
  -- Collect basic properties of `Ψ`!
  have hΨ_diff_ℍ : DifferentiableOn ℂ Ψ ℍ := by
    intro u hu
    obtain ⟨n, hn⟩ := hrect_for u hu
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hRect_lift hu n
    have hY_pos : 0 < ((n + 1 : ℕ) : ℝ) * (δx u.re / 4) := by have := hδx_pos u.re hu; positivity
    have hev : Ψ =ᶠ[𝓝 u] g :=
      Filter.eventually_of_mem ((hRect_open u.re _).mem_nhds hn) (hΨ_eq_rect hu hY_pos hg1 hg2 hg3 hg4)
    exact ((hg1.differentiableAt ((hRect_open u.re _).mem_nhds hn)).congr_of_eventuallyEq hev).differentiableWithinAt
  have hΨ_diff : DifferentiableOn ℂ Ψ (ℍ ∪ Metric.ball (0 : ℂ) (1 / 2)) := by
    intro s hs
    rcases hs with hsℍ | hsB
    · exact (hΨ_diff_ℍ.differentiableAt (hℍ_open.mem_nhds hsℍ)).differentiableWithinAt
    · have hev : Ψ =ᶠ[𝓝 s] fun u => f (Φ u) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hsB) hΨ_on_half
      have hfd := ((hf.comp hΦ_diff.differentiableOn hΦ_half_ball).differentiableAt (isOpen_ball.mem_nhds hsB))
      exact (hfd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hΨ_maps : MapsTo Ψ ℍ Ω := fun u hu => by
    obtain ⟨n, hn⟩ := hrect_for u hu
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hRect_lift hu n
    have hY_pos : 0 < ((n + 1 : ℕ) : ℝ) * (δx u.re / 4) := by have := hδx_pos u.re hu; positivity
    rw [hΨ_eq_rect hu hY_pos hg1 hg2 hg3 hg4 u hn]; exact hg2 hn
  have hΨ_F : ∀ s ∈ ℍ, F (Ψ s) = Φ s := fun u hu => by
    obtain ⟨n, hn⟩ := hrect_for u hu
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hRect_lift hu n
    have hY_pos : 0 < ((n + 1 : ℕ) : ℝ) * (δx u.re / 4) := by have := hδx_pos u.re hu; positivity
    rw [hΨ_eq_rect hu hY_pos hg1 hg2 hg3 hg4 u hn]; exact hg3 u hn
  have hΨ_real : ∀ x : ℝ, 0 < x → Ψ (x : ℂ) = f (((1 - Real.exp (-x) : ℝ) : ℂ) * A) := fun x hx => by
    obtain ⟨n, hn⟩ := hrect_for (x : ℂ) (by simpa [ℍ] using hx)
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hRect_lift (by simpa [ℍ] using hx) n
    have hY_pos : 0 < ((n + 1 : ℕ) : ℝ) * (δx x / 4) := by have := hδx_pos x hx; positivity
    have h1 := hΨ_eq_rect hx hY_pos hg1 hg2 hg3 hg4 (x : ℂ) (by simpa using hn)
    simpa [h1] using hg4
  have hΨ0 : Ψ 0 = 0 := by
    rw [hΨ_on_half 0 (mem_ball_self (by norm_num))]; simp [Φ, hf0]
  have hdΨ0 : ‖deriv Ψ 0‖ = 1 := by
    have hev : Ψ =ᶠ[𝓝 (0 : ℂ)] fun u => f (Φ u) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by norm_num))) hΨ_on_half
    rw [hev.deriv_eq]
    have hΦd : HasDerivAt Φ A 0 := by
      have h1 : HasDerivAt (fun u : ℂ => Complex.exp (-u)) (-1) 0 := by
        simpa [Function.comp_def] using (hasDerivAt_neg (0 : ℂ)).cexp
      have h2 := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub h1).const_mul A
      convert h2 using 1; ring
    have hfd := (hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    rw [hdf0] at hfd
    have hΦ0 : Φ 0 = 0 := by simp [Φ]
    have hcomp := (hΦ0 ▸ hfd).comp (0 : ℂ) hΦd
    change ‖deriv (f ∘ Φ) 0‖ = 1
    rw [hcomp.deriv, one_mul, hA]
  -- **INJECTIVITY OF `Ψ` ON `ℍ`:** rule out any nonzero period `2 π i m` via `T₀`, removable singularity, `HasNoHoles Ω`, and Liouville!
  have hΨ_inj : InjOn Ψ ℍ := by
    intro s₁ hs₁ s₂ hs₂ heq
    by_contra hne
    have hΦ_eq : Φ s₁ = Φ s₂ := by rw [← hΨ_F s₁ hs₁, ← hΨ_F s₂ hs₂, heq]
    have hexp_eq : Complex.exp (-s₁) = Complex.exp (-s₂) := by
      have hA_ne : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; exact one_ne_zero)
      have h1 : 1 - Complex.exp (-s₁) = 1 - Complex.exp (-s₂) := mul_left_cancel₀ hA_ne hΦ_eq
      linear_combination -h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
    have hk_ne : k ≠ 0 := by
      intro hk0; rw [hk0] at hk; simp at hk; exact hne hk
    -- `Ψ` is periodic with period `P_k := 2 π i k` (since `Ψ(s + P_k)` and `Ψ(s)` are lifts of `Φ` agreeing at `s₁` or `s₂`)!
    let m : ℕ := k.natAbs
    have hm_pos : 0 < m := Int.natAbs_pos.mpr hk_ne
    let per : ℂ := ((m : ℂ) * (2 * Real.pi * Complex.I))
    have hper_eq : ∀ s ∈ ℍ, Ψ (s + per) = Ψ s := by
      have hshift_maps : MapsTo (fun s => s + per) ℍ ℍ := fun s hs => by
        change 0 < (s + per).re
        have hre : per.re = 0 := by dsimp [per]; simp
        rw [Complex.add_re, hre, add_zero]; exact hs
      have hΦ_per : ∀ s : ℂ, Φ (s + per) = Φ s := fun s => by
        dsimp [Φ, per]
        have hm_int : ((-(m : ℤ) : ℤ) : ℂ) = -((m : ℂ)) := by push_cast; rfl
        have h1 : -(s + (m : ℂ) * (2 * Real.pi * Complex.I)) = -s + ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [hm_int]; ring
        rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      have hs_agree : ∃ s₀ ∈ ℍ, Ψ (s₀ + per) = Ψ s₀ := by
        rcases Int.natAbs_eq k with hpos | hneg
        · refine ⟨s₁, hs₁, ?_⟩
          have : s₁ + per = s₂ := by
            have hk' : -s₁ = -s₂ + (m : ℂ) * (2 * Real.pi * Complex.I) := by
              have : (k : ℂ) = (m : ℂ) := by
                dsimp only [m]; rw [show (k : ℂ) = ((k.natAbs : ℤ) : ℂ) from congrArg Int.cast hpos, Int.cast_natCast]
              rw [← this]; exact hk
            dsimp [per]; linear_combination -hk'
          rw [this, heq]
        · refine ⟨s₂, hs₂, ?_⟩
          have : s₂ + per = s₁ := by
            have hk' : -s₁ = -s₂ - (m : ℂ) * (2 * Real.pi * Complex.I) := by
              have hkc : (k : ℂ) = -(m : ℂ) := by
                have h1 : (k : ℂ) = -((k.natAbs : ℕ) : ℂ) := by exact_mod_cast hneg
                exact h1
              rw [hkc] at hk; linear_combination hk
            dsimp [per]; linear_combination hk'
          rw [this, heq]
      rcases hs_agree with ⟨s₀, hs₀, hagree⟩
      exact eqOn_lift_of_eq hΩ.1 hF hlift hℍ_open hℍ_conv.isPreconnected
        (hΨ_diff_ℍ.comp (differentiableOn_id.add (differentiableOn_const per)) hshift_maps).continuousOn
        hΨ_diff_ℍ.continuousOn
        (hΨ_maps.comp hshift_maps) hΨ_maps
        (fun s hs => by rw [hΨ_F _ (hshift_maps hs), hΦ_per s]) hΨ_F
        hΦ_nz hs₀ hagree
    -- Factor `Ψ` through `T₀ : ball 0 1 \ {0} → Ω`, `T₀ ξ := Ψ (-(m : ℂ) * Complex.log ξ)`!
    let T₀ : ℂ → ℂ := fun ξ => Ψ (-(m : ℂ) * Complex.log ξ)
    have hlog_ℍ : ∀ ξ ∈ Metric.ball (0 : ℂ) 1 \ {0}, -(m : ℂ) * Complex.log ξ ∈ ℍ := fun ξ hξ => by
      change 0 < (-(m : ℂ) * Complex.log ξ).re
      have hre : (-(m : ℂ) * Complex.log ξ).re = -(m : ℝ) * Real.log ‖ξ‖ := by
        simp [Complex.mul_re, Complex.log_re]
      rw [hre]
      have hlog_neg : Real.log ‖ξ‖ < 0 :=
        Real.log_neg (norm_pos_iff.mpr hξ.2) (mem_ball_zero_iff.mp hξ.1)
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      nlinarith
    have hT₀_F : ∀ ξ ∈ Metric.ball (0 : ℂ) 1 \ {0}, F (T₀ ξ) = A * (1 - ξ ^ m) := fun ξ hξ => by
      dsimp [T₀]
      rw [hΨ_F _ (hlog_ℍ ξ hξ)]
      dsimp [Φ]
      rw [neg_mul, neg_neg, Complex.exp_nat_mul, Complex.exp_log hξ.2]
    have hT₀_maps : MapsTo T₀ (Metric.ball (0 : ℂ) 1 \ {0}) Ω := fun ξ hξ => hΨ_maps (hlog_ℍ ξ hξ)
    have hT₀_diff : DifferentiableOn ℂ T₀ (Metric.ball (0 : ℂ) 1 \ {0}) := by
      -- Near any `ξ₀ ∈ ball 0 1 \ {0}`, pick a local holomorphic branch of `log` (either `Complex.log` or `Complex.log (-ξ) + π i`),
      -- which differs from `Complex.log ξ` by a multiple of `2 π i`, so `-(m : ℂ) * branch` differs by a multiple of `per`!
      intro ξ₀ hξ₀
      by_cases hneg_real : 0 < ξ₀.re ∨ ξ₀.im ≠ 0
      · have hlog_d : DifferentiableAt ℂ Complex.log ξ₀ := Complex.differentiableAt_log hneg_real
        have hcomp := (hΨ_diff_ℍ.differentiableAt (hℍ_open.mem_nhds (hlog_ℍ ξ₀ hξ₀))).comp ξ₀
          (hlog_d.const_mul (-(m : ℂ)))
        exact hcomp.differentiableWithinAt
      · -- `ξ₀` lies on the negative real ray! Use `L(ξ) := Complex.log (-ξ) + π * I`, holomorphic near `ξ₀`!
        push_neg at hneg_real
        have hre_neg : ξ₀.re < 0 := lt_of_le_of_ne hneg_real.1 (fun h0 => hξ₀.2 (Complex.ext h0 hneg_real.2))
        have hL_d : DifferentiableAt ℂ (fun ξ => Complex.log (-ξ) + (Real.pi : ℂ) * Complex.I) ξ₀ := by
          have h1 : 0 < (-ξ₀).re ∨ (-ξ₀).im ≠ 0 := Or.inl (by simp; linarith)
          exact ((Complex.differentiableAt_log h1).comp ξ₀ differentiableAt_id.neg).add (differentiableAt_const _)
        have hL_at : -(m : ℂ) * (Complex.log (-ξ₀) + (Real.pi : ℂ) * Complex.I) ∈ ℍ := by
          change 0 < (-(m : ℂ) * (Complex.log (-ξ₀) + (Real.pi : ℂ) * Complex.I)).re
          have hre : (-(m : ℂ) * (Complex.log (-ξ₀) + (Real.pi : ℂ) * Complex.I)).re = -(m : ℝ) * Real.log ‖ξ₀‖ := by
            simp [Complex.mul_re, Complex.log_re]
          rw [hre]
          have hlog_neg : Real.log ‖ξ₀‖ < 0 :=
            Real.log_neg (norm_pos_iff.mpr hξ₀.2) (mem_ball_zero_iff.mp hξ₀.1)
          have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
          nlinarith
        have hcomp := (hΨ_diff_ℍ.differentiableAt (hℍ_open.mem_nhds hL_at)).comp ξ₀
          (hL_d.const_mul (-(m : ℂ)))
        have hev : T₀ =ᶠ[𝓝 ξ₀] fun ξ => Ψ (-(m : ℂ) * (Complex.log (-ξ) + (Real.pi : ℂ) * Complex.I)) := by
          have hnbhd : Metric.ball (0 : ℂ) 1 \ {0} ∈ 𝓝 ξ₀ :=
            (isOpen_ball.sdiff isClosed_singleton).mem_nhds hξ₀
          filter_upwards [hnbhd] with ξ hξ
          dsimp [T₀]
          have hexp_L : Complex.exp (Complex.log (-ξ) + (Real.pi : ℂ) * Complex.I) = ξ := by
            rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hξ.2), Complex.exp_pi_mul_I]; ring
          have hexp_eq : Complex.exp (Complex.log (-ξ) + (Real.pi : ℂ) * Complex.I) = Complex.exp (Complex.log ξ) :=
            hexp_L.trans (Complex.exp_log hξ.2).symm
          obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
          have hshift : -(m : ℂ) * (Complex.log (-ξ) + (Real.pi : ℂ) * Complex.I) =
              -(m : ℂ) * Complex.log ξ + ((-j : ℤ) : ℂ) * per := by
            rw [hj]; dsimp [per]; push_cast; ring
          -- Shifting by any integer multiple `z * per` leaves `Ψ` invariant on `ℍ`!
          have hper_int : ∀ (z : ℤ) (s : ℂ), s ∈ ℍ → Ψ (s + (z : ℂ) * per) = Ψ s := by
            intro z s hs
            induction z using Int.induction_on with
            | zero => simp
            | succ n ih =>
              have h1 : s + (((n : ℤ) + 1 : ℤ) : ℂ) * per = (s + (n : ℂ) * per) + per := by push_cast; ring
              have hmem : s + (n : ℂ) * per ∈ ℍ := by
                change 0 < (s + (n : ℂ) * per).re; simp [per]; exact hs
              rw [h1, hper_eq _ hmem]; exact ih
            | pred n ih =>
              have h1 : (s + ((-(n : ℤ) - 1 : ℤ) : ℂ) * per) + per = s + ((-(n : ℤ) : ℤ) : ℂ) * per := by push_cast; ring
              have hmem : s + ((-(n : ℤ) - 1 : ℤ) : ℂ) * per ∈ ℍ := by
                change 0 < (s + ((-(n : ℤ) - 1 : ℤ) : ℂ) * per).re; simp [per]; exact hs
              rw [← hper_eq _ hmem, h1]; exact ih
          rw [hshift, hper_int (-j) _ (hlog_ℍ ξ hξ)]
        exact (hcomp.congr_of_eventuallyEq hev).differentiableWithinAt
    -- For `‖ξ‖ < (1 / 4)^(1/m)` (`0 < ‖ξ‖ < ε`), `‖F(T₀ ξ) - A‖ < 1 / 4`, so `T₀ ξ` stays outside `f(ball 0 (1/2))`!
    -- Since `0 = f 0 ∈ f(ball 0 (1/2))` and `f(ball 0 (1/2))` is open, `‖T₀ ξ‖ ≥ δ₀ > 0` for `0 < ‖ξ‖ < ε`!
    have hball_f : Metric.ball (0 : ℂ) (1 / 8) ⊆ f '' Metric.ball (0 : ℂ) (1 / 2) := by
      have hsub := koebe_quarter_general (by norm_num : (0 : ℝ) < 1 / 2)
        (hf.mono (ball_subset_ball (by norm_num))) (hfinj.mono (ball_subset_ball (by norm_num)))
      rw [hf0, hdf0, norm_one, mul_one] at hsub
      convert hsub using 2; norm_num
    let ε : ℝ := (1 / 4 : ℝ) ^ ((m : ℝ)⁻¹)
    have hε0 : 0 < ε := by dsimp [ε]; positivity
    have hε1 : ε < 1 := by
      dsimp [ε]
      exact Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr (Nat.cast_pos.mpr hm_pos))
    have hT₀_ge : ∀ ξ ∈ Metric.ball (0 : ℂ) ε \ {0}, (1 / 8 : ℝ) ≤ ‖T₀ ξ‖ := by
      intro ξ hξ
      by_contra hlt
      push_neg at hlt
      obtain ⟨w, hwB, hfw⟩ := hball_f (mem_ball_zero_iff.mpr hlt)
      have hFT : F (T₀ ξ) = w := by rw [← hfw, hf_inv w (ball_subset_ball (by norm_num) hwB)]
      have hξm : ‖ξ ^ m‖ < 1 / 4 := by
        rw [norm_pow]
        have h1 : ‖ξ‖ < ε := mem_ball_zero_iff.mp hξ.1
        have h2 : ‖ξ‖ ^ m < ε ^ m := pow_lt_pow_left₀ h1 (norm_nonneg ξ) hm_pos.ne'
        have h3 : ε ^ m = 1 / 4 := by
          dsimp [ε]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'), Real.rpow_one]
        linarith
      have hFA : ‖w - A‖ < 1 / 4 := by
        rw [← hFT, hT₀_F ξ ⟨ball_subset_ball hε1.le hξ.1, hξ.2⟩]
        have hsub : A * (1 - ξ ^ m) - A = -A * ξ ^ m := by ring
        rwa [hsub, norm_mul, norm_neg, hA, one_mul]
      have hw12 : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp hwB
      have htri : ‖A‖ ≤ ‖w‖ + ‖w - A‖ := by
        calc ‖A‖ = ‖w - (w - A)‖ := by ring_nf
          _ ≤ ‖w‖ + ‖w - A‖ := norm_sub_le _ _
      linarith [hA]
    -- Apply Riemann's removable singularity theorem to `u(ξ) := (T₀ ξ)⁻¹` on `ball 0 ε \ {0}`!
    let u : ℂ → ℂ := fun ξ => (T₀ ξ)⁻¹
    have hu_diff : DifferentiableOn ℂ u (Metric.ball (0 : ℂ) ε \ {0}) :=
      (hT₀_diff.mono (diff_subset_diff_left (ball_subset_ball hε1.le))).inv
        (fun ξ hξ => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hT₀_ge ξ hξ)))
    have hu_bdd : BddAbove (norm ∘ u '' (Metric.ball (0 : ℂ) ε \ {0})) := by
      refine ⟨8, ?_⟩
      rintro _ ⟨ξ, hξ, rfl⟩
      change ‖(T₀ ξ)⁻¹‖ ≤ 8
      rw [norm_inv]
      have h1 := hT₀_ge ξ hξ
      have h2 : (1 / 8 : ℝ)⁻¹ = 8 := by norm_num
      rw [← h2]; exact inv_anti₀ (by norm_num) h1
    let uExt : ℂ → ℂ := Function.update u 0 (limUnder (𝓝[≠] 0) u)
    have huExt_diff : DifferentiableOn ℂ uExt (Metric.ball (0 : ℂ) ε) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (isOpen_ball.mem_nhds (mem_ball_self hε0)) hu_diff hu_bdd
    -- Along the positive real ray `r ↓ 0`, `T₀ r = f ((1 - r^m) A) → ∞` by `hescape`, so `uExt 0 = 0`!
    have huExt0 : uExt 0 = 0 := by
      have hray : Tendsto (fun r : ℝ => u (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have hcomp_t : Tendsto (fun r : ℝ => 1 - r ^ m) (𝓝[>] 0) (𝓝[<] 1) := by
          rw [tendsto_nhdsWithin_iff]
          have hc : Continuous (fun r : ℝ => (1 : ℝ) - r ^ m) := by fun_prop
          refine ⟨by simpa [zero_pow hm_pos.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [self_mem_nhdsWithin] with r hr
          change 1 - r ^ m < 1
          linarith [pow_pos (Set.mem_Ioi.mp hr) m]
        have hnorm_inf : Tendsto (fun r : ℝ => ‖T₀ (r : ℂ)‖) (𝓝[>] 0) atTop := by
          have h1 := hescape.comp hcomp_t
          refine h1.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hε0] with r hr
          have hr_lt1 : r < 1 := lt_trans hr.2 hε1
          have hT_eq : T₀ (r : ℂ) = f (((1 - r ^ m : ℝ) : ℂ) * A) := by
            dsimp [T₀]
            have hlogr : -(m : ℂ) * Complex.log (r : ℂ) = ((-(m : ℝ) * Real.log r : ℝ) : ℂ) := by
              rw [← Complex.ofReal_log hr.1.le]; push_cast; ring
            rw [hlogr]
            have hx_pos : 0 < -(m : ℝ) * Real.log r := by
              have hln : Real.log r < 0 := Real.log_neg hr.1 hr_lt1
              have hmr : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
              nlinarith
            rw [hΨ_real _ hx_pos]
            congr 2
            have hexp_rm : Real.exp (-(-(m : ℝ) * Real.log r)) = r ^ m := by
              rw [show -(-(m : ℝ) * Real.log r) = Real.log r * (m : ℝ) by ring,
                Real.exp_mul, Real.exp_log hr.1, Real.rpow_natCast]
            rw [hexp_rm]
          simp [Function.comp_def, hT_eq]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hinv_0 : Tendsto (fun r : ℝ => (‖T₀ (r : ℂ)‖)⁻¹) (𝓝[>] 0) (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hnorm_inf
        simpa [u, norm_inv] using hinv_0
      have hcont0 : ContinuousAt uExt 0 :=
        (huExt_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε0))).continuousAt
      have hray_ext : Tendsto (fun r : ℝ => uExt (r : ℂ)) (𝓝[>] 0) (𝓝 (uExt 0)) :=
        hcont0.tendsto.comp ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
      have hray_eq : Tendsto (fun r : ℝ => uExt (r : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        refine hray.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hr).ne'
        simp [uExt, Function.update_of_ne hr_ne]
      exact tendsto_nhds_unique hray_ext hray_eq
    -- `uExt` is nonconstant on `ball 0 ε` (since `uExt ξ = (T₀ ξ)⁻¹ ≠ 0` for `ξ ≠ 0`), so by Open Mapping,
    -- `ball 0 (1 / R) ⊆ uExt '' ball 0 ε`, hence `{z | ‖z‖ > R} ⊆ T₀ '' (ball 0 ε \ {0}) ⊆ Ω`!
    have huExt_open : IsOpen (uExt '' Metric.ball (0 : ℂ) ε) := by
      have h1 := (huExt_diff.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball (0 : ℂ) ε).isPreconnected
      have hopen_fn := h1.resolve_left fun ⟨c, hc⟩ => by
        have hξ1 : ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) ε := by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hε0).le]; linarith
        have hξ1_ne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hε0).ne'
        have h0_val := hc 0 (mem_ball_self hε0)
        have h1_val := hc _ hξ1
        rw [huExt0] at h0_val
        have hu1 : u ((ε / 2 : ℝ) : ℂ) = 0 := by
          have : uExt ((ε / 2 : ℝ) : ℂ) = 0 := h1_val.trans h0_val.symm
          dsimp [uExt] at this
          rw [Function.update_of_ne hξ1_ne] at this
          exact this
        have hT0_zero : T₀ ((ε / 2 : ℝ) : ℂ) = 0 := inv_eq_zero.mp hu1
        have hge := hT₀_ge ((ε / 2 : ℝ) : ℂ) ⟨hξ1, hξ1_ne⟩
        rw [hT0_zero, norm_zero] at hge; linarith
      exact hopen_fn _ Subset.rfl isOpen_ball
    obtain ⟨η, hη, hball_u⟩ := Metric.mem_nhds_iff.mp (huExt_open.mem_nhds ⟨0, mem_ball_self hε0, huExt0⟩)
    -- Every `z` with `‖z‖ > η⁻¹` lies in `T₀ '' (ball 0 ε \ {0}) ⊆ Ω`, so `Ωᶜ ⊆ closedBall 0 η⁻¹`!
    have hΩ_ext : ∀ z : ℂ, η⁻¹ < ‖z‖ → z ∈ Ω ∧ ‖F z‖ ≤ 2 := by
      intro z hz
      have hznz : z ≠ 0 := norm_pos_iff.mp (lt_trans (inv_pos.mpr hη) hz)
      have hzinv : z⁻¹ ∈ Metric.ball (0 : ℂ) η := by
        rw [mem_ball_zero_iff, norm_inv]
        exact (inv_lt_comm₀ (norm_pos_iff.mpr hznz) hη).mpr hz
      obtain ⟨ξ, hξB, huξ⟩ := hball_u hzinv
      have hξ_ne : ξ ≠ 0 := fun h0 => by
        rw [h0, huExt0] at huξ; exact inv_ne_zero hznz huξ.symm
      have huξ' : (T₀ ξ)⁻¹ = z⁻¹ := by simpa [uExt, Function.update_of_ne hξ_ne, u] using huξ
      have hTξ_eq : T₀ ξ = z := inv_injective huξ'
      have hξ_punct : ξ ∈ Metric.ball (0 : ℂ) 1 \ {0} := ⟨ball_subset_ball hε1.le hξB, hξ_ne⟩
      refine ⟨hTξ_eq ▸ hT₀_maps hξ_punct, ?_⟩
      rw [← hTξ_eq, hT₀_F ξ hξ_punct, norm_mul, hA, one_mul]
      have h1 : ‖ξ ^ m‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg ξ) (mem_ball_zero_iff.mp hξ_punct.1).le
      exact (norm_sub_le 1 (ξ ^ m)).trans (by rw [norm_one]; linarith)
    -- By `HasNoHoles Ω` on `ball 0 (η⁻¹ + 1)`, `Ω = univ`!
    have hΩ_univ : Ω = univ := by
      ext z
      simp only [mem_univ, iff_true]
      let R : ℝ := max (η⁻¹ + 1) (‖z‖ + 1)
      have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
      have hfront : frontier (Metric.ball (0 : ℂ) R) ⊆ Ω := fun w hw => by
        have hw_sph : ‖w‖ = R := by
          have h1 := frontier_ball_subset_sphere hw
          simpa [mem_sphere, dist_zero_right] using h1
        exact (hΩ_ext w (by rw [hw_sph]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _))).1
      have hsub := hΩ.2.2 (Metric.ball (0 : ℂ) R) isOpen_ball
        ⟨⟨0, mem_ball_self hR_pos⟩, (convex_ball (0 : ℂ) R).isPreconnected⟩
        isBounded_ball hfront
      exact hsub (mem_ball_zero_iff.mpr (lt_of_lt_of_le (by linarith) (le_max_right _ _)))
    -- Now `F` is entire and bounded on `ℂ`, so Liouville forces `F` constant, contradicting `deriv F 0 = 1`!
    have hF_entire : Differentiable ℂ F := by
      rw [← differentiableOn_univ, ← hΩ_univ]; exact hF
    have hF_bdd : Bornology.IsBounded (Set.range F) := by
      obtain ⟨wM, _, hwM⟩ := (isCompact_closedBall (0 : ℂ) (η⁻¹ + 1)).exists_isMaxOn
        (nonempty_closedBall.mpr (by positivity)) (continuous_norm.comp_continuousOn hF_entire.continuous.continuousOn)
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨max 2 ‖F wM‖, ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_cases hz : η⁻¹ < ‖z‖
      · exact (hΩ_ext z hz).2.trans (le_max_left _ _)
      · push_neg at hz
        have hcb : z ∈ Metric.closedBall (0 : ℂ) (η⁻¹ + 1) := by rw [mem_closedBall_zero_iff]; linarith
        exact (hwM hcb).trans (le_max_right _ _)
    have hF_const : ∀ z : ℂ, F z = F 0 := fun z => hF_entire.apply_eq_apply_of_bounded hF_bdd z 0
    have hd0 : deriv F 0 = 0 := by
      have heq : F = fun _ => F 0 := funext hF_const
      rw [heq, deriv_const]
    rw [hdF0] at hd0
    exact one_ne_zero hd0
  exact ⟨Ψ, hΨ_diff, hΨ_maps, hΨ_inj, hΨ_F, hΨ_real, hΨ0, hdΨ0⟩

/-! ### Part 4: Theorem 1.2 Step 2 Globalization (`Ω = ℂ` for the Exponential Model) -/

/-- **Exponential Model Covering Globalization (Theorem 1.2 Step 2 end):**
    If `HasNoHoles Ω`, `0 ∈ Ω`, `F` agrees with `E(z) = A (1 - exp(-z / A))` on `Ω`, and `F` has
    the twice-punctured disc-lifting property on `Ω`, then **`Ω = Set.univ`**! -/
theorem domain_eq_univ_of_exp_model
    {Ω : Set ℂ} (hΩ : HasNoHoles Ω) (h0Ω : (0 : ℂ) ∈ Ω)
    {F : ℂ → ℂ} {A : ℂ} (hA : ‖A‖ = 1)
    (hF_eq : ∀ z ∈ Ω, F z = A * (1 - Complex.exp (-z / A)))
    (hlift : HasTwicePuncturedDiscLifting Ω F A) :
    Ω = Set.univ := by
  have hA_ne : A ≠ 0 := norm_ne_zero_iff.mp (by rw [hA]; exact one_ne_zero)
  let E : ℂ → ℂ := fun z => A * (1 - Complex.exp (-z / A))
  have hE_diff : Differentiable ℂ E :=
    (differentiable_const A).mul
      ((differentiable_const 1).sub (Complex.differentiable_exp.comp (differentiable_neg.div_const A)))
  have hE'_nz : ∀ z : ℂ, deriv E z ≠ 0 := fun z => by
    have hd : HasDerivAt E (Complex.exp (-z / A)) z := by
      have h1 : HasDerivAt (fun w : ℂ => -w / A) (-1 / A) z := by
        simpa using (hasDerivAt_neg z).div_const A
      have h2 := ((hasDerivAt_const z (1 : ℂ)).sub ((Complex.hasDerivAt_exp (-z / A)).comp z h1)).const_mul A
      exact h2.congr_deriv (by field_simp [hA_ne]; ring)
    rw [hd.deriv]; exact Complex.exp_ne_zero _
  let Z : Set ℂ := {z : ℂ | E z ≠ 0 ∧ E z ≠ A}
  have hZ_open : IsOpen Z :=
    (isOpen_ne.preimage hE_diff.continuous).inter
      ((isOpen_compl_singleton (x := A)).preimage hE_diff.continuous)
  -- Wait: `E z = A` NEVER happens (`exp(-z/A) ≠ 0`), and `E z = 0` iff `z = 2 π i k A` (discrete lattice!).
  have hZ_eq : Z = (⋃ k : ℤ, {((k : ℂ) * (2 * Real.pi * Complex.I) * A)})ᶜ := by
    ext z
    simp only [Z, mem_setOf_eq, mem_compl_iff, mem_iUnion, mem_singleton_iff]
    constructor
    · rintro ⟨h0, _⟩ ⟨k, rfl⟩
      apply h0
      dsimp [E]
      have : -((k : ℂ) * (2 * Real.pi * Complex.I) * A) / A = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Int.cast_neg]; field_simp [hA_ne]
      rw [this, Complex.exp_int_mul_two_pi_mul_I]; ring
    · intro hnot
      refine ⟨fun h0 => hnot ?_, fun hEq => ?_⟩
      · have h1 : Complex.exp (-z / A) = 1 := by
          have : 1 - Complex.exp (-z / A) = 0 := (mul_eq_zero.mp h0).resolve_left hA_ne
          linear_combination -this
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
        refine ⟨-k, ?_⟩
        have h2 : -z = (k : ℂ) * (2 * Real.pi * Complex.I) * A := (div_eq_iff hA_ne).mp hk
        push_cast; linear_combination -h2
      · have h1 : A * Complex.exp (-z / A) = 0 := by linear_combination -hEq
        exact Complex.exp_ne_zero _ ((mul_eq_zero.mp h1).resolve_left hA_ne)
  -- `Z` is connected (complement of a countable set in `ℂ` is preconnected!).
  have hZ_conn : IsPreconnected Z := by
    rw [hZ_eq]
    have hcnt : (⋃ k : ℤ, {((k : ℂ) * (2 * Real.pi * Complex.I) * A)}).Countable :=
      Set.countable_iUnion (fun _ => Set.countable_singleton _)
    -- Every two points `z₁, z₂ ∈ Z` can be joined by a 2-segment polygonal path avoiding any countable set!
    -- (Uncountably many midpoints on the perpendicular bisector / parallel line, at most countably many bad rays!)
    -- Actually Mathlib ALREADY has `Set.Countable.isPreconnected_compl` for `Module.rank ℝ ℂ > 1`?
    -- Let's prove it directly in 12 lines with zero imports: for `z₁, z₂ ∈ Z`, take `t ↦ z₁ + I*(z₂-z₁) + ...`!
    -- Pick a line `L_u := {z₁ + s * u : s ∈ [0, 1]} ∪ {z₂ + s * u : s ∈ [0, 1]}`? Even simpler:
    -- For each `t ∈ ℝ`, consider the broken segment `P_t := [z₁, m_t] ∪ [m_t, z₂]` where `m_t = (z₁ + z₂)/2 + t * I * (z₂ - z₁)`!
    -- Distinct `t₁ ≠ t₂` give DISJOINT open interiors `P_{t₁} \ {z₁, z₂}` and `P_{t₂} \ {z₁, z₂}`!
    -- Since the excluded set `S` is countable while `ℝ` is uncountable, some `t ∈ ℝ` has `P_t ⊆ Sᶜ`!
    let S : Set ℂ := ⋃ k : ℤ, {((k : ℂ) * (2 * Real.pi * Complex.I) * A)}
    have hpath : ∀ z₁ ∈ Sᶜ, ∀ z₂ ∈ Sᶜ, ∃ K : Set ℂ, IsConnected K ∧ z₁ ∈ K ∧ z₂ ∈ K ∧ K ⊆ Sᶜ := by
      intro z₁ hz₁ z₂ hz₂
      by_cases heq : z₁ = z₂
      · exact ⟨{z₁}, isConnected_singleton, mem_singleton z₁, heq ▸ mem_singleton z₁, singleton_subset_iff.mpr hz₁⟩
      let v : ℂ := z₂ - z₁
      have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      let mid : ℝ → ℂ := fun t => z₁ + ((1 / 2 : ℝ) : ℂ) * v + (t : ℂ) * Complex.I * v
      let seg : ℝ → Set ℂ := fun t => segment ℝ z₁ (mid t) ∪ segment ℝ (mid t) z₂
      -- Each point `w ≠ z₁, z₂` lies on `seg t` for at most ONE `t ∈ ℝ`!
      have huniq : ∀ w : ℂ, w ≠ z₁ → w ≠ z₂ → ∀ t₁ t₂ : ℝ, w ∈ seg t₁ → w ∈ seg t₂ → t₁ = t₂ := by
        intro w hw1 hw2 t₁ t₂ h1 h2
        -- Compute `((w - z₁) / v).im` and `((w - z₁) / v).re`: on `segment ℝ z₁ (mid t)`,
        -- `(w - z₁) / v = s * (1/2 + t * I)` (`0 < s ≤ 1`), so `re = s / 2 ∈ (0, 1/2]` and `im / re = 2 t`;
        -- on `segment ℝ (mid t) z₂`, `(w - z₁) / v = (1 - s) * (1/2 + t * I) + s`, so `re = (1 + s)/2 ∈ [1/2, 1)` and `im / (1 - re) = 2 t`!
        have hratio : ∀ t : ℝ, w ∈ seg t →
            2 * t = if ((w - z₁) / v).re ≤ 1 / 2
                    then ((w - z₁) / v).im / ((w - z₁) / v).re
                    else ((w - z₁) / v).im / (1 - ((w - z₁) / v).re) := by
          intro t hmem
          rcases hmem with hs1 | hs2
          · rcases hs1 with ⟨a, b, ha, hb, hab, hweq⟩
            have hb_pos : 0 < b := lt_of_le_of_ne hb fun hb0 => by
              rw [← hb0, add_zero] at hab; rw [hab, ← hb0] at hweq; simp at hweq; exact hw1 hweq.symm
            have hq : (w - z₁) / v = (b : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) := by
              have hsub : w - z₁ = (b : ℂ) * (((1 / 2 : ℝ) : ℂ) * v + (t : ℂ) * Complex.I * v) := by
                have : w = (a : ℂ) * z₁ + (b : ℂ) * mid t := by simpa [Complex.real_smul] using hweq.symm
                rw [this]; dsimp [mid]
                have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
                linear_combination z₁ * habc
              rw [hsub]; field_simp [hv_ne]; push_cast; ring
            rw [hq]
            have hre : ((b : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).re = b / 2 := by
              simp [Complex.mul_re]; ring
            have him : ((b : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)).im = b * t := by
              simp [Complex.mul_im]
            rw [hre, him, if_pos (by linarith)]
            field_simp [hb_pos.ne']
          · rcases hs2 with ⟨a, b, ha, hb, hab, hweq⟩
            have ha_pos : 0 < a := lt_of_le_of_ne ha fun ha0 => by
              rw [← ha0, zero_add] at hab; rw [hab, ← ha0] at hweq; simp at hweq; exact hw2 hweq.symm
            have hq : (w - z₁) / v = (a : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (b : ℂ) := by
              have hsub : w - z₁ = (a : ℂ) * (((1 / 2 : ℝ) : ℂ) * v + (t : ℂ) * Complex.I * v) + (b : ℂ) * v := by
                have : w = (a : ℂ) * mid t + (b : ℂ) * z₂ := by simpa [Complex.real_smul] using hweq.symm
                rw [this]; dsimp [mid, v]
                have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
                linear_combination z₁ * habc
              rw [hsub]; field_simp [hv_ne]; push_cast; ring
            rw [hq]
            have hre : ((a : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (b : ℂ)).re = 1 - a / 2 := by
              simp [Complex.add_re, Complex.mul_re]; linarith
            have him : ((a : ℂ) * ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + (b : ℂ)).im = a * t := by
              simp [Complex.add_im, Complex.mul_im]
            rw [hre, him]
            split_ifs with hle
            · have ha1 : a = 1 := by linarith
              rw [ha1]; norm_num; ring
            · have h1m : 1 - (1 - a / 2) = a / 2 := by ring
              rw [h1m]; field_simp [ha_pos.ne']
        have h1' := hratio t₁ h1
        have h2' := hratio t₂ h2
        linarith
      -- The set of bad `t ∈ ℝ` hitting `S` is countable (`S` is countable and each `w ∈ S` hits at most one `t`)!
      let bad : Set ℝ := {t : ℝ | ∃ w ∈ S, w ∈ seg t}
      have hbad_cnt : bad.Countable := by
        have hsub : bad ⊆ ⋃ w ∈ S, {t : ℝ | w ∈ seg t} := by
          rintro t ⟨w, hwS, hwt⟩; exact mem_biUnion hwS hwt
        refine (hcnt.biUnion fun w hwS => ?_).mono hsub
        have hw1 : w ≠ z₁ := fun h => hz₁ (h ▸ hwS)
        have hw2 : w ≠ z₂ := fun h => hz₂ (h ▸ hwS)
        exact Set.Subsingleton.countable fun t₁ ht₁ t₂ ht₂ => huniq w hw1 hw2 t₁ t₂ ht₁ ht₂
      have hne_good : badᶜ.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
        exact Cardinal.not_countable_real (by rw [← hempty]; exact hbad_cnt)
      rcases hne_good with ⟨t, ht⟩
      refine ⟨seg t, ?_, Or.inl (left_mem_segment ℝ z₁ (mid t)), Or.inr (right_mem_segment ℝ (mid t) z₂), ?_⟩
      · exact ⟨⟨z₁, Or.inl (left_mem_segment _ _ _)⟩,
          (convex_segment z₁ (mid t)).isPreconnected.union (mid t)
            (right_mem_segment _ _ _) (left_mem_segment _ _ _) (convex_segment (mid t) z₂).isPreconnected⟩
      · intro w hw hwS; exact ht ⟨w, hwS, hw⟩
    intro U V hU hV hcov ⟨z₁, hz₁Z, hz₁U⟩ ⟨z₂, hz₂Z, hz₂V⟩
    obtain ⟨K, hKconn, hz₁K, hz₂K, hKsub⟩ := hpath z₁ hz₁Z z₂ hz₂Z
    obtain ⟨w, hwK, hwU, hwV⟩ := hKconn.isPreconnected U V hU hV (hKsub.trans hcov) ⟨z₁, hz₁K, hz₁U⟩ ⟨z₂, hz₂K, hz₂V⟩
    exact ⟨w, hKsub hwK, hwU, hwV⟩
  -- `Ω ∩ Z` is nonempty (contains small points near `0`), open in `Z`, and closed in `Z` (by `hlift`)!
  have hΩZ_ne : (Ω ∩ Z).Nonempty := by
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.1.mem_nhds h0Ω)
    let r' : ℝ := min (r / 2) 1
    have hr' : 0 < r' := lt_min (half_pos hr) zero_lt_one
    refine ⟨(r' : ℂ) * A, hball ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'.le, hA, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    · have hE_val : E ((r' : ℂ) * A) = A * (1 - Complex.exp (-(r' : ℂ))) := by
        dsimp [E]; congr 2; field_simp [hA_ne]
      refine ⟨fun h0 => ?_, fun hEq => ?_⟩
      · rw [hE_val] at h0
        have h1 : Complex.exp (-(r' : ℂ)) = 1 := by
          have := (mul_eq_zero.mp h0).resolve_left hA_ne; linear_combination -this
        have hnorm := congrArg norm h1
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_one] at hnorm
        linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr')]
      · rw [hE_val] at hEq
        have h1 : A * Complex.exp (-(r' : ℂ)) = 0 := by linear_combination -hEq
        exact Complex.exp_ne_zero _ ((mul_eq_zero.mp h1).resolve_left hA_ne)
  have hΩZ_closed : Z ∩ closure (Ω ∩ Z) ⊆ Ω ∩ Z := by
    rintro z₀ ⟨hz₀Z, hz₀cl⟩
    refine ⟨?_, hz₀Z⟩
    set W : ℂ := E z₀
    have hW_nz : W ≠ 0 ∧ W ≠ A := hz₀Z
    set r : ℝ := min ‖W‖ ‖W - A‖
    have hr : 0 < r := lt_min (norm_pos_iff.mpr hW_nz.1) (norm_pos_iff.mpr (sub_ne_zero.mpr hW_nz.2))
    -- Pick `δ > 0` so `E` maps `ball z₀ δ` into `ball W (r / 4)` AND `E` is injective on `ball z₀ δ`!
    have hEsd : HasStrictDerivAt E (deriv E z₀) z₀ := (hE_diff.analyticAt z₀).hasStrictDerivAt
    have hleft := hEsd.eventually_left_inverse (hE'_nz z₀)
    obtain ⟨δ₁, hδ₁, hball_inv⟩ := Metric.eventually_nhds_iff_ball.mp hleft
    obtain ⟨δ₂, hδ₂, hball_E⟩ := Metric.continuousAt_iff.mp (hE_diff.continuous.continuousAt (x := z₀)) (r / 4) (by positivity)
    let δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    obtain ⟨y, ⟨hyΩ, hyZ⟩, hy_ball⟩ := Metric.mem_closure_iff.mp hz₀cl δ hδ
    have hy_dist : dist y z₀ < δ := by rw [dist_comm]; exact hy_ball
    have hFy_W : ‖E y - W‖ < r / 4 := by
      simpa [dist_eq_norm] using hball_E (lt_of_lt_of_le hy_dist (min_le_right _ _))
    -- `W` and `E '' ball z₀ δ` lie inside `ball (E y) (min ‖E y‖ ‖E y - A‖)`!
    have hEy_r : r / 2 ≤ min ‖E y‖ ‖E y - A‖ := by
      refine le_min ?_ ?_
      · have h1 : r ≤ ‖W‖ := min_le_left _ _
        have htri : ‖W‖ ≤ ‖E y‖ + ‖E y - W‖ := by
          calc ‖W‖ = ‖E y - (E y - W)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith
      · have h1 : r ≤ ‖W - A‖ := min_le_right _ _
        have htri : ‖W - A‖ ≤ ‖E y - A‖ + ‖E y - W‖ := by
          calc ‖W - A‖ = ‖(E y - A) - (E y - W)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        linarith
    have hEy_eq : F y = E y := hF_eq y hyΩ
    obtain ⟨h, hh_diff, hh_maps, hhy, hhF⟩ :=
      hlift y hyΩ (hEy_eq.symm ▸ hyZ.1) (hEy_eq.symm ▸ hyZ.2)
    have hE_maps_ball : MapsTo E (Metric.ball z₀ δ) (Metric.ball (F y) (min ‖F y‖ ‖F y - A‖)) := fun u hu => by
      rw [hEy_eq, mem_ball, dist_eq_norm]
      have h1 : ‖E u - W‖ < r / 4 := by
        simpa [dist_eq_norm] using hball_E (lt_of_lt_of_le (Metric.mem_ball.mp hu) (min_le_right _ _))
      have htri : ‖E u - E y‖ ≤ ‖E u - W‖ + ‖E y - W‖ := by
        calc ‖E u - E y‖ = ‖(E u - W) - (E y - W)‖ := by ring_nf
          _ ≤ _ := norm_sub_le _ _
      linarith
    -- On `ball z₀ δ`, `h ∘ E` is holomorphic and equals `id` near `y` (since `h (E u) ∈ Ω`, `E (h (E u)) = F (h (E u)) = E u`,
    -- and near `y`, `h (E u) ∈ ball z₀ δ₁` where `E` is injective!), so by the identity theorem `h (E u) = u` on `ball z₀ δ`!
    have hcomp_id : ∀ u ∈ Metric.ball z₀ δ, h (E u) = u := by
      have hcomp_diff : DifferentiableOn ℂ (fun u => h (E u)) (Metric.ball z₀ δ) :=
        hh_diff.comp hE_diff.differentiableOn hE_maps_ball
      have hy_b : y ∈ Metric.ball z₀ δ := Metric.mem_ball.mpr hy_dist
      have hhEy : h (E y) = y := by rw [← hEy_eq, hhy]
      have hev_eq : (fun u => h (E u)) =ᶠ[𝓝 y] id := by
        have hcont_hE : ContinuousAt (fun u => h (E u)) y :=
          (hcomp_diff.differentiableAt (isOpen_ball.mem_nhds hy_b)).continuousAt
        have hnbhd1 : Metric.ball z₀ δ₁ ∈ 𝓝 y :=
          isOpen_ball.mem_nhds (Metric.ball_subset_ball (min_le_left _ _) hy_b)
        have hnbhd2 : ∀ᶠ u in 𝓝 y, h (E u) ∈ Metric.ball z₀ δ₁ :=
          hcont_hE.tendsto.eventually (by rw [hhEy]; exact hnbhd1)
        filter_upwards [isOpen_ball.mem_nhds hy_b, hnbhd1, hnbhd2] with u huB hu1 huh1
        have hEhE : E (h (E u)) = E u :=
          (hF_eq _ (hh_maps (hE_maps_ball huB))).symm.trans (hhF _ (hE_maps_ball huB))
        have hinv1 := hball_inv (h (E u)) huh1
        have hinv2 := hball_inv u hu1
        change h (E u) = u
        rw [← hinv1, hEhE, hinv2]
      exact (hcomp_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        analyticOnNhd_id (convex_ball z₀ δ).isPreconnected hy_b hev_eq
    have hz₀_eq : z₀ = h (E z₀) := (hcomp_id z₀ (mem_ball_self hδ)).symm
    rw [hz₀_eq]
    exact hh_maps (hE_maps_ball (mem_ball_self hδ))
  -- Therefore `Z ⊆ Ω`!
  have hZ_sub_Ω : Z ⊆ Ω := by
    intro z hzZ
    by_contra hz_not
    have hcov : Z ⊆ (Ω ∩ Z) ∪ (Z \ closure (Ω ∩ Z)) := fun w hwZ => by
      by_cases hcl : w ∈ closure (Ω ∩ Z)
      · exact Or.inl (hΩZ_closed ⟨hwZ, hcl⟩)
      · exact Or.inr ⟨hwZ, hcl⟩
    have hz_not_cl : z ∉ closure (Ω ∩ Z) := fun hcl => hz_not (hΩZ_closed ⟨hzZ, hcl⟩).1
    obtain ⟨w, hwZ, ⟨hwΩ, _⟩, ⟨_, hw_not_cl⟩⟩ := hZ_conn (Ω ∩ Z) (Z \ closure (Ω ∩ Z))
      (hΩ.1.inter hZ_open) (hZ_open.sdiff isClosed_closure) hcov
      (let ⟨y, hy⟩ := hΩZ_ne; ⟨y, hy.2, hy⟩) ⟨z, hzZ, hzZ, hz_not_cl⟩
    exact hw_not_cl (subset_closure ⟨hwΩ, hwZ⟩)
  -- Fill the discrete lattice `Zᶜ` using `HasNoHoles Ω`!
  ext z
  simp only [mem_univ, iff_true]
  by_cases hzZ : z ∈ Z
  · exact hZ_sub_Ω hzZ
  · -- `z = 2 π i k A`, so `sphere z 1 ⊆ Z ⊆ Ω`!
    have hfront : frontier (Metric.ball z 1) ⊆ Ω := fun w hw => by
      have hw_sph : ‖w - z‖ = 1 := by
        have h1 := frontier_ball_subset_sphere hw
        simpa [mem_sphere, dist_eq_norm] using h1
      apply hZ_sub_Ω
      rw [hZ_eq]
      intro hwU
      rcases mem_iUnion.mp hwU with ⟨k, hk⟩
      rw [mem_singleton_iff] at hk; subst hk
      rw [hZ_eq, mem_compl_iff, not_not] at hzZ
      rcases mem_iUnion.mp hzZ with ⟨k₀, hk₀⟩
      rw [mem_singleton_iff] at hk₀; subst hk₀
      have hdiff : ((k : ℂ) * (2 * Real.pi * Complex.I) * A) -
          ((k₀ : ℂ) * (2 * Real.pi * Complex.I) * A) =
          (((k - k₀ : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) * A := by push_cast; ring
      rw [hdiff, norm_mul, norm_mul, norm_mul, norm_mul, hA, mul_one, Complex.norm_I, mul_one,
        Complex.norm_intCast, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at hw_sph
      have hk_ne : k - k₀ ≠ 0 := fun h0 => by rw [h0] at hw_sph; simp at hw_sph
      have habs_ge1 : (1 : ℝ) ≤ |((k - k₀ : ℤ) : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk_ne
      nlinarith [Real.pi_gt_three]
    exact hΩ.2.2 (Metric.ball z 1) isOpen_ball
      ⟨⟨z, mem_ball_self zero_lt_one⟩, (convex_ball z 1).isPreconnected⟩
      isBounded_ball hfront (mem_ball_self zero_lt_one)

end DualSmale.Proofs
end
end