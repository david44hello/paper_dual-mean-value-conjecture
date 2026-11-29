/-
DualSmale — Sequential weak-* compactness of empirical probability functionals on compact
subsets of ℂ × ℂ (via separability of C(K, ℝ)), Theorem 1.2 Part 1 & Part 2(b) support
concentration on 𝕋 × {A}, and full-sequence empiricalVariance → 0 / ‖empiricalCentroid‖ → 1.
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import DualSmale.Defs.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.TietzeExtension

@[expose] public section

noncomputable section

namespace DualSmale.Proofs

open DualSmale Polynomial Complex Filter Metric Set Topology
open scoped Topology BigOperators Classical

/-! ### Part 1: Sequential Weak-* Compactness of Normalized Positive Functionals on Compact `K ⊆ ℂ × ℂ` -/

/-- **Sequential Weak-* Compactness on Compact `K ⊆ ℂ × ℂ`:**
    Given any nonempty compact set `K ⊆ ℂ × ℂ` and any sequence of normalized positive linear
    functionals `Λ : ℕ → (ℂ × ℂ → ℝ) → ℝ` supported on `K` (`∀ n φ, (∀ p ∈ K, φ p = 0) → Λ n φ = 0`,
    plus linearity, monotonicity on `K`, and `Λ n 1 = 1`), there exists a strictly increasing
    subsequence `sub : ℕ → ℕ` and a normalized positive linear functional `μ : (ℂ × ℂ → ℝ) → ℝ`
    supported on `K` such that `Λ (sub k) φ → μ φ` for EVERY continuous `φ : ℂ × ℂ → ℝ`! -/
theorem weak_star_compactness_compact {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKne : K.Nonempty)
    (Λ : ℕ → (ℂ × ℂ → ℝ) → ℝ)
    (hadd : ∀ n φ ψ, Continuous φ → Continuous ψ → Λ n (fun p => φ p + ψ p) = Λ n φ + Λ n ψ)
    (hsmul : ∀ n (r : ℝ) φ, Continuous φ → Λ n (fun p => r * φ p) = r * Λ n φ)
    (hmono : ∀ n φ, Continuous φ → (∀ p ∈ K, 0 ≤ φ p) → 0 ≤ Λ n φ)
    (hone : ∀ n, Λ n (fun _ => 1) = 1) :
    ∃ (sub : ℕ → ℕ) (μ : (ℂ × ℂ → ℝ) → ℝ), StrictMono sub ∧
      (∀ φ ψ, Continuous φ → Continuous ψ → μ (fun p => φ p + ψ p) = μ φ + μ ψ) ∧
      (∀ (r : ℝ) φ, Continuous φ → μ (fun p => r * φ p) = r * μ φ) ∧
      (∀ φ, Continuous φ → (∀ p ∈ K, 0 ≤ φ p) → 0 ≤ μ φ) ∧
      μ (fun _ => 1) = 1 ∧
      (∀ φ, Continuous φ → (∀ p ∈ K, φ p = 0) → μ φ = 0) ∧
      (∀ φ, Continuous φ → Tendsto (fun k => Λ (sub k) φ) atTop (𝓝 (μ φ))) := by
  -- Helper: uniform `C(K)` Lipschitz bound `|Λ n φ - Λ n ψ| ≤ M` whenever `∀ p ∈ K, |φ p - ψ p| ≤ M`!
  have hbound_diff : ∀ n φ ψ, Continuous φ → Continuous ψ → ∀ M : ℝ,
      (∀ p ∈ K, |φ p - ψ p| ≤ M) → |Λ n φ - Λ n ψ| ≤ M := by
    intro n φ ψ hφ hψ M hM
    have hconst : ∀ c : ℝ, Λ n (fun _ => c) = c := fun c => by
      have h1 := hsmul n c (fun _ => 1) continuous_const; simpa [hone n] using h1
    have hsub : Λ n (fun p => φ p + (-1 : ℝ) * ψ p) = Λ n φ - Λ n ψ := by
      rw [hadd n φ (fun p => (-1 : ℝ) * ψ p) hφ (continuous_const.mul hψ), hsmul n (-1) ψ hψ]; ring
    have hup : Λ n φ - Λ n ψ ≤ M := by
      have hpos : 0 ≤ Λ n (fun p => M + (-1 : ℝ) * (φ p + (-1 : ℝ) * ψ p)) := by
        refine hmono n (fun p => M + (-1 : ℝ) * (φ p + (-1 : ℝ) * ψ p))
          (continuous_const.add (continuous_const.mul (hφ.add (continuous_const.mul hψ)))) ?_
        intro p hp; have := (abs_le.mp (hM p hp)).2; linarith
      rw [hadd n (fun _ => M) (fun p => (-1 : ℝ) * (φ p + (-1 : ℝ) * ψ p))
          continuous_const (continuous_const.mul (hφ.add (continuous_const.mul hψ))),
        hconst M, hsmul n (-1) (fun p => φ p + (-1 : ℝ) * ψ p) (hφ.add (continuous_const.mul hψ)), hsub] at hpos
      linarith
    have hlo : -M ≤ Λ n φ - Λ n ψ := by
      have hpos : 0 ≤ Λ n (fun p => M + (φ p + (-1 : ℝ) * ψ p)) := by
        refine hmono n (fun p => M + (φ p + (-1 : ℝ) * ψ p))
          (continuous_const.add (hφ.add (continuous_const.mul hψ))) ?_
        intro p hp; have := (abs_le.mp (hM p hp)).1; linarith
      rw [hadd n (fun _ => M) (fun p => φ p + (-1 : ℝ) * ψ p)
          continuous_const (hφ.add (continuous_const.mul hψ)), hconst M, hsub] at hpos
      linarith
    exact abs_le.mpr ⟨hlo, hup⟩
  have hbound : ∀ n φ, Continuous φ → ∀ M : ℝ, (∀ p ∈ K, |φ p| ≤ M) → |Λ n φ| ≤ M := by
    intro n φ hφ M hM
    have h0 : Λ n (fun _ => (0 : ℝ)) = 0 := by
      have := hsmul n 0 (fun _ => 1) continuous_const; simpa [hone n] using this
    simpa [h0] using hbound_diff n φ (fun _ => 0) hφ continuous_const M (by simpa using hM)
  -- `C(K, ℝ)` is separable! Pick a dense sequence `d : ℕ → C(K, ℝ)` and extend each `d j` continuously to `ℂ × ℂ` (Tietze)!
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hKne.to_subtype
  have : Nonempty C(K, ℝ) := ⟨ContinuousMap.const K 0⟩
  obtain ⟨d, hd_dense⟩ := TopologicalSpace.exists_dense_seq C(K, ℝ)
  have hex_ext : ∀ j : ℕ, ∃ f : ℂ × ℂ → ℝ, Continuous f ∧ ∀ p : K, f p.1 = d j p := by
    intro j
    obtain ⟨g, hg_eq⟩ := ContinuousMap.exists_restrict_eq hK.isClosed (d j)
    exact ⟨g, g.continuous, fun p => ContinuousMap.congr_fun hg_eq p⟩
  choose extF hextF_cont hextF_eq using hex_ext
  -- Cantor diagonal over `j : ℕ` so `Λ (sub k) (extF j)` converges for every `j`!
  have hstep : ∀ (j : ℕ) (seq : ℕ → ℕ),
      ∃ (τ : ℕ → ℕ) (L : ℝ), StrictMono τ ∧ Tendsto (fun k => Λ (seq (τ k)) (extF j)) atTop (𝓝 L) := by
    intro j seq
    obtain ⟨pM, _, hpM⟩ := hK.exists_isMaxOn hKne (continuous_abs.comp (hextF_cont j)).continuousOn
    let M : ℝ := |extF j pM|
    obtain ⟨L, _, τ, hτ, hlim⟩ := (isCompact_Icc (a := -M) (b := M)).tendsto_subseq (fun k =>
      abs_le.mp (hbound (seq k) (extF j) (hextF_cont j) M (fun p hp => hpM hp)))
    exact ⟨τ, L, hτ, hlim⟩
  let tower : (j : ℕ) → {p : (ℕ → ℕ) × ℝ // StrictMono p.1 ∧
      Tendsto (fun k => Λ (p.1 k) (extF j)) atTop (𝓝 p.2)} :=
    Nat.rec
      (let h := hstep 0 id
       ⟨(h.choose, h.choose_spec.choose), h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2⟩)
      (fun j prev =>
        let h := hstep (j + 1) prev.1.1
        ⟨(prev.1.1 ∘ h.choose, h.choose_spec.choose),
          prev.2.1.comp h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2⟩)
  have htower_sub : ∀ a b, a ≤ b → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ k, (tower b).1.1 k = (tower a).1.1 (τ k) := by
    intro a b hab
    induction hab with
    | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | @step m _ ih =>
      rcases ih with ⟨τ, hτ, heq⟩
      let h := hstep (m + 1) (tower m).1.1
      exact ⟨τ ∘ h.choose, hτ.comp h.choose_spec.choose_spec.1, fun k => heq (h.choose k)⟩
  let sub : ℕ → ℕ := fun k => (tower k).1.1 k
  have hsub_strict : StrictMono sub := strictMono_nat_of_lt_succ fun k => by
    obtain ⟨τ, hτ, heq⟩ := htower_sub k (k + 1) (Nat.le_succ k)
    change (tower k).1.1 k < (tower (k + 1)).1.1 (k + 1)
    rw [heq (k + 1)]
    exact (tower k).2.1 (lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1)))
  have hdiag_conv : ∀ j : ℕ, Tendsto (fun k => Λ (sub k) (extF j)) atTop (𝓝 (tower j).1.2) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tower j).2.2 ε hε
    refine ⟨max j N, fun k hk => ?_⟩
    obtain ⟨τ, hτ, heq⟩ := htower_sub j k (le_trans (le_max_left j N) hk)
    change dist (Λ ((tower k).1.1 k) (extF j)) (tower j).1.2 < ε
    rw [heq k]
    exact hN (τ k) (le_trans (le_trans (le_max_right j N) hk) (hτ.id_le k))
  -- For EVERY continuous `φ : ℂ × ℂ → ℝ`, `Λ (sub k) φ` is Cauchy, hence converges to `limUnder`!
  have hcauchy_all : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → CauchySeq (fun k => Λ (sub k) φ) := by
    intro φ hφ
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let φK : C(K, ℝ) := ⟨fun p => φ p.1, hφ.comp continuous_subtype_val⟩
    obtain ⟨_, ⟨j, rfl⟩, hj_dist⟩ := Metric.mem_closure_iff.mp (hd_dense φK) (ε / 3) (by positivity)
    have hclose_K : ∀ p ∈ K, |φ p - extF j p| ≤ ε / 3 := fun p hp => by
      have h1 : dist (φK ⟨p, hp⟩) (d j ⟨p, hp⟩) ≤ dist φK (d j) :=
        ContinuousMap.dist_apply_le_dist (f := φK) (g := d j) ⟨p, hp⟩
      have h2 : dist (φ p) (extF j p) < ε / 3 := by
        rw [hextF_eq j ⟨p, hp⟩]; exact lt_of_le_of_lt h1 hj_dist
      simpa [Real.dist_eq] using h2.le
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hdiag_conv j).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hbound_diff (sub m) φ (extF j) hφ (hextF_cont j) (ε / 3) hclose_K
    have h2 := hbound_diff (sub n) φ (extF j) hφ (hextF_cont j) (ε / 3) hclose_K
    have h3 : |Λ (sub m) (extF j) - Λ (sub n) (extF j)| < ε / 3 := by
      simpa [Real.dist_eq] using hN m hm n hn
    rw [Real.dist_eq]
    have htri : |Λ (sub m) φ - Λ (sub n) φ| ≤
        |Λ (sub m) φ - Λ (sub m) (extF j)| + |Λ (sub m) (extF j) - Λ (sub n) (extF j)| +
        |Λ (sub n) (extF j) - Λ (sub n) φ| := by
      calc |Λ (sub m) φ - Λ (sub n) φ| =
          |(Λ (sub m) φ - Λ (sub m) (extF j)) + (Λ (sub m) (extF j) - Λ (sub n) (extF j)) +
            (Λ (sub n) (extF j) - Λ (sub n) φ)| := by ring_nf
        _ ≤ |(Λ (sub m) φ - Λ (sub m) (extF j)) + (Λ (sub m) (extF j) - Λ (sub n) (extF j))| +
            |Λ (sub n) (extF j) - Λ (sub n) φ| := abs_add_le _ _
        _ ≤ _ := by gcongr; exact abs_add_le _ _
    rw [abs_sub_comm (Λ (sub n) (extF j)) (Λ (sub n) φ)] at htri
    linarith
  let μ : (ℂ × ℂ → ℝ) → ℝ := fun φ => limUnder atTop (fun k => Λ (sub k) φ)
  have hlim_all : ∀ φ : ℂ × ℂ → ℝ, Continuous φ → Tendsto (fun k => Λ (sub k) φ) atTop (𝓝 (μ φ)) := by
    intro φ hφ
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy_all φ hφ)
    have heq : μ φ = L := hL.limUnder_eq
    rwa [heq]
  refine ⟨sub, μ, hsub_strict, ?_, ?_, ?_, ?_, ?_, hlim_all⟩
  · intro φ ψ hφ hψ
    have h1 := hlim_all (fun p => φ p + ψ p) (hφ.add hψ)
    have h2 := (hlim_all φ hφ).add (hlim_all ψ hψ)
    have hcongr : (fun k => Λ (sub k) (fun p => φ p + ψ p)) = fun k => Λ (sub k) φ + Λ (sub k) ψ :=
      funext fun k => hadd (sub k) φ ψ hφ hψ
    rw [hcongr] at h1
    exact tendsto_nhds_unique h1 h2
  · intro r φ hφ
    have h1 := hlim_all (fun p => r * φ p) (continuous_const.mul hφ)
    have h2 := (hlim_all φ hφ).const_mul r
    have hcongr : (fun k => Λ (sub k) (fun p => r * φ p)) = fun k => r * Λ (sub k) φ :=
      funext fun k => hsmul (sub k) r φ hφ
    rw [hcongr] at h1
    exact tendsto_nhds_unique h1 h2
  · intro φ hφ hnn
    exact ge_of_tendsto (hlim_all φ hφ) (Eventually.of_forall fun k => hmono (sub k) φ hφ hnn)
  · have h1 := hlim_all (fun _ => 1) continuous_const
    simp_rw [hone] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · intro φ hφ hzero
    have h1 := hlim_all φ hφ
    have h0_seq : ∀ k, Λ (sub k) φ = 0 := fun k => by
      have := hbound (sub k) φ hφ 0 (fun p hp => by simp [hzero p hp])
      exact abs_nonpos_iff.mp this
    simp_rw [h0_seq] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

/-! ### Part 2: Theorem 1.2 Part 1 & Part 2(b) Support Concentration on `𝕋 × {A}` -/

/-- **Theorem 1.2 Part 1 & Part 2(b) Support-Concentration Core (`eq:sharp-asymp`):**
    Suppose `μ : (ℂ × ℂ → ℝ) → ℝ` is a normalized positive linear functional supported on a compact
    set `K ⊆ {(u, v) : ‖v‖ ≤ q * ‖u‖}` (`q > 0`), `‖A‖ = 1`, and for EVERY `δ ∈ (0, 1 / 4)`
    and EVERY continuous `η : ℂ × ℂ → ℝ` with `0 ≤ η ≤ 1`, `η = 1` on `{‖v - A‖ ≤ δ}`, and
    `η = 0` on `{‖v - A‖ ≥ 2 * δ}`, we have:
    `1 ≤ μ (fun p => η p * (max (((1 - 2 * δ) / (4 * q)) ^ 2) (‖p.1‖ ^ 2))⁻¹)`.
    Then:
    (1) **`1 ≤ q`** (Theorem 1.2 Part 1: `liminf d * D_min(d) ≥ 1`), and
    (2) When `q = 1`: **`μ` vanishes on every continuous `φ` that is `≥ 0` on `K` and vanishes on `𝕋 × {A}`**! -/
theorem weak_limit_q_ge_one_and_support_T_A
    {K : Set (ℂ × ℂ)} (hK : IsCompact K) {q : ℝ} (hq : 0 < q) {A : ℂ} (hA : ‖A‖ = 1)
    (hK_cone : ∀ p ∈ K, ‖p.2‖ ≤ q * ‖p.1‖)
    (μ : (ℂ × ℂ → ℝ) → ℝ)
    (hadd : ∀ φ ψ, Continuous φ → Continuous ψ → μ (fun p => φ p + ψ p) = μ φ + μ ψ)
    (hsmul : ∀ (r : ℝ) φ, Continuous φ → μ (fun p => r * φ p) = r * μ φ)
    (hmono : ∀ φ, Continuous φ → (∀ p ∈ K, 0 ≤ φ p) → 0 ≤ μ φ)
    (hone : μ (fun _ => 1) = 1)
    (hlower : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      ∀ η : ℂ × ℂ → ℝ, Continuous η → (∀ p, 0 ≤ η p) → (∀ p, η p ≤ 1) →
        (∀ p, ‖p.2 - A‖ ≤ δ → η p = 1) → (∀ p, 2 * δ ≤ ‖p.2 - A‖ → η p = 0) →
        1 ≤ μ (fun p => η p * (max (((1 - 2 * δ) / (4 * q)) ^ 2) (‖p.1‖ ^ 2))⁻¹)) :
    1 ≤ q ∧
    (q = 1 → ∀ φ : ℂ × ℂ → ℝ, Continuous φ → (∀ p ∈ K, 0 ≤ φ p) →
      (∀ u : ℂ, ‖u‖ = 1 → φ (u, A) = 0) → μ φ = 0) := by
  have hconst : ∀ c : ℝ, μ (fun _ => c) = c := fun c => by
    have h1 := hsmul c (fun _ => 1) continuous_const; simpa [hone] using h1
  have hle_of_le : ∀ φ ψ, Continuous φ → Continuous ψ → (∀ p ∈ K, φ p ≤ ψ p) → μ φ ≤ μ ψ := by
    intro φ ψ hφ hψ hle
    have h1 := hmono (fun p => ψ p + (-1 : ℝ) * φ p) (hψ.add (continuous_const.mul hφ))
      (fun p hp => by linarith [hle p hp])
    rw [hadd ψ (fun p => (-1 : ℝ) * φ p) hψ (continuous_const.mul hφ), hsmul (-1) φ hφ] at h1
    linarith
  -- Construct explicit bump `bump δ p = max 0 (min 1 (2 - ‖p.2 - A‖ / δ))`!
  let bump : ℝ → ℂ × ℂ → ℝ := fun δ p => max 0 (min 1 (2 - ‖p.2 - A‖ / δ))
  have hbump_cont : ∀ δ : ℝ, Continuous (bump δ) := fun δ =>
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_norm.comp (continuous_snd.sub continuous_const)).div_const δ)))
  have hbump_nn : ∀ δ p, 0 ≤ bump δ p := fun δ p => le_max_left _ _
  have hbump_le1 : ∀ δ p, bump δ p ≤ 1 := fun δ p => max_le zero_le_one (min_le_left _ _)
  have hbump_1 : ∀ {δ : ℝ}, 0 < δ → ∀ p, ‖p.2 - A‖ ≤ δ → bump δ p = 1 := fun {δ} hδ p hp => by
    dsimp [bump]; rw [min_eq_left (by linarith [(div_le_one hδ).mpr hp]), max_eq_right zero_le_one]
  have hbump_0 : ∀ {δ : ℝ}, 0 < δ → ∀ p, 2 * δ ≤ ‖p.2 - A‖ → bump δ p = 0 := fun {δ} hδ p hp => by
    have h2 : 2 ≤ ‖p.2 - A‖ / δ := (le_div_iff₀ hδ).mpr hp
    dsimp [bump]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hcont_inv : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 →
      Continuous (fun p : ℂ × ℂ => (max (((1 - 2 * δ) / (4 * q)) ^ 2) (‖p.1‖ ^ 2))⁻¹) := fun {δ} hδ0 hδ1 => by
    have hpos : 0 < ((1 - 2 * δ) / (4 * q)) ^ 2 := sq_pos_of_pos (div_pos (by linarith) (by positivity))
    exact (continuous_const.max ((continuous_norm.comp continuous_fst).pow 2)).inv₀
      (fun p => (lt_of_lt_of_le hpos (le_max_left _ _)).ne')
  -- For EVERY `δ ∈ (0, 1 / 4)` and `p ∈ K`: `bump δ p * (max ... (‖p.1‖²))⁻¹ ≤ (q / (1 - 2 δ))² * bump δ p`!
  have hpt_le : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 4 → ∀ p ∈ K,
      bump δ p * (max (((1 - 2 * δ) / (4 * q)) ^ 2) (‖p.1‖ ^ 2))⁻¹ ≤
        (q / (1 - 2 * δ)) ^ 2 * bump δ p := by
    intro δ hδ0 hδ1 p hpK
    by_cases h2δ : 2 * δ ≤ ‖p.2 - A‖
    · rw [hbump_0 hδ0 p h2δ, zero_mul, mul_zero]
    · push Not at h2δ
      have hp2_ge : 1 - 2 * δ ≤ ‖p.2‖ := by
        have htri := norm_sub_norm_le A p.2; rw [hA, norm_sub_rev] at htri; linarith
      have h1m2δ : 0 < 1 - 2 * δ := by linarith
      have hp1_ge : (1 - 2 * δ) / q ≤ ‖p.1‖ := by rw [div_le_iff₀ hq]; linarith [hK_cone p hpK]
      have hinv_le : (max (((1 - 2 * δ) / (4 * q)) ^ 2) (‖p.1‖ ^ 2))⁻¹ ≤ (q / (1 - 2 * δ)) ^ 2 := by
        have h1 : (q / (1 - 2 * δ)) ^ 2 = (((1 - 2 * δ) / q) ^ 2)⁻¹ := by rw [← inv_pow, inv_div]
        rw [h1]
        exact inv_anti₀ (sq_pos_of_pos (div_pos h1m2δ hq))
          ((pow_le_pow_left₀ (div_pos h1m2δ hq).le hp1_ge 2).trans (le_max_right _ _))
      have hmul := mul_le_mul_of_nonneg_left hinv_le (hbump_nn δ p)
      linarith
  -- Step 1: For EVERY `δ ∈ (0, 1 / 4)`, `1 ≤ (q / (1 - 2 δ)) ^ 2 * μ (bump δ) ≤ (q / (1 - 2 δ)) ^ 2`!
  have hbump_ge : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
      1 ≤ (q / (1 - 2 * δ)) ^ 2 * μ (bump δ) := by
    intro δ hδ0 hδ1
    have hlow := hlower δ hδ0 hδ1 (bump δ) (hbump_cont δ) (hbump_nn δ) (hbump_le1 δ) (hbump_1 hδ0) (hbump_0 hδ0)
    have hup := hle_of_le
      (fun p => bump δ p * (max (((1 - 2 * δ) / (4 * q)) ^ 2) (‖p.1‖ ^ 2))⁻¹)
      (fun p => (q / (1 - 2 * δ)) ^ 2 * bump δ p)
      ((hbump_cont δ).mul (hcont_inv hδ0 hδ1))
      (continuous_const.mul (hbump_cont δ)) (hpt_le hδ0 hδ1)
    rw [hsmul _ (bump δ) (hbump_cont δ)] at hup
    exact hlow.trans hup
  have hq_ge1 : 1 ≤ q := by
    have hle_q2 : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → 1 ≤ (q / (1 - 2 * δ)) ^ 2 := fun δ hδ0 hδ1 => by
      have h1 := hbump_ge δ hδ0 hδ1
      have hμ_le1 : μ (bump δ) ≤ 1 := by
        rw [← hone]; exact hle_of_le (bump δ) (fun _ => 1) (hbump_cont δ) continuous_const (fun p _ => hbump_le1 δ p)
      have hsq_nn : 0 ≤ (q / (1 - 2 * δ)) ^ 2 := sq_nonneg _
      nlinarith
    have hlim : Tendsto (fun δ : ℝ => (q / (1 - 2 * δ)) ^ 2) (𝓝[>] 0) (𝓝 (q ^ 2)) := by
      have h1 : ContinuousAt (fun δ : ℝ => (q / (1 - 2 * δ)) ^ 2) 0 := by
        have hd : ContinuousAt (fun δ : ℝ => 1 - 2 * δ) 0 := (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
        exact (continuousAt_const.div hd (by norm_num)).pow 2
      simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
    have hq2_ge1 : 1 ≤ q ^ 2 :=
      ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))
        fun δ hδ => hle_q2 δ hδ.1 hδ.2)
    nlinarith
  refine ⟨hq_ge1, ?_⟩
  -- Step 2: When `q = 1`, show `μ` vanishes on every continuous `φ ≥ 0` on `K` that vanishes on `𝕋 × {A}`!
  intro hq1 φ hφ hφ_nn hφ_TA
  subst hq1
  by_cases hKne : K.Nonempty
  · obtain ⟨pM, _, hpM⟩ := hK.exists_isMaxOn hKne hφ.continuousOn
    let M : ℝ := max (φ pM) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hφ_leM : ∀ p ∈ K, φ p ≤ M := fun p hp => (hpM hp).trans (le_max_left _ _)
    -- Show `μ φ ≤ ε` for every `ε > 0`!
    have hle_eps : ∀ ε > 0, μ φ ≤ ε := by
      intro ε hε
      -- Since `K ∩ {p | ‖p.1‖ = 1 ∧ p.2 = A}` is compact and `φ = 0` there, there exists `η ∈ (0, 1 / 8)`
      -- such that for EVERY `p ∈ K` with `‖p.2 - A‖ ≤ 2 η` and `|‖p.1‖ - 1| ≤ η`, we have `φ p ≤ ε / 3`!
      have hex_η : ∃ η : ℝ, 0 < η ∧ η < 1 / 8 ∧
          ∀ p ∈ K, ‖p.2 - A‖ ≤ 2 * η → |‖p.1‖ - 1| ≤ η → φ p ≤ ε / 3 := by
        by_contra hnot; push Not at hnot
        have hseq : ∀ k : ℕ, ∃ p ∈ K, ‖p.2 - A‖ ≤ 2 * (1 / ((k : ℝ) + 10)) ∧
            |‖p.1‖ - 1| ≤ 1 / ((k : ℝ) + 10) ∧ ε / 3 < φ p := fun k =>
          hnot (1 / ((k : ℝ) + 10)) (by positivity)
            (by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) k])
        choose p hpK hp2 hp1 hpφ using hseq
        obtain ⟨p₀, hp₀K, τ, hτ_mono, hplim⟩ := hK.tendsto_subseq hpK
        have hinv0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((τ k : ℝ) + 10)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 10)) atTop (𝓝 0) := by
            have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 9)
            exact h0.congr fun n => by dsimp [Function.comp_def]; push_cast; ring_nf
          exact h1.comp hτ_mono.tendsto_atTop
        have hp₀2 : p₀.2 = A := by
          have h1 : Tendsto (fun k => ‖(p (τ k)).2 - A‖) atTop (𝓝 ‖p₀.2 - A‖) :=
            ((continuous_norm.comp (continuous_snd.sub continuous_const)).tendsto p₀).comp hplim
          have h0 : ‖p₀.2 - A‖ ≤ 0 := le_of_tendsto_of_tendsto h1 (by simpa using hinv0.const_mul 2)
            (Eventually.of_forall fun k => hp2 (τ k))
          exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
        have hp₀1 : ‖p₀.1‖ = 1 := by
          have h1 : Tendsto (fun k => |‖(p (τ k)).1‖ - 1|) atTop (𝓝 |‖p₀.1‖ - 1|) :=
            ((continuous_abs.comp ((continuous_norm.comp continuous_fst).sub continuous_const)).tendsto p₀).comp hplim
          have h0 : |‖p₀.1‖ - 1| ≤ 0 := le_of_tendsto_of_tendsto h1 hinv0
            (Eventually.of_forall fun k => hp1 (τ k))
          exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
        have hφ0 : φ p₀ = 0 := by rw [show p₀ = (p₀.1, A) from Prod.ext rfl hp₀2]; exact hφ_TA p₀.1 hp₀1
        have hφlim : Tendsto (fun k => φ (p (τ k))) atTop (𝓝 0) := hφ0 ▸ (hφ.tendsto p₀).comp hplim
        have hge : ε / 3 ≤ 0 := ge_of_tendsto hφlim (Eventually.of_forall fun k => (hpφ (τ k)).le)
        linarith
      rcases hex_η with ⟨η, hη0, hη18, hη_small⟩
      -- Pick `δ ∈ (0, η / 2)` tiny enough that `1 - (1 - 2 δ)²` is tiny (`≤ min (ε / (3 M)) (η² * ε / (12 M))`)!
      -- On `K`:
      --   (a) `μ(1 - bump δ) ≤ 1 - (1 - 2 δ)² ≤ 4 δ` (from `hbump_ge`)!
      --   (b) On `{bump δ > 0} ∩ {‖p.1‖ > 1 + η}`, `(‖p.1‖²)⁻¹ ≤ (1 + η)⁻² ≤ (1 - 2 δ)⁻² - c_η`!
      --       So `bump δ p * ((1 - 2 δ)⁻² - (max ... (‖p.1‖²))⁻¹) ≥ c_η * bump δ p` on `{‖p.1‖ > 1 + η}`!
      --       And `μ(bump δ * ((1 - 2 δ)⁻² - (max ... (‖p.1‖²))⁻¹)) ≤ (1 - 2 δ)⁻² - 1 ≤ 8 δ`!
      --   (c) On `{bump δ > 0} ∩ K`, `‖p.1‖ ≥ ‖p.2‖ ≥ 1 - 2 δ ≥ 1 - η`, so `|‖p.1‖ - 1| > η` forces `‖p.1‖ > 1 + η`!
      let cη : ℝ := 1 - 1 / (1 + η) ^ 2
      have hcη_pos : 0 < cη := by
        dsimp [cη]; rw [sub_pos, div_lt_one (by positivity)]; nlinarith
      let δ : ℝ := min (η / 2) (min (ε / (24 * M)) (cη * ε / (48 * M)))
      have hδ0 : 0 < δ := by dsimp [δ]; positivity
      have hδ_lt_η2 : δ ≤ η / 2 := min_le_left _ _
      have hδ14 : δ < 1 / 4 := by linarith
      -- Pointwise bound on `K`: `φ p ≤ ε / 3 + M * (1 - bump δ p) + (M / cη) * bump δ p * ((1 - 2 δ)⁻² - (max ... (‖p.1‖²))⁻¹)`!
      have hpt_φ : ∀ p ∈ K,
          φ p ≤ ε / 3 + M * (1 - bump δ p) +
            (M / cη) * (bump δ p * ((1 / (1 - 2 * δ)) ^ 2 - (max (((1 - 2 * δ) / (4 * 1)) ^ 2) (‖p.1‖ ^ 2))⁻¹)) := by
        intro p hpK
        have h1m2δ : 0 < 1 - 2 * δ := by linarith
        have hdiff_nn : 0 ≤ bump δ p * ((1 / (1 - 2 * δ)) ^ 2 - (max (((1 - 2 * δ) / (4 * 1)) ^ 2) (‖p.1‖ ^ 2))⁻¹) := by
          have h1 := hpt_le hδ0 hδ14 p hpK; linarith
        have h1mb_nn : 0 ≤ 1 - bump δ p := by linarith [hbump_le1 δ p]
        by_cases h2δ : 2 * δ ≤ ‖p.2 - A‖
        · rw [hbump_0 hδ0 p h2δ, sub_zero, mul_one, zero_mul, mul_zero, add_zero]
          linarith [hφ_leM p hpK]
        · push Not at h2δ
          have hp2_ge : 1 - 2 * δ ≤ ‖p.2‖ := by
            have htri := norm_sub_norm_le A p.2; rw [hA, norm_sub_rev] at htri; linarith
          have hp1_ge : 1 - 2 * δ ≤ ‖p.1‖ := by have := hK_cone p hpK; rw [one_mul] at this; linarith
          by_cases hp1_le : ‖p.1‖ ≤ 1 + η
          · have habs : |‖p.1‖ - 1| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
            have hsm := hη_small p hpK (by linarith) habs
            have hterm2 : 0 ≤ M * (1 - bump δ p) := mul_nonneg hM_pos.le h1mb_nn
            have hterm3 : 0 ≤ (M / cη) * (bump δ p * ((1 / (1 - 2 * δ)) ^ 2 -
                (max (((1 - 2 * δ) / (4 * 1)) ^ 2) (‖p.1‖ ^ 2))⁻¹)) :=
              mul_nonneg (div_nonneg hM_pos.le hcη_pos.le) hdiff_nn
            linarith
          · push Not at hp1_le
            -- `‖p.1‖ > 1 + η`, so `(max ... (‖p.1‖²))⁻¹ ≤ (1 + η)⁻²`, while `(1 - 2 δ)⁻² ≥ 1`, so difference `≥ cη`!
            have hinv_le : (max (((1 - 2 * δ) / (4 * 1)) ^ 2) (‖p.1‖ ^ 2))⁻¹ ≤ 1 / (1 + η) ^ 2 := by
              rw [one_div]
              exact inv_anti₀ (sq_pos_of_pos (by linarith))
                ((pow_le_pow_left₀ (by linarith) hp1_le.le 2).trans (le_max_right _ _))
            have h1_le : 1 ≤ (1 / (1 - 2 * δ)) ^ 2 := by
              have : 1 ≤ 1 / (1 - 2 * δ) := (one_le_div h1m2δ).mpr (by linarith)
              nlinarith
            have hgap : cη ≤ (1 / (1 - 2 * δ)) ^ 2 - (max (((1 - 2 * δ) / (4 * 1)) ^ 2) (‖p.1‖ ^ 2))⁻¹ := by
              dsimp [cη]; linarith
            have hterm3 : M * bump δ p ≤
                (M / cη) * (bump δ p * ((1 / (1 - 2 * δ)) ^ 2 -
                  (max (((1 - 2 * δ) / (4 * 1)) ^ 2) (‖p.1‖ ^ 2))⁻¹)) := by
              have h1 : cη * bump δ p ≤ bump δ p * ((1 / (1 - 2 * δ)) ^ 2 -
                  (max (((1 - 2 * δ) / (4 * 1)) ^ 2) (‖p.1‖ ^ 2))⁻¹) := by
                have := mul_le_mul_of_nonneg_left hgap (hbump_nn δ p); linarith
              have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hM_pos.le hcη_pos.le)
              have h3 : (M / cη) * (cη * bump δ p) = M * bump δ p := by field_simp [hcη_pos.ne']
              linarith
            have hφM := hφ_leM p hpK
            linarith
      -- Apply `μ` monotonicity to `hpt_φ`!
      let ψ₁ : ℂ × ℂ → ℝ := fun p => 1 + (-1 : ℝ) * bump δ p
      let ψ₂ : ℂ × ℂ → ℝ := fun p =>
        ((1 / (1 - 2 * δ)) ^ 2) * bump δ p +
        (-1 : ℝ) * (bump δ p * (max (((1 - 2 * δ) / (4 * 1)) ^ 2) (‖p.1‖ ^ 2))⁻¹)
      have hψ₁_cont : Continuous ψ₁ := continuous_const.add (continuous_const.mul (hbump_cont δ))
      have hψ₂_cont : Continuous ψ₂ :=
        (continuous_const.mul (hbump_cont δ)).add
          (continuous_const.mul ((hbump_cont δ).mul (hcont_inv hδ0 hδ14)))
      have hrhs_cont : Continuous (fun p => (ε / 3 + M * ψ₁ p) + (M / cη) * ψ₂ p) :=
        (continuous_const.add (continuous_const.mul hψ₁_cont)).add (continuous_const.mul hψ₂_cont)
      have hμ_le := hle_of_le φ (fun p => (ε / 3 + M * ψ₁ p) + (M / cη) * ψ₂ p) hφ hrhs_cont
        (fun p hp => by have h1 := hpt_φ p hp; dsimp [ψ₁, ψ₂]; linarith)
      rw [hadd (fun p => ε / 3 + M * ψ₁ p) (fun p => (M / cη) * ψ₂ p)
          (continuous_const.add (continuous_const.mul hψ₁_cont)) (continuous_const.mul hψ₂_cont),
        hadd (fun _ => ε / 3) (fun p => M * ψ₁ p) continuous_const (continuous_const.mul hψ₁_cont),
        hconst (ε / 3), hsmul M ψ₁ hψ₁_cont, hsmul (M / cη) ψ₂ hψ₂_cont] at hμ_le
      -- Evaluate `μ ψ₁ ≤ 4 δ` and `μ ψ₂ ≤ 16 δ`!
      have hμb_ge : (1 - 2 * δ) ^ 2 ≤ μ (bump δ) := by
        have h1 := hbump_ge δ hδ0 hδ14
        rw [one_div, inv_pow] at h1
        have h1m2δ : 0 < 1 - 2 * δ := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_pos_of_pos h1m2δ).le
        rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos h1m2δ).ne', one_mul] at h2
        exact h2
      have hμψ₁ : μ ψ₁ ≤ 4 * δ := by
        dsimp [ψ₁]
        rw [hadd (fun _ => 1) (fun p => (-1 : ℝ) * bump δ p) continuous_const (continuous_const.mul (hbump_cont δ)),
          hone, hsmul (-1) (bump δ) (hbump_cont δ)]
        nlinarith [sq_nonneg δ]
      have hμψ₂ : μ ψ₂ ≤ 16 * δ := by
        dsimp [ψ₂]
        rw [hadd (fun p => ((1 / (1 - 2 * δ)) ^ 2) * bump δ p)
            (fun p => (-1 : ℝ) * (bump δ p * (max (((1 - 2 * δ) / (4 * 1)) ^ 2) (‖p.1‖ ^ 2))⁻¹))
            (continuous_const.mul (hbump_cont δ))
            (continuous_const.mul ((hbump_cont δ).mul (hcont_inv hδ0 hδ14))),
          hsmul _ (bump δ) (hbump_cont δ),
          hsmul (-1) (fun p => bump δ p * (max (((1 - 2 * δ) / (4 * 1)) ^ 2) (‖p.1‖ ^ 2))⁻¹)
            ((hbump_cont δ).mul (hcont_inv hδ0 hδ14))]
        have hlow := hlower δ hδ0 hδ14 (bump δ) (hbump_cont δ) (hbump_nn δ) (hbump_le1 δ) (hbump_1 hδ0) (hbump_0 hδ0)
        have hμb_le1 : μ (bump δ) ≤ 1 := by
          rw [← hone]; exact hle_of_le (bump δ) (fun _ => 1) (hbump_cont δ) continuous_const (fun p _ => hbump_le1 δ p)
        have h1m2δ : 1 / 2 ≤ 1 - 2 * δ := by linarith
        have hsq_le : (1 / (1 - 2 * δ)) ^ 2 - 1 ≤ 16 * δ := by
          have hpos : 0 < (1 - 2 * δ) ^ 2 := sq_pos_of_pos (by linarith)
          rw [div_pow, one_pow, sub_le_iff_le_add, div_le_iff₀ hpos]
          nlinarith
        have h1 : (1 / (1 - 2 * δ)) ^ 2 * μ (bump δ) ≤ (1 / (1 - 2 * δ)) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hμb_le1 (sq_nonneg (1 / (1 - 2 * δ))); linarith
        linarith
      have hterm1 : M * μ ψ₁ ≤ ε / 3 := by
        have hδ1 : δ ≤ ε / (24 * M) := (min_le_right _ _).trans (min_le_left _ _)
        have h1 : 4 * M * δ ≤ ε / 3 := by
          have := (le_div_iff₀ (by positivity : 0 < 24 * M)).mp hδ1; linarith
        nlinarith
      have hterm2 : (M / cη) * μ ψ₂ ≤ ε / 3 := by
        have hδ2 : δ ≤ cη * ε / (48 * M) := (min_le_right _ _).trans (min_le_right _ _)
        have h1 : (M / cη) * (16 * δ) ≤ ε / 3 := by
          have h2 := (le_div_iff₀ (by positivity : 0 < 48 * M)).mp hδ2
          have h3 : (M / cη) * (16 * δ) = (16 * M * δ) / cη := by ring
          rw [h3, div_le_iff₀ hcη_pos]; linarith
        exact (mul_le_mul_of_nonneg_left hμψ₂ (div_nonneg hM_pos.le hcη_pos.le)).trans h1
      linarith
    have hμ_nn : 0 ≤ μ φ := hmono φ hφ hφ_nn
    by_contra hne
    have hpos : 0 < μ φ := lt_of_le_of_ne hμ_nn (Ne.symm hne)
    linarith [hle_eps (μ φ / 2) (half_pos hpos)]
  · -- Empty `K`: `0 ≤ φ` and `0 ≤ -φ` vacuously on `K`, so `μ φ = 0`!
    rw [Set.not_nonempty_iff_eq_empty] at hKne
    have h1 : 0 ≤ μ φ := hmono φ hφ (by simp [hKne])
    have h2 : 0 ≤ μ (fun p => (-1 : ℝ) * φ p) := hmono _ (continuous_const.mul hφ) (by simp [hKne])
    rw [hsmul (-1) φ hφ] at h2
    linarith

/-! ### Part 3: Full-Sequence `empiricalVariance → 0` and `‖empiricalCentroid‖ → 1` -/

/-- **Full-Sequence Empirical Variance & Centroid Rigidity (Theorem 1.2 Part 2(b) end):**
    Suppose normalized degree-`d` polynomials `P d` (`d ≥ 2`) have uniformly bounded rescaled
    critical points `‖c / d‖ ≤ C` and `‖P_d(c)‖ ≤ C` for all `c ∈ criticalCopies (P d)`, and
    along EVERY weakly convergent subsequence `sub k` with limit functional `μ`, there exists
    `u₀ ∈ ℂ` (`‖u₀‖ = 1`) such that `μ (fun p => ‖p.1 - u₀‖ ^ 2) = 0`.
    Then along the FULL sequence:
    `Tendsto (fun d => empiricalVariance (P d)) atTop (𝓝 0)` AND
    `Tendsto (fun d => ‖empiricalCentroid (P d)‖) atTop (𝓝 1)`! -/
theorem full_sequence_variance_and_centroid_of_subseq_pointmass
    (P : ℕ → ℂ[X]) (C : ℝ) (hC : 0 < C)
    (hnorm : ∀ d, 2 ≤ d → IsNormalized d (P d))
    (hbdd : ∀ d, 2 ≤ d → ∀ c ∈ criticalCopies (P d), ‖c / (d : ℂ)‖ ≤ C ∧ ‖(P d).eval c‖ ≤ C)
    (hsub_conc : ∀ (sub : ℕ → ℕ) (μ : (ℂ × ℂ → ℝ) → ℝ), StrictMono sub →
      (∀ φ : ℂ × ℂ → ℝ, Continuous φ →
        Tendsto (fun k =>
          let d := sub k
          (((d - 1 : ℕ) : ℝ)⁻¹) *
            ((criticalCopies (P d)).map (fun c => φ (c / (d : ℂ), (P d).eval c))).sum)
          atTop (𝓝 (μ φ))) →
      ∃ u₀ : ℂ, ‖u₀‖ = 1 ∧ μ (fun p => ‖p.1 - u₀‖ ^ 2) = 0) :
    Tendsto (fun d : ℕ => empiricalVariance (P d)) atTop (𝓝 0) ∧
    Tendsto (fun d : ℕ => ‖empiricalCentroid (P d)‖) atTop (𝓝 1) := by
  let K : Set (ℂ × ℂ) := Metric.closedBall (0 : ℂ) C ×ˢ Metric.closedBall (0 : ℂ) C
  have hK : IsCompact K := (isCompact_closedBall 0 C).prod (isCompact_closedBall 0 C)
  have hKne : K.Nonempty := ⟨(0, 0), mem_closedBall_self hC.le, mem_closedBall_self hC.le⟩
  let emp : ℕ → (ℂ × ℂ → ℝ) → ℝ := fun d φ =>
    (((d - 1 : ℕ) : ℝ)⁻¹) *
      ((criticalCopies (P d)).map (fun c => φ (c / (d : ℂ), (P d).eval c))).sum
  -- Helper: cardinality of `criticalCopies (P d)` is `d - 1` for `d ≥ 2`!
  have hcard_crit : ∀ d, 2 ≤ d → (criticalCopies (P d)).card = d - 1 := fun d hd => by
    have hP := hnorm d hd
    have hP'_ne : (P d).derivative ≠ 0 := by
      intro h0; have := congrArg (fun q : ℂ[X] => q.eval 0) h0; simp [hP.2.2] at this
    have hdeg' : (P d).derivative.natDegree = d - 1 := by
      apply le_antisymm
      · exact (Polynomial.natDegree_derivative_le (P d)).trans (by rw [hP.1])
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, show d - 1 + 1 = d by omega]
        have hP_ne : P d ≠ 0 := fun h0 => by
          have h1 := hP.1; rw [h0, Polynomial.natDegree_zero] at h1; omega
        have hlc : (P d).coeff d ≠ 0 := by
          have h1 : (P d).coeff (P d).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
          rwa [hP.1] at h1
        have hd_c : ((d - 1 : ℕ) : ℂ) + 1 ≠ 0 := by norm_cast
        exact mul_ne_zero hlc hd_c
    have hsp : (P d).derivative.Splits := IsAlgClosed.splits _
    dsimp [criticalCopies]
    rw [hsp.natDegree_eq_card_roots.symm, hdeg']
  -- Show every strictly increasing subsequence `sub : ℕ → ℕ` (with `sub k ≥ 2`) has a further subsequence
  -- along which `empiricalVariance (P (sub (τ k))) → 0` AND `‖empiricalCentroid (P (sub (τ k)))‖ → 1`!
  have hsub_good : ∀ (sub : ℕ → ℕ), StrictMono sub → (∀ k, 2 ≤ sub k) →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        Tendsto (fun k => empiricalVariance (P (sub (τ k)))) atTop (𝓝 0) ∧
        Tendsto (fun k => ‖empiricalCentroid (P (sub (τ k)))‖) atTop (𝓝 1) := by
    intro sub hsub hge2
    have hadd : ∀ n φ ψ, Continuous φ → Continuous ψ →
        emp (sub n) (fun p => φ p + ψ p) = emp (sub n) φ + emp (sub n) ψ := fun n φ ψ _ _ => by
      dsimp [emp]; rw [← mul_add]; congr 1
      have hsum : ∀ M : Multiset ℂ,
          (M.map (fun c => φ (c / (sub n : ℂ), (P (sub n)).eval c) + ψ (c / (sub n : ℂ), (P (sub n)).eval c))).sum =
          (M.map (fun c => φ (c / (sub n : ℂ), (P (sub n)).eval c))).sum +
          (M.map (fun c => ψ (c / (sub n : ℂ), (P (sub n)).eval c))).sum := fun M => by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ih => simp [ih]; ring
      exact hsum _
    have hsmul : ∀ n (r : ℝ) φ, Continuous φ →
        emp (sub n) (fun p => r * φ p) = r * emp (sub n) φ := fun n r φ _ => by
      dsimp [emp]
      have hsum : ∀ M : Multiset ℂ,
          (M.map (fun c => r * φ (c / (sub n : ℂ), (P (sub n)).eval c))).sum =
          r * (M.map (fun c => φ (c / (sub n : ℂ), (P (sub n)).eval c))).sum := fun M => by
        induction M using Multiset.induction_on with
        | empty => simp
        | cons a M ih => simp [ih, mul_add]
      rw [hsum]; ring
    have hmono : ∀ n φ, Continuous φ → (∀ p ∈ K, 0 ≤ φ p) → 0 ≤ emp (sub n) φ := fun n φ _ hnn => by
      dsimp [emp]
      refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Multiset.sum_nonneg fun y hy => ?_)
      rcases Multiset.mem_map.mp hy with ⟨c, hc, rfl⟩
      have hb := hbdd (sub n) (hge2 n) c hc
      exact hnn _ ⟨mem_closedBall_zero_iff.mpr hb.1, mem_closedBall_zero_iff.mpr hb.2⟩
    have hone : ∀ n, emp (sub n) (fun _ => 1) = 1 := fun n => by
      dsimp [emp]
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one, hcard_crit (sub n) (hge2 n)]
      have hpos : (0 : ℝ) < ((sub n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by have := hge2 n; omega)
      exact inv_mul_cancel₀ hpos.ne'
    obtain ⟨τ, μ, hτ_mono, _, _, _, _, _, hlim⟩ :=
      weak_star_compactness_compact hK hKne (fun n => emp (sub n)) hadd hsmul hmono hone
    obtain ⟨u₀, hu₀, hμ0⟩ := hsub_conc (sub ∘ τ) μ (hsub.comp hτ_mono) hlim
    -- Variance identity: `empiricalVariance P ≤ emp d (‖p.1 - u₀‖²)` AND `‖empiricalCentroid P - u₀‖² ≤ emp d (‖p.1 - u₀‖²)`!
    have hvar_le : ∀ d, 2 ≤ d →
        empiricalVariance (P d) ≤ emp d (fun p => ‖p.1 - u₀‖ ^ 2) ∧
        ‖empiricalCentroid (P d) - u₀‖ ^ 2 ≤ emp d (fun p => ‖p.1 - u₀‖ ^ 2) := by
      intro d hd
      set m : ℂ := empiricalCentroid (P d)
      have hcard := hcard_crit d hd
      have hd_deg : (P d).natDegree = d := (hnorm d hd).1
      have hn_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_cne : ((d - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      -- Exact parallel-axis theorem: `emp d ‖p.1 - u₀‖² = empiricalVariance (P d) + ‖m - u₀‖²`!
      have hsum_diff : ((criticalCopies (P d)).map (fun c => c / (d : ℂ) - m)).sum = 0 := by
        have hsub : ∀ M : Multiset ℂ, (M.map (fun c => c / (d : ℂ) - m)).sum =
            (M.map (fun c => c / (d : ℂ))).sum - (M.card : ℂ) * m := fun M => by
          induction M using Multiset.induction_on with
          | empty => simp
          | cons a M ih => simp [ih]; ring
        rw [hsub, hcard]
        dsimp [m, empiricalCentroid]
        rw [hd_deg, ← mul_assoc, mul_inv_cancel₀ hn_cne, one_mul, sub_self]
      have hpar : emp d (fun p => ‖p.1 - u₀‖ ^ 2) = empiricalVariance (P d) + ‖m - u₀‖ ^ 2 := by
        have hterm : ∀ c : ℂ, ‖c / (d : ℂ) - u₀‖ ^ 2 =
            ‖c / (d : ℂ) - m‖ ^ 2 + 2 * (star (m - u₀) * (c / (d : ℂ) - m)).re + ‖m - u₀‖ ^ 2 := fun c => by
          have heq : c / (d : ℂ) - u₀ = (c / (d : ℂ) - m) + (m - u₀) := by ring
          rw [heq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          ring
        have hmap_sum : ∀ M : Multiset ℂ,
            (M.map (fun c => ‖c / (d : ℂ) - u₀‖ ^ 2)).sum =
            (M.map (fun c => ‖c / (d : ℂ) - m‖ ^ 2)).sum +
            2 * (star (m - u₀) * (M.map (fun c => c / (d : ℂ) - m)).sum).re +
            (M.card : ℝ) * ‖m - u₀‖ ^ 2 := fun M => by
          induction M using Multiset.induction_on with
          | empty => simp
          | cons a M ih =>
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one, ih,
              mul_add, Complex.add_re, hterm a]
            ring
        dsimp [emp, empiricalVariance]
        rw [hd_deg, hmap_sum, hsum_diff, mul_zero, Complex.zero_re, mul_zero, add_zero, hcard, mul_add]
        congr 1
        rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      have hvar_nn : 0 ≤ empiricalVariance (P d) := by
        dsimp [empiricalVariance]; rw [hd_deg]
        exact mul_nonneg (inv_nonneg.mpr hn_pos.le) (Multiset.sum_nonneg fun y hy => by
          rcases Multiset.mem_map.mp hy with ⟨_, _, rfl⟩; exact sq_nonneg _)
      exact ⟨by linarith [sq_nonneg ‖m - u₀‖], by linarith⟩
    have hcont_sq : Continuous (fun p : ℂ × ℂ => ‖p.1 - u₀‖ ^ 2) :=
      (continuous_norm.comp (continuous_fst.sub continuous_const)).pow 2
    have hsq_lim : Tendsto (fun k => emp (sub (τ k)) (fun p => ‖p.1 - u₀‖ ^ 2)) atTop (𝓝 0) :=
      hμ0 ▸ hlim _ hcont_sq
    refine ⟨τ, hτ_mono, ?_, ?_⟩
    · refine squeeze_zero (fun k => ?_) (fun k => (hvar_le (sub (τ k)) (hge2 (τ k))).1) hsq_lim
      dsimp [empiricalVariance]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Multiset.sum_nonneg fun y hy => by
        rcases Multiset.mem_map.mp hy with ⟨_, _, rfl⟩; exact sq_nonneg _)
    · have hcent_to_u0 : Tendsto (fun k => empiricalCentroid (P (sub (τ k)))) atTop (𝓝 u₀) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hsq_0 : Tendsto (fun k => ‖empiricalCentroid (P (sub (τ k))) - u₀‖ ^ 2) atTop (𝓝 0) :=
          squeeze_zero (fun _ => sq_nonneg _) (fun k => (hvar_le (sub (τ k)) (hge2 (τ k))).2) hsq_lim
        have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_0
        rw [Real.sqrt_zero] at hrt
        exact hrt.congr (fun k => Real.sqrt_sq (norm_nonneg _))
      simpa [hu₀, Function.comp_def] using (continuous_norm.tendsto u₀).comp hcent_to_u0
  -- Subsequence-to-full-sequence convergence for both `empiricalVariance` and `‖empiricalCentroid‖`!
  constructor
  · rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
    let bad : ℕ → ℕ := Nat.rec (hnot 2).choose (fun _ prev => (hnot (prev + 1)).choose)
    have hbad_strict : StrictMono bad := strictMono_nat_of_lt_succ fun n => by
      change bad n < (hnot (bad n + 1)).choose; have := (hnot (bad n + 1)).choose_spec.1; omega
    have hbad_ge2 : ∀ n, 2 ≤ bad n := fun n => by
      induction n with
      | zero => exact (hnot 2).choose_spec.1
      | succ m ih => exact le_trans ih (hbad_strict (Nat.lt_succ_self m)).le
    have hbad_eps : ∀ n, ε ≤ dist (empiricalVariance (P (bad n))) 0 := fun n => by
      cases n with
      | zero => exact (hnot 2).choose_spec.2
      | succ m => exact (hnot (bad m + 1)).choose_spec.2
    obtain ⟨τ, _, hlim, _⟩ := hsub_good bad hbad_strict hbad_ge2
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ε hε
    exact not_lt_of_ge (hbad_eps (τ M)) (hM M le_rfl)
  · rw [Metric.tendsto_atTop]; intro ε hε; by_contra hnot; push Not at hnot
    let bad : ℕ → ℕ := Nat.rec (hnot 2).choose (fun _ prev => (hnot (prev + 1)).choose)
    have hbad_strict : StrictMono bad := strictMono_nat_of_lt_succ fun n => by
      change bad n < (hnot (bad n + 1)).choose; have := (hnot (bad n + 1)).choose_spec.1; omega
    have hbad_ge2 : ∀ n, 2 ≤ bad n := fun n => by
      induction n with
      | zero => exact (hnot 2).choose_spec.1
      | succ m ih => exact le_trans ih (hbad_strict (Nat.lt_succ_self m)).le
    have hbad_eps : ∀ n, ε ≤ dist ‖empiricalCentroid (P (bad n))‖ 1 := fun n => by
      cases n with
      | zero => exact (hnot 2).choose_spec.2
      | succ m => exact (hnot (bad m + 1)).choose_spec.2
    obtain ⟨τ, _, _, hlim⟩ := hsub_good bad hbad_strict hbad_ge2
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ε hε
    exact not_lt_of_ge (hbad_eps (τ M)) (hM M le_rfl)

end DualSmale.Proofs
end
end