module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ole Christensen, Marzieh Hasannasab,
   Friedrich Philipp, Diana Stoeva, "The mystery of Carleson frames", arXiv:2312.11978,
   https://arxiv.org/abs/2312.11978, DOI: https://doi.org/10.1016/j.acha.2024.101659. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_11978/README.md.
-/

public import Papers.arxiv_2312_11978.Defs

/-!
# Non-Frame Infinite Subsequences of General Hilbert Frames

Formalization of Proposition `81206b` from Section 2 of Ole Christensen, Marzieh Hasannasab,
Friedrich Philipp, and Diana Stoeva, *The mystery of Carleson frames*
(`arXiv:2312.11978`, `main.tex:974-1029`):

* `proposition_81206b`: every frame `{f_k}_{k=1}^∞` in an infinite-dimensional Hilbert space `H`
  admits a strictly monotone subsequence `{f_{g ℓ}}_{ℓ=0}^∞` that is not a frame for `H`.
* `exists_strictMono_not_isHilbertFrame_iff_exists_infinite_subset`: equivalence between the
  strictly monotone subsequence formulation and the infinite index-subset formulation.
* `proposition_81206b_subset`, `proposition_81206b_nat`: infinite subset `I : Set ℕ+` and
  0-based `ℕ → H` formulations.
* `proposition_81206b_witness`: non-vacuity witness on `lp (fun _ : ℕ+ ↦ ℂ) 2`.

All declarations live in `Papers.arxiv_2312_11978` and use only standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2312_11978

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace lp

/-! ### Proposition 81206b: Non-Frame Infinite Subsequences (`main.tex:980-1029`) -/

section Proposition81206b

private lemma exists_infinite_orthonormal_seq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ e : ℕ → H, Orthonormal ℂ e := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ H
  have hw_inf : w.Infinite := by
    intro hw_fin
    have hspan_fin : FiniteDimensional ℂ ↥(Submodule.span ℂ w) :=
      FiniteDimensional.span_of_finite ℂ hw_fin
    have hclosed : IsClosed (Submodule.span ℂ w : Set H) :=
      Submodule.isClosed_of_finiteDimensional (Submodule.span ℂ w)
    have hrange : Set.range (b : w → H) = w := by
      rw [hb]
      exact Subtype.range_coe
    have hdense : (Submodule.span ℂ w).topologicalClosure = ⊤ := by
      rw [← hrange]
      exact b.dense_span
    have htop : Submodule.span ℂ w = ⊤ := by
      have hcl : (Submodule.span ℂ w).topologicalClosure = Submodule.span ℂ w := by
        rw [← SetLike.coe_set_eq, Submodule.topologicalClosure_coe, hclosed.closure_eq]
      rwa [hcl] at hdense
    have htop_fin : FiniteDimensional ℂ ↥(⊤ : Submodule ℂ H) := htop ▸ hspan_fin
    exact hinf (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℂ) (M := H)))
  have hw_orth : Orthonormal ℂ ((↑) : w → H) := by
    rw [← hb]
    exact b.orthonormal
  exact ⟨fun n ↦ (Set.Infinite.natEmbedding w hw_inf n : H),
    hw_orth.comp _ (Set.Infinite.natEmbedding w hw_inf).injective⟩

private lemma exists_tail_sum_le_pnat {g : ℕ+ → ℝ} (hg0 : ∀ m : ℕ+, 0 ≤ g m)
    (hg : Summable g) (Nprev : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ+, Nprev < N ∧ ∑' m : ℕ+, (if N ≤ m then g m else 0) ≤ ε := by
  classical
  have htend : Tendsto (fun s : Finset ℕ+ ↦ ∑ m ∈ s, g m) atTop (𝓝 (∑' m : ℕ+, g m)) :=
    hg.hasSum
  obtain ⟨s₀, hs₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  have hs₀_dist := hs₀ s₀ le_rfl
  rw [Real.dist_eq, abs_sub_lt_iff] at hs₀_dist
  let N : ℕ+ := ((max (Nprev : ℕ) (s₀.sup (fun m : ℕ+ ↦ (m : ℕ)))) + 1).succPNat
  have hN_gt : Nprev < N := by
    change (Nprev : ℕ) < (N : ℕ)
    simp only [N, Nat.succPNat_coe]
    exact Nat.lt_succ_of_le ((le_max_left _ _).trans (Nat.le_succ _))
  have hs₀_lt : ∀ m ∈ s₀, m < N := fun m hm ↦ by
    change (m : ℕ) < (N : ℕ)
    simp only [N, Nat.succPNat_coe]
    have hle : (m : ℕ) ≤ s₀.sup (fun k : ℕ+ ↦ (k : ℕ)) :=
      Finset.le_sup (f := fun k : ℕ+ ↦ (k : ℕ)) hm
    exact Nat.lt_succ_of_le ((hle.trans (le_max_right _ _)).trans (Nat.le_succ _))
  let h : ℕ+ → ℝ := fun m ↦ if N ≤ m then g m else 0
  have hh0 : ∀ m : ℕ+, 0 ≤ h m := fun m ↦ by
    dsimp only [h]
    split_ifs
    · exact hg0 m
    · exact le_rfl
  have hh_le : ∀ m : ℕ+, h m ≤ g m := fun m ↦ by
    dsimp only [h]
    split_ifs
    · exact le_rfl
    · exact hg0 m
  have hh_sum : Summable h := Summable.of_nonneg_of_le hh0 hh_le hg
  refine ⟨N, hN_gt, hh_sum.tsum_le_of_sum_le fun t ↦ ?_⟩
  let t' : Finset ℕ+ := t.filter (N ≤ ·)
  have ht_eq : ∑ m ∈ t, h m = ∑ m ∈ t', g m := (Finset.sum_filter (fun m ↦ N ≤ m) g).symm
  have hdisj : Disjoint s₀ t' := by
    rw [Finset.disjoint_left]
    intro m hms hmt
    have h1 := hs₀_lt m hms
    have h2 : N ≤ m := (Finset.mem_filter.mp hmt).2
    exact (not_lt.mpr h2) h1
  have hsub_le : ∑ m ∈ s₀, g m + ∑ m ∈ t', g m ≤ ∑' m : ℕ+, g m := by
    rw [← Finset.sum_union hdisj]
    exact hg.sum_le_tsum (s₀ ∪ t') fun m _ ↦ hg0 m
  linarith [ht_eq, hs₀_dist.2]

private lemma exists_ortho_finset_inner_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {e : ℕ → H} (he : Orthonormal ℂ e) (u : ℕ → H) (k jprev : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, jprev < j ∧ ∑ i ∈ Finset.range (k + 1), ‖⟪u i, e j⟫_ℂ‖ ^ 2 ≤ ε := by
  have hterm : ∀ i : ℕ, Tendsto (fun j : ℕ ↦ ‖⟪u i, e j⟫_ℂ‖ ^ 2) atTop (𝓝 0) := fun i ↦ by
    have hsum : Summable (fun j : ℕ ↦ ‖⟪e j, u i⟫_ℂ‖ ^ 2) :=
      he.isBesselFamily.summable (u i)
    have htend := hsum.tendsto_atTop_zero
    refine htend.congr fun j ↦ ?_
    rw [norm_inner_symm]
  have hsum_tend_all : ∀ m : ℕ,
      Tendsto (fun j : ℕ ↦ ∑ i ∈ Finset.range m, ‖⟪u i, e j⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simpa only [Finset.sum_range_succ, zero_add] using ih.add (hterm m)
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (hsum_tend_all (k + 1))) ε hε
  refine ⟨max J (jprev + 1), lt_of_lt_of_le (Nat.lt_succ_self jprev) (le_max_right _ _), ?_⟩
  have hdist := hJ (max J (jprev + 1)) (le_max_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hdist
  exact hdist.le

/-- **Proposition `81206b` (`main.tex:980-1029`)**: every frame
`f : ℕ+ → H` in an infinite-dimensional Hilbert space `H` has an infinite subsequence `f ∘ g`
(`g : ℕ → ℕ+`, `StrictMono g`) that is not a frame for `H`. -/
theorem proposition_81206b {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) {f : ℕ+ → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ f A B) :
    ∃ g : ℕ → ℕ+, StrictMono g ∧
      ¬ ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame ℂ (f ∘ g) A' B' := by
  classical
  obtain ⟨e, he⟩ := exists_infinite_orthonormal_seq hinf
  have hf_sum : ∀ j : ℕ, Summable (fun m : ℕ+ ↦ ‖⟪f m, e j⟫_ℂ‖ ^ 2) := fun j ↦
    hf.isBesselFamily.summable (e j)
  have hN0_ex : ∃ N₀ : ℕ+, (1 : ℕ+) < N₀ ∧
      ∑' m : ℕ+, (if N₀ ≤ m then ‖⟪f m, e 0⟫_ℂ‖ ^ 2 else 0) ≤ (1 / 2 : ℝ) ^ (0 + 1) :=
    exists_tail_sum_le_pnat (fun _ ↦ sq_nonneg _) (hf_sum 0) 1 (by norm_num)
  let N0 : ℕ+ := Classical.choose hN0_ex
  let step : (k : ℕ) → (ℕ → ℕ+ × ℕ) → ℕ+ × ℕ := fun k s ↦
    let hj := exists_ortho_finset_inner_le he (fun i ↦ f (s i).1) k (s k).2
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2))
    let jnext := Classical.choose hj
    let hN := exists_tail_sum_le_pnat (fun _ ↦ sq_nonneg _) (hf_sum jnext) (s k).1
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2))
    (Classical.choose hN, jnext)
  let seq : ℕ → (ℕ → ℕ+ × ℕ) := Nat.rec (fun _ ↦ (N0, 0)) fun k s ↦
    fun r ↦ if r = k + 1 then step k s else s r
  have hseq_stable : ∀ (k r : ℕ), r ≤ k → seq k r = seq r r := by
    intro k
    induction k with
    | zero =>
      intro r hr
      have hr0 : r = 0 := Nat.le_zero.mp hr
      subst hr0; rfl
    | succ k ih =>
      intro r hr
      rcases eq_or_lt_of_le hr with rfl | hlt
      · rfl
      · have hrk : r ≤ k := Nat.lt_succ_iff.mp hlt
        change (if r = k + 1 then step k (seq k) else seq k r) = seq r r
        rw [ite_eq_right_iff.mpr (fun habs ↦ absurd habs (by omega)), ih r hrk]
  have hseq_prop : ∀ k : ℕ,
      (∀ i < k, (seq k i).1 < (seq k (i + 1)).1 ∧ (seq k i).2 < (seq k (i + 1)).2) ∧
      (∀ i ≤ k, ∑ r ∈ Finset.range i, ‖⟪f (seq k r).1, e (seq k i).2⟫_ℂ‖ ^ 2 ≤
        (1 / 2 : ℝ) ^ (i + 1)) ∧
      (∀ i ≤ k, ∑' m : ℕ+, (if (seq k i).1 ≤ m then ‖⟪f m, e (seq k i).2⟫_ℂ‖ ^ 2 else 0) ≤
        (1 / 2 : ℝ) ^ (i + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i hi ↦ (Nat.not_lt_zero i hi).elim, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0
        simp only [Finset.range_zero, Finset.sum_empty]
        norm_num
      · have hi0 : i = 0 := Nat.le_zero.mp hi
        subst hi0
        exact (Classical.choose_spec hN0_ex).2
    | succ k ih =>
      obtain ⟨ih_mono, ih_fin, ih_tail⟩ := ih
      have hj_spec := Classical.choose_spec
        (exists_ortho_finset_inner_le he (fun i ↦ f (seq k i).1) k (seq k k).2
          (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2)))
      set jnext := Classical.choose
        (exists_ortho_finset_inner_le he (fun i ↦ f (seq k i).1) k (seq k k).2
          (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2)))
      have hN_spec := Classical.choose_spec
        (exists_tail_sum_le_pnat (fun _ ↦ sq_nonneg _) (hf_sum jnext) (seq k k).1
          (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2)))
      set Nnext := Classical.choose
        (exists_tail_sum_le_pnat (fun _ ↦ sq_nonneg _) (hf_sum jnext) (seq k k).1
          (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2)))
      have hstep_eq : step k (seq k) = (Nnext, jnext) := rfl
      have hsucc_eq : ∀ r : ℕ, seq (k + 1) r =
          if r = k + 1 then (Nnext, jnext) else seq k r := fun r ↦ by
        change (if r = k + 1 then step k (seq k) else seq k r) = _
        rw [hstep_eq]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · rw [hsucc_eq i, hsucc_eq (i + 1),
            ite_eq_right_iff.mpr (fun habs ↦ absurd habs (by omega)),
            ite_eq_right_iff.mpr (fun habs ↦ absurd habs (by omega))]
          exact ih_mono i hik
        · rw [hsucc_eq i, hsucc_eq (i + 1),
            ite_eq_right_iff.mpr (fun habs ↦ absurd habs (by omega))]
          simp only [↓reduceIte]
          exact ⟨hN_spec.1, hj_spec.1⟩
      · rcases Nat.le_succ_iff.mp hi with hik | rfl
        · rw [hsucc_eq i, ite_eq_right_iff.mpr (fun habs ↦ absurd habs (by omega))]
          have hsum_eq : ∑ r ∈ Finset.range i, ‖⟪f (seq (k + 1) r).1, e (seq k i).2⟫_ℂ‖ ^ 2 =
              ∑ r ∈ Finset.range i, ‖⟪f (seq k r).1, e (seq k i).2⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_lt : r < i := Finset.mem_range.mp hr
            rw [hsucc_eq r, ite_eq_right_iff.mpr (fun habs ↦ absurd habs (by omega))]
          rw [hsum_eq]
          exact ih_fin i hik
        · rw [hsucc_eq (k + 1)]
          simp only [↓reduceIte]
          have hsum_eq : ∑ r ∈ Finset.range (k + 1), ‖⟪f (seq (k + 1) r).1, e jnext⟫_ℂ‖ ^ 2 =
              ∑ r ∈ Finset.range (k + 1), ‖⟪f (seq k r).1, e jnext⟫_ℂ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_lt : r < k + 1 := Finset.mem_range.mp hr
            rw [hsucc_eq r, ite_eq_right_iff.mpr (fun habs ↦ absurd habs (by omega))]
          rw [hsum_eq]
          exact hj_spec.2
      · rcases Nat.le_succ_iff.mp hi with hik | rfl
        · rw [hsucc_eq i, ite_eq_right_iff.mpr (fun habs ↦ absurd habs (by omega))]
          exact ih_tail i hik
        · rw [hsucc_eq (k + 1)]
          simp only [↓reduceIte]
          exact hN_spec.2
  let g : ℕ → ℕ+ := fun k ↦ (seq k k).1
  let j : ℕ → ℕ := fun k ↦ (seq k k).2
  have hg_mono : StrictMono g := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have h := (hseq_prop (k + 1)).1 k (Nat.lt_succ_self k)
    rw [hseq_stable (k + 1) k (Nat.le_succ k)] at h
    exact h.1
  have hfin_bd : ∀ k : ℕ,
      ∑ r ∈ Finset.range k, ‖⟪f (g r), e (j k)⟫_ℂ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have h := (hseq_prop k).2.1 k le_rfl
    have hsum_eq : ∑ r ∈ Finset.range k, ‖⟪f (seq k r).1, e (j k)⟫_ℂ‖ ^ 2 =
        ∑ r ∈ Finset.range k, ‖⟪f (g r), e (j k)⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r ≤ k := (Finset.mem_range.mp hr).le
      rw [hseq_stable k r hrk]
    rwa [← hsum_eq]
  have htail_bd : ∀ k : ℕ,
      ∑' m : ℕ+, (if g k ≤ m then ‖⟪f m, e (j k)⟫_ℂ‖ ^ 2 else 0) ≤
        (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ (hseq_prop k).2.2 k le_rfl
  refine ⟨g, hg_mono, ?_⟩
  rintro ⟨A', B', hf'⟩
  obtain ⟨hA', -, hbounds⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf'
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hA' (by norm_num : (1 / 2 : ℝ) < 1)
  have hlow := (hbounds (e (j k))).2.1
  have hsum' : Summable (fun r : ℕ ↦ ‖⟪(f ∘ g) r, e (j k)⟫_ℂ‖ ^ 2) :=
    (hbounds (e (j k))).1
  have he_norm : ‖e (j k)‖ = 1 := he.1 (j k)
  rw [he_norm, one_pow, mul_one] at hlow
  have htail_sum : Summable (fun m : ℕ+ ↦ if g k ≤ m then ‖⟪f m, e (j k)⟫_ℂ‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; exact sq_nonneg _]) (hf_sum (j k))
  have hupper : ∑' r : ℕ, ‖⟪(f ∘ g) r, e (j k)⟫_ℂ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
    refine hsum'.tsum_le_of_sum_le fun s ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not s (· < k)]
    have h1 : ∑ r ∈ s.filter (· < k), ‖⟪(f ∘ g) r, e (j k)⟫_ℂ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      have hsub : s.filter (· < k) ⊆ Finset.range k := fun r hr ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _).trans
        (hfin_bd k)
    have h2 : ∑ r ∈ s.filter (fun r ↦ ¬ r < k), ‖⟪(f ∘ g) r, e (j k)⟫_ℂ‖ ^ 2 ≤
        (1 / 2 : ℝ) ^ (k + 1) := by
      have himg : ∑ r ∈ s.filter (fun r ↦ ¬ r < k), ‖⟪(f ∘ g) r, e (j k)⟫_ℂ‖ ^ 2 =
          ∑ m ∈ (s.filter (fun r ↦ ¬ r < k)).image g,
            (if g k ≤ m then ‖⟪f m, e (j k)⟫_ℂ‖ ^ 2 else 0) := by
        rw [Finset.sum_image (fun a _ b _ hab ↦ hg_mono.injective hab)]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hkr : k ≤ r := not_lt.mp (Finset.mem_filter.mp hr).2
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd (hg_mono.monotone hkr) hnot),
          Function.comp_apply]
      rw [himg]
      exact (htail_sum.sum_le_tsum _ fun _ _ ↦ by split_ifs <;> positivity).trans
        (htail_bd k)
    have hpow_eq : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by
      rw [pow_succ']
      ring
    linarith
  linarith

/-- Equivalence between the strictly monotone subsequence formulation and the infinite index-subset
formulation of Proposition `81206b` for any family `f : ℕ+ → H`. -/
theorem exists_strictMono_not_isHilbertFrame_iff_exists_infinite_subset
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (f : ℕ+ → H) :
    (∃ g : ℕ → ℕ+, StrictMono g ∧
        ¬ ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 (f ∘ g) A' B') ↔
      (∃ I : Set ℕ+, I.Infinite ∧
        ¬ ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 (fun k : I ↦ f k.1) A' B') := by
  classical
  constructor
  · rintro ⟨g, hg_mono, hnot⟩
    refine ⟨Set.range g, Set.infinite_range_of_injective hg_mono.injective, ?_⟩
    let σ : ℕ ≃ Set.range g := Equiv.ofInjective g hg_mono.injective
    have hcomp : (fun k : Set.range g ↦ f k.1) ∘ σ = f ∘ g := funext fun _ ↦ rfl
    rintro ⟨A', B', hframe⟩
    refine hnot ⟨A', B', ?_⟩
    rw [← hcomp]
    exact (InnerProductSpace.isHilbertFrame_comp_equiv_iff σ).mpr hframe
  · rintro ⟨I, hI, hnot⟩
    let s : Set ℕ := ((↑) : ℕ+ → ℕ) '' I
    have hs : s.Infinite := hI.image fun _ _ _ _ h ↦ PNat.coe_injective h
    have : Infinite s := hs.to_subtype
    let emb : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet s
    have hemb_range : Set.range emb = s := Nat.orderEmbeddingOfSet_range s
    have hemb_mem : ∀ n : ℕ, emb n ∈ s := fun n ↦ hemb_range ▸ Set.mem_range_self n
    let g : ℕ → ℕ+ := fun n ↦ ⟨emb n, by
      obtain ⟨m, _, hm⟩ := hemb_mem n
      rw [← hm]
      exact m.pos⟩
    have hg_mono : StrictMono g := fun m n hmn ↦ by
      change (g m : ℕ) < (g n : ℕ)
      exact emb.strictMono hmn
    have hg_mem : ∀ n : ℕ, g n ∈ I := fun n ↦ by
      obtain ⟨m, hmI, hm⟩ := hemb_mem n
      have hmg : m = g n := PNat.coe_injective hm
      rwa [← hmg]
    have hg_surj : Function.Surjective (fun n : ℕ ↦ (⟨g n, hg_mem n⟩ : I)) := by
      rintro ⟨m, hmI⟩
      have hm_s : (m : ℕ) ∈ s := ⟨m, hmI, rfl⟩
      have hm_rng : (m : ℕ) ∈ Set.range emb := hemb_range.symm ▸ hm_s
      obtain ⟨n, hn⟩ := hm_rng
      refine ⟨n, Subtype.ext (PNat.coe_injective hn)⟩
    let σ : ℕ ≃ I := Equiv.ofBijective (fun n : ℕ ↦ (⟨g n, hg_mem n⟩ : I))
      ⟨fun _ _ h ↦ hg_mono.injective (congrArg Subtype.val h), hg_surj⟩
    have hcomp : (fun k : I ↦ f k.1) ∘ σ = f ∘ g := funext fun _ ↦ rfl
    refine ⟨g, hg_mono, ?_⟩
    rintro ⟨A', B', hframe⟩
    refine hnot ⟨A', B', ?_⟩
    rw [← hcomp] at hframe
    exact (InnerProductSpace.isHilbertFrame_comp_equiv_iff σ).mp hframe

/-- **Proposition `81206b` (infinite subset form, `main.tex:980-981`)**: every frame
`f : ℕ+ → H` in an infinite-dimensional Hilbert space `H` admits an infinite subset `I : Set ℕ+`
such that `{f k}_{k ∈ I}` is not a frame for `H`. -/
theorem proposition_81206b_subset {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) {f : ℕ+ → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ f A B) :
    ∃ I : Set ℕ+, I.Infinite ∧
      ¬ ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame ℂ (fun k : I ↦ f k.1) A' B' :=
  (exists_strictMono_not_isHilbertFrame_iff_exists_infinite_subset f).mp
    (proposition_81206b hinf hf)

/-- **Proposition `81206b` (0-based `ℕ → H` variant, `main.tex:980-981`)**: every frame
`f : ℕ → H` in an infinite-dimensional Hilbert space `H` admits an infinite subsequence `f ∘ g`
(`g : ℕ → ℕ`, `StrictMono g`) that is not a frame for `H`. -/
theorem proposition_81206b_nat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) {f : ℕ → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ f A B) :
    ∃ g : ℕ → ℕ, StrictMono g ∧
      ¬ ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame ℂ (f ∘ g) A' B' := by
  let f' : ℕ+ → H := f ∘ Equiv.pnatEquivNat
  have hf' : InnerProductSpace.IsHilbertFrame ℂ f' A B :=
    (InnerProductSpace.isHilbertFrame_comp_equiv_iff Equiv.pnatEquivNat).mpr hf
  obtain ⟨g', hg'_mono, hnot⟩ := proposition_81206b hinf hf'
  let g : ℕ → ℕ := Equiv.pnatEquivNat ∘ g'
  have hg_mono : StrictMono g := fun m n hmn ↦ by
    have hlt : (g' m : ℕ) < (g' n : ℕ) := hg'_mono hmn
    simp only [g, Function.comp_apply, Equiv.pnatEquivNat_apply, PNat.natPred]
    have hm_pos : 1 ≤ (g' m : ℕ) := (g' m).pos
    omega
  exact ⟨g, hg_mono, hnot⟩

/-- Non-vacuity witness for Proposition `81206b` on `ℓ²(ℕ+, ℂ)`: `lp (fun _ : ℕ+ ↦ ℂ) 2` is
infinite-dimensional, the canonical orthonormal basis `k ↦ lp.single 2 k (1 : ℂ)` forms a
`(1, 1)`-Hilbert frame, and Proposition `81206b` yields an infinite non-frame subsequence. -/
theorem proposition_81206b_witness :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ+ ↦ ℂ) 2) ∧
      InnerProductSpace.IsHilbertFrame ℂ (fun k : ℕ+ ↦ lp.single 2 k (1 : ℂ)) 1 1 ∧
      ∃ g : ℕ → ℕ+, StrictMono g ∧
        ¬ ∃ A' B' : ℝ, InnerProductSpace.IsHilbertFrame ℂ
          ((fun k : ℕ+ ↦ lp.single 2 k (1 : ℂ)) ∘ g) A' B' := by
  let e : ℕ+ → lp (fun _ : ℕ+ ↦ ℂ) 2 := fun k ↦ lp.single 2 k (1 : ℂ)
  have he_orth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro k m
    rw [lp.inner_single_left, lp.single_apply]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm]
  have hinf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ+ ↦ ℂ) 2) := fun hfin ↦
    Module.Finite.not_linearIndependent_of_infinite e he_orth.linearIndependent
  have hframe : InnerProductSpace.IsHilbertFrame ℂ e 1 1 := by
    refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : Summable (fun k : ℕ+ ↦ ‖(x : ℕ+ → ℂ) k‖ ^ 2) := by
      simpa only [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
    have htsum : (∑' k : ℕ+, ‖(x : ℕ+ → ℂ) k‖ ^ 2) = ‖x‖ ^ 2 := by
      have hn := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) x
      simpa only [h2, Real.rpow_two] using hn.tsum_eq
    have hinner : ∀ k : ℕ+, ‖⟪e k, x⟫_ℂ‖ ^ 2 = ‖(x : ℕ+ → ℂ) k‖ ^ 2 := fun k ↦ by
      rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    simp_rw [hinner]
    exact ⟨hsum, by rw [htsum, one_mul], by rw [htsum, one_mul]⟩
  exact ⟨hinf, hframe, proposition_81206b hinf hframe⟩

end Proposition81206b

end Papers.arxiv_2312_11978
