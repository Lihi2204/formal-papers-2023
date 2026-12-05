module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafa{\l} Filip\'ow, Krzysztof Kowitz, Adam
   Kwela, Jacek Tryba, "New Hindman spaces", arXiv:2308.14396 (v1),
   https://arxiv.org/abs/2308.14396 (DOI: https://doi.org/10.1090/proc/15720). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14396.KatetovConstruction

/-!
# Non-Katětov Reduction of the Summable Ideal to the Hindman Ideal and Flašková's Question

This module proves unconditionally in ZFC that the summable ideal $\mathcal{I}_{1/n}$
(`summableIdeal`) is not below the Hindman ideal $\mathcal{H}$
(`hindmanIdeal`) in the Katětov preorder (`IsKatetovLE`), and combines this
combinatorial separation with the transfinite construction from
`Papers.arxiv_2308_14396.KatetovConstruction` to construct, under the Continuum Hypothesis
(`Cardinal.ContinuumHypothesis`), a $T_1$ separable Hindman space that is not an
$\mathcal{I}_{1/n}$-space (answering Jana Flašková's question).

Given any function $f : \mathbb{N} \to \mathbb{N}$ whose preimages of finite intervals belong to
$\mathcal{H}$, we first extract a very sparse infinite set $D = \{d_0 < d_1 < \cdots\}$ whose
IP-tails $\mathrm{FS}(D \setminus \{0, \dots, d_n - 1\})$ avoid $f^{-1}[\{0, \dots, 4^{n+1}\}]$.
Using the very-sparse tail-inclusion lemma (`IsVerySparseFS.exists_finiteSums_sdiff_subset`)
and binary partition regularity of IP-sets (`Infinite.exists_infinite_finiteSums_subset_sdiff`),
we inductively build a superincreasing sequence $X = \{x_0 < x_1 < \cdots\}$, nested infinite sets
$D_n$ with $\mathrm{FS}(D_n) \subseteq \mathrm{FS}(D)$, and boolean book-keeping maps $g_n$ on
$\mathrm{FS}(\{x_0, \dots, x_{n-1}\})$ controlling $f$ on all translates $y + \mathrm{FS}(D_n)$.
The resulting IP-set $\mathrm{FS}(X) \notin \mathcal{H}$ satisfies
$\sum_{i \in f[\mathrm{FS}(X)]} \frac{1}{i + 1} \le 2$, so $f[\mathrm{FS}(X)] \in \mathcal{I}_{1/n}$
while $f^{-1}[f[\mathrm{FS}(X)]] \notin \mathcal{H}$.

As an immediate consequence, `summableIdeal` provides an explicit ZFC witness of a free
$F_\sigma$ ideal on $\mathbb{N}$ that is not Katětov-below `hindmanIdeal`, contrasting
with the Folkman ideal `folkmanIdeal`
(`isKatetovLE_folkmanIdeal_hindmanIdeal`), and under `CH` yields a Hindman space that
is not an $\mathcal{I}_{1/n}$-space.

## Main declarations

- `not_isKatetovLE_summableIdeal_hindmanIdeal`:
  `¬ IsKatetovLE summableIdeal hindmanIdeal` ($\mathcal{I}_{1/n} \not\le_K \mathcal{H}$).
- `not_exists_preimage_mem_hindmanIdeal_of_mem_summableIdeal`:
  explicit function-form non-existence `¬ ∃ f : ℕ → ℕ, ∀ A ∈ summableIdeal, f ⁻¹' A ∈ hindmanIdeal`.
- `not_summableIdeal_le_hindmanIdeal`:
  `¬ summableIdeal ≤ hindmanIdeal` ($\mathcal{I}_{1/n} \not\subseteq \mathcal{H}$).
- `exists_isFSigmaIdeal_not_isKatetovLE_hindmanIdeal`:
  existence of a free $F_\sigma$ ideal on $\mathbb{N}$ that is not Katětov-below `hindmanIdeal`.
- `exists_t1_separable_isHindmanSpace_not_summableIdeal`:
  under `Cardinal.ContinuumHypothesis`, existence of a $T_1$ separable Hindman space with unique
  sequential and IP-limits that is not a `summableIdeal`-space.
- `exists_isHindmanSpace_not_summableIdeal`:
  under `Cardinal.ContinuumHypothesis`, existence of a Hindman space that is not a
  `summableIdeal`-space.

## Source correspondence

Corresponds to `paper.tex`, Abstract item 2 (lines 159–160),
Section 1 overview (lines 218–220), and Section 3 (lines 625–833):
- Introductory motivation (lines 625–628): existence of a free $F_\sigma$ ideal not below
  $\mathcal{H}$ in the Katětov order
  (`exists_isFSigmaIdeal_not_isKatetovLE_hindmanIdeal`).
- Theorem 3.2, part (1), and its complete proof (lines 644–833):
  `not_isKatetovLE_summableIdeal_hindmanIdeal`,
  `not_exists_preimage_mem_hindmanIdeal_of_mem_summableIdeal`, and
  `not_summableIdeal_le_hindmanIdeal` (using
  `IsVerySparseFS.exists_finiteSums_sdiff_subset` for
  Lemma 3.1 at lines 630–642).
- Theorem 3.2, part (2), answering Jana Flašková's question under `CH`
  (lines 159–160, 648–654):
  `exists_t1_separable_isHindmanSpace_not_summableIdeal` and
  `exists_isHindmanSpace_not_summableIdeal`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2308_14396

/-! ### 1. Finite-set nonempty sums and Hindman-ideal finite unions -/

private def finsetFiniteSums (S : Finset ℕ) : Finset ℕ :=
  (S.powerset.filter Finset.Nonempty).image fun F ↦ ∑ u ∈ F, u

private lemma mem_finsetFiniteSums_iff {S : Finset ℕ} {y : ℕ} :
    y ∈ finsetFiniteSums S ↔ ∃ F : Finset ℕ, F.Nonempty ∧ F ⊆ S ∧ ∑ u ∈ F, u = y := by
  simp only [finsetFiniteSums, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun ⟨F, ⟨hFS, hne⟩, hsum⟩ ↦ ⟨F, hne, hFS, hsum⟩,
    fun ⟨F, hne, hFS, hsum⟩ ↦ ⟨F, ⟨hFS, hne⟩, hsum⟩⟩

private lemma finsetFiniteSums_mono {S₁ S₂ : Finset ℕ} (h : S₁ ⊆ S₂) :
    finsetFiniteSums S₁ ⊆ finsetFiniteSums S₂ := by
  intro y hy
  rcases mem_finsetFiniteSums_iff.mp hy with ⟨F, hne, hFS₁, hsum⟩
  exact mem_finsetFiniteSums_iff.mpr ⟨F, hne, hFS₁.trans h, hsum⟩

private lemma finsetFiniteSums_empty : finsetFiniteSums ∅ = ∅ := by
  ext y
  simp [mem_finsetFiniteSums_iff]

private lemma finsetFiniteSums_singleton (x : ℕ) : finsetFiniteSums {x} = {x} := by
  ext y
  rw [mem_finsetFiniteSums_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨F, hne, hFx, rfl⟩
    rcases Finset.subset_singleton_iff.mp hFx with rfl | rfl
    · exact absurd rfl hne.ne_empty
    · simp
  · rintro rfl
    exact ⟨{y}, Finset.singleton_nonempty y, Finset.Subset.refl _, by simp⟩

private lemma finsetFiniteSums_insert {P : Finset ℕ} {x : ℕ} (hxP : x ∉ P) :
    finsetFiniteSums (insert x P) =
      finsetFiniteSums P ∪ insert x ((finsetFiniteSums P).image (· + x)) := by
  ext u
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, mem_finsetFiniteSums_iff]
  constructor
  · rintro ⟨F, hne, hFsub, rfl⟩
    by_cases hxF : x ∈ F
    · let F' := F.erase x
      have hF'P : F' ⊆ P := fun z hz ↦ by
        rcases Finset.mem_insert.mp (hFsub (Finset.mem_of_mem_erase hz)) with rfl | hzP
        · exact absurd rfl (Finset.ne_of_mem_erase hz)
        · exact hzP
      have hsum : ∑ z ∈ F, z = (∑ z ∈ F', z) + x := by
        rw [← Finset.add_sum_erase F (fun z ↦ z) hxF, add_comm]
      rw [hsum]
      by_cases hF'ne : F'.Nonempty
      · exact Or.inr (Or.inr ⟨∑ z ∈ F', z, ⟨F', hF'ne, hF'P, rfl⟩, rfl⟩)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF'ne, Finset.sum_empty, zero_add]
        exact Or.inr (Or.inl rfl)
    · refine Or.inl ⟨F, hne, fun z hz ↦ ?_, rfl⟩
      rcases Finset.mem_insert.mp (hFsub hz) with rfl | hzP
      · exact absurd hz hxF
      · exact hzP
  · rintro (⟨F, hne, hFP, rfl⟩ | rfl | ⟨y, ⟨F, hne, hFP, rfl⟩, rfl⟩)
    · exact ⟨F, hne, hFP.trans (Finset.subset_insert x P), rfl⟩
    · exact ⟨{u}, Finset.singleton_nonempty u,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self u P), by simp⟩
    · have hxF : x ∉ F := fun hmem ↦ hxP (hFP hmem)
      refine ⟨insert x F, Finset.insert_nonempty x F, Finset.insert_subset_insert x hFP, ?_⟩
      rw [Finset.sum_insert hxF, add_comm]

private lemma card_finsetFiniteSums_add_one_le (S : Finset ℕ) :
    (finsetFiniteSums S).card + 1 ≤ 2 ^ S.card := by
  have hsub : S.powerset.filter Finset.Nonempty ⊆ S.powerset.erase ∅ := fun F hF ↦ by
    rcases Finset.mem_filter.mp hF with ⟨hpow, hne⟩
    exact Finset.mem_erase.mpr ⟨hne.ne_empty, hpow⟩
  have hcard_le : (finsetFiniteSums S).card ≤ (S.powerset.erase ∅).card :=
    Finset.card_image_le.trans (Finset.card_le_card hsub)
  have herase : (S.powerset.erase ∅).card + 1 = 2 ^ S.card := by
    rw [Finset.card_erase_add_one (Finset.empty_mem_powerset S), Finset.card_powerset]
  omega

private lemma mem_hindmanIdeal_biUnion_finset {ι : Type*} (s : Finset ι) {A : ι → Set ℕ}
    (hA : ∀ i ∈ s, A i ∈ hindmanIdeal) : (⋃ i ∈ s, A i) ∈ hindmanIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hindmanIdeal.bot_mem
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact hindmanIdeal.sup_mem (hA a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-! ### 2. Initial very sparse set and candidate stabilization lemmas -/

private lemma exists_initial_verySparse_enum {f : ℕ → ℕ}
    (hf_fin : ∀ M : ℕ, f ⁻¹' (Set.Iic M) ∈ hindmanIdeal) (a : ℕ → ℕ) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ 0 < d 0 ∧ IsVerySparseFS (Set.range d) ∧
      ∀ n : ℕ, Disjoint (finiteSums ((Set.range d) \ Set.Iio (d n))) (f ⁻¹' (Set.Iic (a n))) := by
  obtain ⟨D_raw, hD_raw_inf, -, hdisj_raw⟩ :=
    Infinite.exists_infinite_finiteSums_disjoint_of_mem_hindmanIdeal Set.infinite_univ
      (fun n ↦ hf_fin (a n))
  choose k_init hk_init using hdisj_raw
  obtain ⟨D_vs, hD_vs_sub, hD_vs⟩ := Infinite.exists_subset_isVerySparseFS hD_raw_inf
  have hvs_inf : D_vs.Infinite := hD_vs.infinite
  let d : ℕ → ℕ := Nat.rec
    (hvs_inf.exists_gt (k_init 0)).choose
    (fun n prev ↦ (hvs_inf.exists_gt (max prev (k_init (n + 1)))).choose)
  have hd_mem : ∀ n, d n ∈ D_vs := fun n ↦ by
    cases n with
    | zero => exact (hvs_inf.exists_gt (k_init 0)).choose_spec.1
    | succ n => exact (hvs_inf.exists_gt (max (d n) (k_init (n + 1)))).choose_spec.1
  have hd0_gt : k_init 0 < d 0 := (hvs_inf.exists_gt (k_init 0)).choose_spec.2
  have hd_step : ∀ n, max (d n) (k_init (n + 1)) < d (n + 1) :=
    fun n ↦ (hvs_inf.exists_gt (max (d n) (k_init (n + 1)))).choose_spec.2
  have hd_mono : StrictMono d := strictMono_nat_of_lt_succ fun n ↦
    (le_max_left _ _).trans_lt (hd_step n)
  have hk_lt_d : ∀ n, k_init n < d n := fun n ↦ by
    cases n with
    | zero => exact hd0_gt
    | succ n => exact (le_max_right _ _).trans_lt (hd_step n)
  have hrange_sub_vs : Set.range d ⊆ D_vs := by
    rintro _ ⟨n, rfl⟩
    exact hd_mem n
  have hrange_vs : IsVerySparseFS (Set.range d) :=
    hD_vs.subset_of_infinite hrange_sub_vs (Set.infinite_range_of_injective hd_mono.injective)
  refine ⟨d, hd_mono, Nat.zero_le (k_init 0) |>.trans_lt hd0_gt, hrange_vs, fun n ↦ ?_⟩
  refine (hk_init n).mono_left (finiteSums_mono fun z hz ↦ ?_)
  refine ⟨hD_vs_sub (hrange_sub_vs hz.1), fun hlt ↦ hz.2 ?_⟩
  exact hlt.trans (hk_lt_d n)

private lemma exists_single_candidate_step (f : ℕ → ℕ) (bound t : ℕ) {E : Set ℕ}
    (hE : E.Infinite) :
    ∃ (E' : Set ℕ) (b : Bool),
      E'.Infinite ∧ finiteSums E' ⊆ finiteSums E ∧
      (b = true → ∀ z ∈ finiteSums E', bound < f (t + z)) ∧
      (b = false → ∃ c : ℕ, ∀ z ∈ finiteSums E', f (t + z) = c) := by
  by_cases hcase1 : ∃ c : ℕ, ∃ C : Set ℕ,
      C.Infinite ∧ finiteSums C ⊆ finiteSums E ∧ ∀ z ∈ finiteSums C, f (t + z) = c
  · rcases hcase1 with ⟨c, C, hC_inf, hCE, hconst⟩
    exact ⟨C, false, hC_inf, hCE, by simp, fun _ ↦ ⟨c, hconst⟩⟩
  · have hsingle_mem : ∀ c : ℕ, (finiteSums E ∩ {z : ℕ | f (t + z) = c}) ∈ hindmanIdeal := by
      intro c
      rw [mem_hindmanIdeal_iff, isIPSet_iff]
      rintro ⟨C, hC_inf, hC_sub⟩
      exact hcase1 ⟨c, C, hC_inf, fun z hz ↦ (hC_sub hz).1, fun z hz ↦ (hC_sub hz).2⟩
    let B : Set ℕ := finiteSums E ∩ {z : ℕ | f (t + z) ≤ bound}
    have hB_eq : B = ⋃ c ∈ Finset.range (bound + 1), (finiteSums E ∩ {z : ℕ | f (t + z) = c}) := by
      ext z
      simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
        Nat.lt_succ_iff]
      exact ⟨fun ⟨hz, hle⟩ ↦ ⟨f (t + z), hle, hz, rfl⟩,
        fun ⟨c, hle, hz, hfc⟩ ↦ ⟨hz, hfc.trans_le hle⟩⟩
    have hB_not_ip : ¬ IsIPSet B := by
      rw [← mem_hindmanIdeal_iff, hB_eq]
      exact mem_hindmanIdeal_biUnion_finset (Finset.range (bound + 1)) fun c _ ↦ hsingle_mem c
    obtain ⟨E', hE'_inf, hE'_sub⟩ := Infinite.exists_infinite_finiteSums_subset_sdiff hE hB_not_ip
    refine ⟨E', true, hE'_inf, fun z hz ↦ (hE'_sub hz).1, fun _ z hz ↦ ?_, by simp⟩
    rcases hE'_sub hz with ⟨hzE, hznotB⟩
    exact Nat.lt_of_not_ge fun hle ↦ hznotB ⟨hzE, hle⟩

private lemma exists_refinement_on_finset (f : ℕ → ℕ) (bound : ℕ) (T : Finset ℕ) {E₀ : Set ℕ}
    (hE₀ : E₀.Infinite) :
    ∃ (E : Set ℕ) (h : ℕ → Bool),
      E.Infinite ∧ finiteSums E ⊆ finiteSums E₀ ∧
      (∀ t ∈ T, h t = true → ∀ z ∈ finiteSums E, bound < f (t + z)) ∧
      (∀ t ∈ T, h t = false → ∃ c : ℕ, ∀ z ∈ finiteSums E, f (t + z) = c) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨E₀, fun _ ↦ false, hE₀, Set.Subset.rfl, by simp, by simp⟩
  | insert t₀ S ht₀ ih =>
    obtain ⟨E₁, h₁, hE₁_inf, hE₁_sub, hh₁_true, hh₁_false⟩ := ih
    obtain ⟨E₂, b₀, hE₂_inf, hE₂_sub, hb₀_true, hb₀_false⟩ :=
      exists_single_candidate_step f bound t₀ hE₁_inf
    let h₂ : ℕ → Bool := fun t ↦ if t = t₀ then b₀ else h₁ t
    refine ⟨E₂, h₂, hE₂_inf, hE₂_sub.trans hE₁_sub, ?_, ?_⟩
    · intro t ht htrue z hz
      rcases Finset.mem_insert.mp ht with rfl | htS
      · simp only [h₂, ↓reduceIte] at htrue
        exact hb₀_true htrue z hz
      · have hne : t ≠ t₀ := fun heq ↦ ht₀ (heq ▸ htS)
        simp only [h₂, hne, ↓reduceIte] at htrue
        exact hh₁_true t htS htrue z (hE₂_sub hz)
    · intro t ht hfalse
      rcases Finset.mem_insert.mp ht with rfl | htS
      · simp only [h₂, ↓reduceIte] at hfalse
        exact hb₀_false hfalse
      · have hne : t ≠ t₀ := fun heq ↦ ht₀ (heq ▸ htS)
        simp only [h₂, hne, ↓reduceIte] at hfalse
        rcases hh₁_false t htS hfalse with ⟨c, hc⟩
        exact ⟨c, fun z hz ↦ hc z (hE₂_sub hz)⟩

/-! ### 3. Superincreasing inductive construction of `x_n`, `D_n`, and `g_n` -/

private def thresholdSeq (n : ℕ) : ℕ := 4 ^ (n + 1)

private lemma thresholdSeq_mono {m n : ℕ} (h : m ≤ n) : thresholdSeq m ≤ thresholdSeq n :=
  Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right h 1)

private def IsStageValid (f d : ℕ → ℕ) (m : ℕ)
    (q : Finset ℕ × ℕ × Set ℕ × (ℕ → Bool)) : Prop :=
  let P := q.1
  let x := q.2.1
  let D_set := q.2.2.1
  let g := q.2.2.2
  ∑ u ∈ P, u < x ∧
  D_set.Infinite ∧
  finiteSums D_set ⊆ finiteSums (Set.range d) ∧
  x ∈ D_set ∧
  Disjoint (finiteSums (D_set \ Set.Iio x)) (f ⁻¹' (Set.Iic (thresholdSeq m))) ∧
  (∀ y ∈ finsetFiniteSums P, g y = true →
    ∀ z ∈ finiteSums D_set, thresholdSeq m < f (y + z)) ∧
  (∀ y ∈ finsetFiniteSums P, g y = false →
    ∃ c : ℕ, (c ∈ (finsetFiniteSums P).image f ∨ (0 < m ∧ thresholdSeq (m - 1) < c)) ∧
      ∀ z ∈ finiteSums D_set, f (y + z) = c)

private lemma isStageValid_zero {f d : ℕ → ℕ} (hd0 : 0 < d 0)
    (hVS : IsVerySparseFS (Set.range d))
    (hd_disj0 : Disjoint (finiteSums ((Set.range d) \ Set.Iio (d 0)))
      (f ⁻¹' (Set.Iic (thresholdSeq 0)))) :
    IsStageValid f d 0 (∅, d 0, Set.range d, fun _ ↦ false) := by
  refine ⟨by simpa using hd0, hVS.infinite, Set.Subset.rfl, ⟨0, rfl⟩, hd_disj0, ?_, ?_⟩
  · simp [finsetFiniteSums_empty]
  · simp [finsetFiniteSums_empty]

private lemma exists_next_stage {f d : ℕ → ℕ} {m : ℕ} {q : Finset ℕ × ℕ × Set ℕ × (ℕ → Bool)}
    (hVS : IsVerySparseFS (Set.range d))
    (hd_disj : Disjoint (finiteSums ((Set.range d) \ Set.Iio (d (m + 1))))
      (f ⁻¹' (Set.Iic (thresholdSeq (m + 1)))))
    (hq : IsStageValid f d m q) :
    ∃ (x' : ℕ) (D_set' : Set ℕ) (g' : ℕ → Bool),
      IsStageValid f d (m + 1) (insert q.2.1 q.1, x', D_set', g') := by
  classical
  rcases q with ⟨P, x, D_set, g⟩
  rcases hq with ⟨hx_gt, hD_inf, hD_sub, hx_mem, hD_disj, hg_true, hg_false⟩
  have hxP : x ∉ P := fun hx_in ↦
    lt_irrefl x ((Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx_in).trans_lt hx_gt)
  let E₀ : Set ℕ := D_set \ Set.Iic x
  have hE₀_inf : E₀.Infinite := hD_inf.sdiff (Set.finite_Iic x)
  have hE₀_sub_Dset : finiteSums E₀ ⊆ finiteSums D_set := finiteSums_mono Set.sdiff_subset
  let P_true : Finset ℕ := (finsetFiniteSums P).filter fun y ↦ g y = true
  let T : Finset ℕ := insert x (P_true ∪ P_true.image (· + x))
  have hT_gt : ∀ t ∈ T, ∀ z ∈ finiteSums E₀, thresholdSeq m < f (t + z) := by
    intro t ht z hz
    rcases Finset.mem_insert.mp ht with rfl | ht_rest
    · have htz : t + z ∈ finiteSums (D_set \ Set.Iio t) :=
        add_mem_finiteSums_sdiff_of_gt le_rfl hx_mem hz
      exact Nat.lt_of_not_ge (Set.disjoint_left.mp hD_disj htz)
    · rcases Finset.mem_union.mp ht_rest with ht1 | ht2
      · rcases Finset.mem_filter.mp ht1 with ⟨ht_fs, hgt⟩
        exact hg_true t ht_fs hgt z (hE₀_sub_Dset hz)
      · rcases Finset.mem_image.mp ht2 with ⟨y, hy_true, rfl⟩
        rcases Finset.mem_filter.mp hy_true with ⟨hy_fs, hgy⟩
        have hxz : x + z ∈ finiteSums D_set := add_mem_finiteSums_of_gt hx_mem hz
        simpa [add_assoc] using hg_true y hy_fs hgy (x + z) hxz
  obtain ⟨D_set', h, hD'_inf, hD'_sub_E₀, hh_true, hh_false⟩ :=
    exists_refinement_on_finset f (thresholdSeq (m + 1)) T hE₀_inf
  have hD'_sub_Dset : finiteSums D_set' ⊆ finiteSums D_set := hD'_sub_E₀.trans hE₀_sub_Dset
  have hD'_sub_D : finiteSums D_set' ⊆ finiteSums (Set.range d) := hD'_sub_Dset.trans hD_sub
  obtain ⟨e, he⟩ := hVS.exists_finiteSums_sdiff_subset hD'_inf hD'_sub_D (d (m + 1))
  let P' : Finset ℕ := insert x P
  obtain ⟨x', hx'_mem, hx'_gt_max⟩ := hD'_inf.exists_gt (max e (∑ u ∈ P', u))
  have hx'_gt : ∑ u ∈ P', u < x' := (le_max_right _ _).trans_lt hx'_gt_max
  have he_le : e ≤ x' := (le_max_left _ _).trans hx'_gt_max.le
  have hD'_sdiff_sub :
      finiteSums (D_set' \ Set.Iio x') ⊆ finiteSums ((Set.range d) \ Set.Iio (d (m + 1))) :=
    (finiteSums_mono (D₁ := D_set' \ Set.Iio x') (D₂ := D_set' \ Set.Iio e) fun z hz ↦
      ⟨hz.1, fun hlt ↦ hz.2 (lt_of_lt_of_le hlt he_le)⟩).trans he
  let g' : ℕ → Bool := fun u ↦ if u ∈ T then h u else false
  refine ⟨x', D_set', g', hx'_gt, hD'_inf, hD'_sub_D, hx'_mem,
    hd_disj.mono_left hD'_sdiff_sub, ?_, ?_⟩
  · intro u _ hg'u
    by_cases huT : u ∈ T
    · simp only [g', huT, ↓reduceIte] at hg'u
      exact hh_true u huT hg'u
    · simp [g', huT] at hg'u
  · intro u hu hg'u
    by_cases huT : u ∈ T
    · simp only [g', huT, ↓reduceIte] at hg'u
      obtain ⟨c, hc⟩ := hh_false u huT hg'u
      obtain ⟨z₀, hz₀⟩ := hD'_inf.nonempty
      have hz₀_fs : z₀ ∈ finiteSums D_set' := mem_finiteSums_of_mem hz₀
      have hc_gt : thresholdSeq m < c := by
        rw [← hc z₀ hz₀_fs]
        exact hT_gt u huT z₀ (hD'_sub_E₀ hz₀_fs)
      exact ⟨c, Or.inr ⟨Nat.succ_pos m, hc_gt⟩, hc⟩
    · have hu' := hu
      rw [finsetFiniteSums_insert hxP] at hu'
      rcases Finset.mem_union.mp hu' with huP | hu_ins
      · have hgu : g u = false := Bool.eq_false_iff.mpr fun htrue ↦
          huT (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huP, htrue⟩)))
        obtain ⟨c, -, hc⟩ := hg_false u huP hgu
        have hux_mem : u + x ∈ finsetFiniteSums P' := by
          rw [finsetFiniteSums_insert hxP]
          exact Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (· + x) huP))
        have hc_img : c ∈ (finsetFiniteSums P').image f :=
          Finset.mem_image.mpr ⟨u + x, hux_mem, hc x (mem_finiteSums_of_mem hx_mem)⟩
        exact ⟨c, Or.inl hc_img, fun z hz ↦ hc z (hD'_sub_Dset hz)⟩
      · rcases Finset.mem_insert.mp hu_ins with rfl | hu_img
        · exact absurd (Finset.mem_insert_self u _) huT
        · rcases Finset.mem_image.mp hu_img with ⟨y, hyP, rfl⟩
          have hgy : g y = false := Bool.eq_false_iff.mpr fun htrue ↦
            huT (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image_of_mem (· + x) (Finset.mem_filter.mpr ⟨hyP, htrue⟩))))
          obtain ⟨c, -, hc⟩ := hg_false y hyP hgy
          have hc_img : c ∈ (finsetFiniteSums P').image f :=
            Finset.mem_image.mpr ⟨y + x, hu, hc x (mem_finiteSums_of_mem hx_mem)⟩
          refine ⟨c, Or.inl hc_img, fun z hz ↦ ?_⟩
          have hxz : x + z ∈ finiteSums D_set :=
            add_mem_finiteSums_of_gt hx_mem (hD'_sub_E₀ hz)
          simpa [add_assoc] using hc (x + z) hxz

/-! ### 4. Harmonic partial-sum bounds along `f '' FS(X)` -/

private lemma exists_prefix_finsetFiniteSums_cover (f xseq : ℕ → ℕ) {F : Finset ℕ}
    (hF : (↑F : Set ℕ) ⊆ f '' finiteSums (Set.range xseq)) :
    ∃ N : ℕ, F ⊆ (finsetFiniteSums ((Finset.range (N + 1)).image xseq)).image f := by
  classical
  have hpoint : ∀ i ∈ F, ∃ K : ℕ,
      i ∈ (finsetFiniteSums ((Finset.range K).image xseq)).image f := by
    intro i hi
    rcases hF hi with ⟨y, hy, rfl⟩
    rcases mem_finiteSums_iff.mp hy with ⟨G, hGne, hGsub, rfl⟩
    let K : ℕ := G.attach.sup fun u ↦ (hGsub u.2).choose + 1
    refine ⟨K, Finset.mem_image_of_mem f (mem_finsetFiniteSums_iff.mpr ⟨G, hGne, ?_, rfl⟩)⟩
    intro u hu
    have hk_eq : xseq (hGsub hu).choose = u := (hGsub hu).choose_spec
    have hk_lt : (hGsub hu).choose < K :=
      Finset.le_sup (f := fun v : {v // v ∈ G} ↦ (hGsub v.2).choose + 1)
        (Finset.mem_attach G ⟨u, hu⟩)
    exact Finset.mem_image.mpr ⟨(hGsub hu).choose, Finset.mem_range.mpr hk_lt, hk_eq⟩
  let N : ℕ := F.attach.sup fun i ↦ (hpoint i.1 i.2).choose
  refine ⟨N, fun i hi ↦ ?_⟩
  let K := (hpoint i hi).choose
  have hK_le : K ≤ N + 1 :=
    (Finset.le_sup (f := fun j : {j // j ∈ F} ↦ (hpoint j.1 j.2).choose)
      (Finset.mem_attach F ⟨i, hi⟩)).trans (Nat.le_succ N)
  have hsub_range : (Finset.range K).image xseq ⊆ (Finset.range (N + 1)).image xseq :=
    Finset.image_subset_image (Finset.range_mono hK_le)
  exact Finset.image_subset_image (finsetFiniteSums_mono hsub_range) (hpoint i hi).choose_spec

private lemma sum_step_diff_le {f d : ℕ → ℕ} {m : ℕ} {q : Finset ℕ × ℕ × Set ℕ × (ℕ → Bool)}
    (hcard : q.1.card ≤ m + 1) (hq : IsStageValid f d (m + 1) q) :
    ∑ i ∈ (finsetFiniteSums (insert q.2.1 q.1)).image f \ (finsetFiniteSums q.1).image f,
        (1 : ℝ) / ((i : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
  classical
  rcases q with ⟨P₁, x₁, D₁, g₁⟩
  rcases hq with ⟨hx₁_gt, -, -, hx₁_mem, hD₁_disj, hg₁_true, hg₁_false⟩
  have hx₁P₁ : x₁ ∉ P₁ := fun hx_in ↦
    lt_irrefl x₁
      ((Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx_in).trans_lt hx₁_gt)
  let S₀ : Finset ℕ := (finsetFiniteSums P₁).image f
  let Δ : Finset ℕ := (finsetFiniteSums (insert x₁ P₁)).image f \ S₀
  have hΔ_sub_cand :
      Δ ⊆ insert (f x₁) ((finsetFiniteSums P₁).image fun y ↦ f (y + x₁)) := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hi_ins, hi_not⟩
    rcases Finset.mem_image.mp hi_ins with ⟨u, hu, rfl⟩
    rw [finsetFiniteSums_insert hx₁P₁] at hu
    rcases Finset.mem_union.mp hu with huP₁ | hu_right
    · exact absurd (Finset.mem_image_of_mem f huP₁) hi_not
    · rcases Finset.mem_insert.mp hu_right with rfl | hu_img
      · exact Finset.mem_insert_self _ _
      · rcases Finset.mem_image.mp hu_img with ⟨y, hyP₁, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun y ↦ f (y + x₁)) hyP₁)
  have hΔ_gt : ∀ i ∈ Δ, thresholdSeq m < i := by
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hi_ins, hi_not⟩
    rcases Finset.mem_image.mp hi_ins with ⟨u, hu, rfl⟩
    rw [finsetFiniteSums_insert hx₁P₁] at hu
    rcases Finset.mem_union.mp hu with huP₁ | hu_right
    · exact absurd (Finset.mem_image_of_mem f huP₁) hi_not
    · rcases Finset.mem_insert.mp hu_right with rfl | hu_img
      · have hu_sdiff : u ∈ finiteSums (D₁ \ Set.Iio u) :=
          mem_finiteSums_of_mem ⟨hx₁_mem, by simp⟩
        have hgt : thresholdSeq (m + 1) < f u :=
          Nat.lt_of_not_ge (Set.disjoint_left.mp hD₁_disj hu_sdiff)
        exact (thresholdSeq_mono (Nat.le_succ m)).trans_lt hgt
      · rcases Finset.mem_image.mp hu_img with ⟨y, hyP₁, rfl⟩
        have hx₁_fs : x₁ ∈ finiteSums D₁ := mem_finiteSums_of_mem hx₁_mem
        cases hgy : g₁ y
        · obtain ⟨c, hc_or, hc⟩ := hg₁_false y hyP₁ hgy
          have hfyx : f (y + x₁) = c := hc x₁ hx₁_fs
          rcases hc_or with hc_mem | ⟨-, hc_gt⟩
          · exact absurd (hfyx ▸ hc_mem) hi_not
          · exact hfyx ▸ hc_gt
        · exact (thresholdSeq_mono (Nat.le_succ m)).trans_lt (hg₁_true y hyP₁ hgy x₁ hx₁_fs)
  have hΔ_card : Δ.card ≤ 2 ^ (m + 1) := by
    have h1 : Δ.card ≤ ((finsetFiniteSums P₁).image fun y ↦ f (y + x₁)).card + 1 :=
      (Finset.card_le_card hΔ_sub_cand).trans (Finset.card_insert_le _ _)
    have h2 : ((finsetFiniteSums P₁).image fun y ↦ f (y + x₁)).card + 1 ≤
        (finsetFiniteSums P₁).card + 1 :=
      Nat.add_le_add_right Finset.card_image_le 1
    have h3 : (finsetFiniteSums P₁).card + 1 ≤ 2 ^ P₁.card :=
      card_finsetFiniteSums_add_one_le P₁
    have h4 : 2 ^ P₁.card ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) hcard
    omega
  have hterm_le : ∀ i ∈ Δ, (1 : ℝ) / ((i : ℝ) + 1) ≤ (1 : ℝ) / (4 : ℝ) ^ (m + 1) := by
    intro i hi
    have hlt : 4 ^ (m + 1) < i := hΔ_gt i hi
    have hle_nat : (4 ^ (m + 1) : ℕ) ≤ i := hlt.le
    have hle_real : (4 : ℝ) ^ (m + 1) ≤ (i : ℝ) + 1 := by
      have hcast : ((4 ^ (m + 1) : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hle_nat
      rw [Nat.cast_pow, Nat.cast_ofNat] at hcast
      linarith
    exact one_div_le_one_div_of_le (by positivity) hle_real
  have hpow : ((2 ^ (m + 1) : ℕ) : ℝ) * ((1 : ℝ) / (4 : ℝ) ^ (m + 1)) = (1 / 2 : ℝ) ^ (m + 1) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, mul_one_div, ← div_pow]
    congr 1
    norm_num
  calc ∑ i ∈ Δ, (1 : ℝ) / ((i : ℝ) + 1)
    _ ≤ ∑ _i ∈ Δ, (1 : ℝ) / (4 : ℝ) ^ (m + 1) := Finset.sum_le_sum hterm_le
    _ = (Δ.card : ℝ) * ((1 : ℝ) / (4 : ℝ) ^ (m + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ (m + 1) : ℕ) : ℝ) * ((1 : ℝ) / (4 : ℝ) ^ (m + 1)) := by
        have hcard_real : (Δ.card : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hΔ_card
        gcongr
    _ = (1 / 2 : ℝ) ^ (m + 1) := hpow

/-! ### 5. Main non-Katětov reduction theorem and ZFC corollaries -/

/-- The summable ideal $\mathcal{I}_{1/n}$ (`summableIdeal`) does not lie below the
Hindman ideal $\mathcal{H}$ (`hindmanIdeal`) in the Katětov preorder
(`¬ IsKatetovLE summableIdeal hindmanIdeal`). -/
theorem not_isKatetovLE_summableIdeal_hindmanIdeal :
    ¬ IsKatetovLE summableIdeal hindmanIdeal := by
  intro hKat
  rcases isKatetovLE_iff.mp hKat with ⟨f, hf⟩
  have hf_fin : ∀ M : ℕ, f ⁻¹' (Set.Iic M) ∈ hindmanIdeal :=
    fun M ↦ hf (Set.Iic M) (finite_mem (Set.finite_Iic M))
  obtain ⟨d, -, hd0, hVS, hd_disj⟩ := exists_initial_verySparse_enum hf_fin thresholdSeq
  let step : ∀ (m : ℕ) (s : {q : Finset ℕ × ℕ × Set ℕ × (ℕ → Bool) // IsStageValid f d m q}),
      {q : Finset ℕ × ℕ × Set ℕ × (ℕ → Bool) // IsStageValid f d (m + 1) q} :=
    fun m s ↦
      let h := exists_next_stage hVS (hd_disj (m + 1)) s.2
      ⟨(insert s.1.2.1 s.1.1, h.choose, h.choose_spec.choose,
          h.choose_spec.choose_spec.choose),
        h.choose_spec.choose_spec.choose_spec⟩
  let seq : ∀ m : ℕ, {q : Finset ℕ × ℕ × Set ℕ × (ℕ → Bool) // IsStageValid f d m q} :=
    Nat.rec ⟨(∅, d 0, Set.range d, fun _ ↦ false), isStageValid_zero hd0 hVS (hd_disj 0)⟩ step
  let xseq : ℕ → ℕ := fun m ↦ (seq m).1.2.1
  have hP_step : ∀ m : ℕ, (seq (m + 1)).1.1 = insert (xseq m) (seq m).1.1 := fun _ ↦ rfl
  have hP_eq : ∀ m : ℕ, (seq m).1.1 = (Finset.range m).image xseq := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [hP_step m, ih, Finset.range_add_one, Finset.image_insert]
  have hxseq_mono : StrictMono xseq := strictMono_nat_of_lt_succ fun m ↦ by
    have hx_in : xseq m ∈ (seq (m + 1)).1.1 := by
      rw [hP_step m]
      exact Finset.mem_insert_self _ _
    have hle : xseq m ≤ ∑ u ∈ (seq (m + 1)).1.1, u :=
      Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hx_in
    exact lt_of_le_of_lt hle (seq (m + 1)).2.1
  let X : Set ℕ := Set.range xseq
  have hX_inf : X.Infinite := Set.infinite_range_of_injective hxseq_mono.injective
  have hS_bound : ∀ N : ℕ,
      ∑ i ∈ (finsetFiniteSums (seq (N + 1)).1.1).image f, (1 : ℝ) / ((i : ℝ) + 1) ≤
        2 - (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero =>
      have hP1 : (seq (0 + 1)).1.1 = {xseq 0} := rfl
      rw [hP1, finsetFiniteSums_singleton, Finset.image_singleton, Finset.sum_singleton]
      have hfx_nonneg : (0 : ℝ) ≤ (f (xseq 0) : ℝ) := Nat.cast_nonneg _
      have hle1 : (1 : ℝ) / ((f (xseq 0) : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      norm_num at hle1 ⊢
      exact hle1
    | succ m ih =>
      classical
      let S_prev := (finsetFiniteSums (seq (m + 1)).1.1).image f
      let S_curr := (finsetFiniteSums (seq (m + 2)).1.1).image f
      have hsub : S_prev ⊆ S_curr := by
        refine Finset.image_subset_image (finsetFiniteSums_mono ?_)
        rw [hP_step (m + 1)]
        exact Finset.subset_insert _ _
      have hunion : S_curr = S_prev ∪ (S_curr \ S_prev) :=
        (Finset.union_sdiff_of_subset hsub).symm
      have hsum_split : ∑ i ∈ S_curr, (1 : ℝ) / ((i : ℝ) + 1) =
          ∑ i ∈ S_prev, (1 : ℝ) / ((i : ℝ) + 1) +
            ∑ i ∈ S_curr \ S_prev, (1 : ℝ) / ((i : ℝ) + 1) := by
        conv_lhs => rw [hunion]
        exact Finset.sum_union disjoint_sdiff_self_right
      have hcard_m1 : (seq (m + 1)).1.1.card ≤ m + 1 := by
        rw [hP_eq (m + 1)]
        exact Finset.card_image_le.trans (Finset.card_range (m + 1)).le
      have hdiff_le :
          ∑ i ∈ S_curr \ S_prev, (1 : ℝ) / ((i : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        dsimp only [S_curr, S_prev]
        rw [hP_step (m + 1)]
        exact sum_step_diff_le hcard_m1 (seq (m + 1)).2
      change ∑ i ∈ S_curr, (1 : ℝ) / ((i : ℝ) + 1) ≤ 2 - (1 / 2 : ℝ) ^ (m + 1)
      have ih' : ∑ i ∈ S_prev, (1 : ℝ) / ((i : ℝ) + 1) ≤ 2 - (1 / 2 : ℝ) ^ m := ih
      rw [hsum_split, pow_succ]
      rw [pow_succ] at hdiff_le
      linarith
  have himg_mem : f '' finiteSums X ∈ summableIdeal := by
    rw [mem_summableIdeal_iff_exists_bound]
    refine ⟨2, fun F hF ↦ ?_⟩
    obtain ⟨N, hFN⟩ := exists_prefix_finsetFiniteSums_cover f xseq hF
    rw [← hP_eq (N + 1)] at hFN
    have hle_SN : ∑ n ∈ F, (1 : ℝ) / ((n : ℝ) + 1) ≤
        ∑ i ∈ (finsetFiniteSums (seq (N + 1)).1.1).image f, (1 : ℝ) / ((i : ℝ) + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hFN fun _ _ _ ↦ by positivity
    have hbound := hS_bound N
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    push_cast
    linarith
  have hpre_mem : f ⁻¹' (f '' finiteSums X) ∈ hindmanIdeal := hf _ himg_mem
  have hXfs_mem : finiteSums X ∈ hindmanIdeal :=
    hindmanIdeal.lower (Set.subset_preimage_image f (finiteSums X)) hpre_mem
  exact (mem_hindmanIdeal_iff.mp hXfs_mem) (Infinite.isIPSet_finiteSums hX_inf)

/-- There is no map `f : ℕ → ℕ` pulling every summable set `A ∈ summableIdeal`
($\sum_{n \in A} \frac{1}{n + 1} < \infty$) back into `hindmanIdeal`
(`f ⁻¹' A ∈ hindmanIdeal`). -/
theorem not_exists_preimage_mem_hindmanIdeal_of_mem_summableIdeal :
    ¬ ∃ f : ℕ → ℕ, ∀ A ∈ summableIdeal, f ⁻¹' A ∈ hindmanIdeal := by
  rw [← isKatetovLE_iff]
  exact not_isKatetovLE_summableIdeal_hindmanIdeal

/-- The summable ideal $\mathcal{I}_{1/n}$ (`summableIdeal`) is not contained in the
Hindman ideal $\mathcal{H}$ (`¬ summableIdeal ≤ hindmanIdeal`). -/
theorem not_summableIdeal_le_hindmanIdeal : ¬ summableIdeal ≤ hindmanIdeal :=
  fun hle ↦ not_isKatetovLE_summableIdeal_hindmanIdeal (isKatetovLE_of_le hle)

/-- There exists a free $F_\sigma$ ideal `I : Order.Ideal (Set ℕ)` on `ℕ` (witnessed by
`summableIdeal`) that does not lie below `hindmanIdeal` in the Katětov
preorder (`¬ IsKatetovLE I hindmanIdeal`). -/
theorem exists_isFSigmaIdeal_not_isKatetovLE_hindmanIdeal :
    ∃ I : Order.Ideal (Set ℕ),
      IsFreeIdeal I ∧ IsFSigmaIdeal I ∧ ¬ IsKatetovLE I hindmanIdeal :=
  ⟨summableIdeal, inferInstance, isFSigmaIdeal_summableIdeal,
    not_isKatetovLE_summableIdeal_hindmanIdeal⟩

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), there exists a $T_1$
separable Hindman topological space `X : Type` that is not a `summableIdeal`-space
($\mathcal{I}_{1/n}$-space) and has both unique sequential limits and unique IP-limits. -/
theorem exists_t1_separable_isHindmanSpace_not_summableIdeal
    (hCH : Cardinal.ContinuumHypothesis) :
    ∃ (X : Type) (inst : TopologicalSpace X),
      T1Space X ∧ TopologicalSpace.SeparableSpace X ∧ @IsHindmanSpace X inst ∧
        ¬ IsIdealSpace summableIdeal X ∧
        HasUniqueSeqLimits X ∧ HasUniqueIPLimits X :=
  exists_t1Space_separableSpace_isHindmanSpace_not_isIdealSpace hCH
    not_isKatetovLE_summableIdeal_hindmanIdeal

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), there exists a Hindman
topological space `X : Type` that is not a `summableIdeal`-space
($\mathcal{I}_{1/n}$-space), answering Jana Flašková's question in the affirmative. -/
theorem exists_isHindmanSpace_not_summableIdeal (hCH : Cardinal.ContinuumHypothesis) :
    ∃ (X : Type) (inst : TopologicalSpace X),
      @IsHindmanSpace X inst ∧ ¬ IsIdealSpace summableIdeal X :=
  exists_isHindmanSpace_not_isIdealSpace hCH
    not_isKatetovLE_summableIdeal_hindmanIdeal

end Papers.arxiv_2308_14396
