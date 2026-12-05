module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cotardo, Gretchen L. Matthews,
   Alberto Ravagnani, Julia Shapiro, "Multishot Adversarial Network Decoding", arXiv:2307.08839
   (v1), https://arxiv.org/abs/2307.08839. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08839.OneShotBaselines

import Mathlib.Data.Fintype.Pi

/-!
# Multishot Regime I Capacity of the Mirrored Diamond Network and Families `C_t`, `D_t`

This module formalizes Section 3.2 of *Multishot Adversarial Network Decoding*
(`arXiv:2307.08839v1`), proving that in Regime I (Scenario A.1, where the adversary corrupts up to
`t` fixed first-level edges across all `i` transmission rounds), the Mirrored Diamond Network `S`
and the generalized network families `D_t` (`t ≥ 1`) and `C_t` (`t ≥ 2`) achieve no multishot
capacity gain over their one-shot Singleton Cut-Set Bound of `1`.

## Main declarations

* `mirroredAdversaryChannel`, `mem_mirroredAdversaryChannel`,
  `isUnambiguous_mirroredAdversaryChannel_pow_iff`: the single-shot Mirrored Diamond adversary
  channel `H_S : A^4 ⇢ A^4` (Hamming ball of radius `1`) and its `i`-th power minimum-distance
  unambiguity characterization (`main.tex:454, 466`).
* `twoLevel_maxCodeCard_pow_le`, `oneShotCapacity_le_multishotCapacityRegimeI_twoLevel`:
  supermultiplicativity `M₁(N, adv; A)^i ≤ M₁(N, adv; A^i)` and `C₁(N, adv) ≤ C_i(N, adv)` for any
  simple two-level network under `firstLevelAdv` by applying an optimal one-shot network code and
  outer code independently in each transmission round.
* `maxCodeCard_mirroredNet_regimeI`, `multishotCapacityRegimeI_mirroredNet`
  (**Proposition 3.8**, `main.tex:472–491`): `M₁(S, A_S; A^i) = |A|^i` and
  `C_i(S, A_S) = 1` for `|A| ≥ 2` and `i ≥ 1`.
* `maxCodeCard_familyD_regimeI`, `multishotCapacityRegimeI_familyD`,
  `maxCodeCard_familyC_regimeI`, `multishotCapacityRegimeI_familyC`
  (**Remark 3.9**, `main.tex:495–497`): `M₁(D_t, A_{D_t}; A^i) = |A|^i`,
  `C_i(D_t, A_{D_t}) = 1` for `t ≥ 1`, and `M₁(C_t, A_{C_t}; A^i) = |A|^i`,
  `C_i(C_t, A_{C_t}) = 1` for `t ≥ 2`.

## Proof notes & source correspondence

* `main.tex` (`Section 3.2`, lines `447–499`):
  * `main.tex:454`: `mirroredAdversaryChannel`, `le_maxCodeCard_mirroredAdversaryChannel`.
  * `main.tex:466`: `isUnambiguous_mirroredAdversaryChannel_pow_iff`.
  * `\label{umd}` (`main.tex:472–491`): `maxCodeCard_mirroredNet_regimeI`,
    `multishotCapacityRegimeI_mirroredNet`.
  * `\label{famR}` (`main.tex:495–497`): `maxCodeCard_familyD_regimeI`,
    `multishotCapacityRegimeI_familyD`, `maxCodeCard_familyC_regimeI`,
    `multishotCapacityRegimeI_familyC`.
* The proof in `main.tex:481–487` routes the upper bound `M₁(S, A_S; A^i) ≤ |A|^i` through
  Example `\label{cne}` (`main.tex:466–468`), which falsely asserts `M₁(H_S^i) ≤ |A|^i` (disproved
  over `A = Fin 3` by the `[4, 2, 3]_3` ternary tetracode of size `9 = 3^2` in
  `Papers/arxiv_2307_08839/Errata.lean`). Here the valid upper bounds `|C| ≤ |A|^i` on `S`, `D_t`,
  and `C_t` are proved directly from the Singleton Cut-Set Bound (`card_le_pow_forwardCut`) using
  the forward vertex cuts `{.source, .mid 0}` (for `S` and `D_t`) and `{.source}` (for `C_t`),
  matching the round-by-round lower bound `twoLevel_maxCodeCard_pow_le`.
-/

public section

open InformationTheory

namespace Papers.arxiv_2307_08839

section MirroredAdversaryChannel

/-- Single-shot Mirrored Diamond adversary channel `H_S : A^4 ⇢ A^4` corrupting at most `1` of
the four incoming edges `(e_1, e_2, e_3, e_4)`. -/
def mirroredAdversaryChannel (A : Type*) [DecidableEq A] :
    AdversarialChannel (Fin 4 → A) (Fin 4 → A) :=
  AdversarialChannel.hammingBall (Fin 4) A 1

/-- Definitional unfolding of `mirroredAdversaryChannel`. -/
theorem mirroredAdversaryChannel_def (A : Type*) [DecidableEq A] :
    mirroredAdversaryChannel A = AdversarialChannel.hammingBall (Fin 4) A 1 := by
  rfl

/-- Membership characterization for `mirroredAdversaryChannel`: `y ∈ H_S(x)` iff
`hammingDist x y ≤ 1`. -/
@[simp, grind =]
theorem mem_mirroredAdversaryChannel (A : Type*) [DecidableEq A] (x y : Fin 4 → A) :
    y ∈ mirroredAdversaryChannel A x ↔ hammingDist x y ≤ 1 := by
  rw [mirroredAdversaryChannel_def, AdversarialChannel.mem_hammingBall]

/-- `mirroredAdversaryChannel A` is a proper adversarial channel. -/
theorem isProper_mirroredAdversaryChannel (A : Type*) [DecidableEq A] :
    (mirroredAdversaryChannel A).IsProper :=
  AdversarialChannel.isProper_hammingBall (Fin 4) A 1

/-- Single-shot unambiguity criterion for `mirroredAdversaryChannel A`: a code `C ⊆ (Fin 4 → A)`
is unambiguous for `H_S` iff distinct codewords have Hamming distance `≥ 3`. -/
theorem isUnambiguous_mirroredAdversaryChannel_iff (A : Type*) [DecidableEq A]
    (C : Set (Fin 4 → A)) :
    (mirroredAdversaryChannel A).IsUnambiguous C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y := by
  simpa [mirroredAdversaryChannel_def] using
    AdversarialChannel.isUnambiguous_hammingBall_iff (ι := Fin 4) (α := A) 1 C

/-- Unambiguity criterion for the `i`-th power `(H_S)^i` of the Mirrored Diamond adversary channel:
a code `C ⊆ (Fin i → Fin 4 → A)` is unambiguous for `(mirroredAdversaryChannel A).pow i` if and
only if every two distinct codewords have Hamming distance at least `3` in at least one
transmission round `r : Fin i`. -/
theorem isUnambiguous_mirroredAdversaryChannel_pow_iff (A : Type*) [DecidableEq A]
    (i : ℕ) (C : Set (Fin i → Fin 4 → A)) :
    ((mirroredAdversaryChannel A).pow i).IsUnambiguous C ↔
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ r : Fin i, 3 ≤ hammingDist (x r) (y r) := by
  classical
  rw [AdversarialChannel.isUnambiguous_iff]
  refine ⟨fun h x hx y hy hxy ↦ ?_, fun h x hx y hy hxy ↦ ?_⟩
  · by_contra hall
    push Not at hall
    have hex : ∀ r : Fin i, ∃ zr : Fin 4 → A,
        zr ∈ mirroredAdversaryChannel A (x r) ∧ zr ∈ mirroredAdversaryChannel A (y r) := by
      intro r
      have hnot_disj : ¬ Disjoint (mirroredAdversaryChannel A (x r))
          (mirroredAdversaryChannel A (y r)) := by
        rw [mirroredAdversaryChannel_def, AdversarialChannel.disjoint_hammingBall_iff]
        have hr := hall r
        omega
      exact Set.not_disjoint_iff.mp hnot_disj
    choose z hzx hzy using hex
    have hzx' : z ∈ (mirroredAdversaryChannel A).pow i x :=
      (AdversarialChannel.mem_pow_apply _ i x z).mpr hzx
    have hzy' : z ∈ (mirroredAdversaryChannel A).pow i y :=
      (AdversarialChannel.mem_pow_apply _ i y z).mpr hzy
    exact Set.disjoint_left.mp (h x hx y hy hxy) hzx' hzy'
  · rw [Set.disjoint_left]
    intro z hzx hzy
    obtain ⟨r, hr⟩ := h x hx y hy hxy
    have hxr := (AdversarialChannel.mem_pow_apply _ i x z).mp hzx r
    have hyr := (AdversarialChannel.mem_pow_apply _ i y z).mp hzy r
    have hdisj :
        Disjoint (mirroredAdversaryChannel A (x r)) (mirroredAdversaryChannel A (y r)) := by
      rw [mirroredAdversaryChannel_def, AdversarialChannel.disjoint_hammingBall_iff]
      omega
    exact Set.disjoint_left.mp hdisj hxr hyr

/-- Repetition-code lower bound `|A| ≤ M₁(H_S)`: the 4-fold repetition code `a ↦ (a, a, a, a)` is
unambiguous for `mirroredAdversaryChannel A`. -/
theorem le_maxCodeCard_mirroredAdversaryChannel (A : Type*) [Fintype A] [DecidableEq A] :
    Fintype.card A ≤ (mirroredAdversaryChannel A).maxCodeCard := by
  let rep : A → (Fin 4 → A) := fun a _ ↦ a
  have hrep_inj : Function.Injective rep := fun a b h ↦ congrFun h 0
  let C : Finset (Fin 4 → A) := Finset.univ.image rep
  have hcard : C.card = Fintype.card A := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ]
  have hC : (mirroredAdversaryChannel A).IsUnambiguous (C : Set _) := by
    rw [isUnambiguous_mirroredAdversaryChannel_iff]
    intro x hx y hy hxy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hab : a ≠ b := fun h ↦ hxy (congrArg rep h)
    have hfilt : (Finset.univ.filter fun m : Fin 4 ↦ rep a m ≠ rep b m) = Finset.univ := by
      ext m
      simp [rep, hab]
    simp [hammingDist, hfilt]
  exact hcard ▸ AdversarialChannel.card_le_maxCodeCard hC

/-- `i`-shot repetition lower bound `|A|^i ≤ M₁((H_S)^i)`. -/
theorem le_maxCodeCard_mirroredAdversaryChannel_pow (A : Type*) [Fintype A] [DecidableEq A]
    (i : ℕ) :
    Fintype.card A ^ i ≤ ((mirroredAdversaryChannel A).pow i).maxCodeCard :=
  (Nat.pow_le_pow_left (le_maxCodeCard_mirroredAdversaryChannel A) i).trans
    ((mirroredAdversaryChannel A).maxCodeCard_pow_ge i)

end MirroredAdversaryChannel

section TwoLevelProductAchievability

/-- **Round-by-round product achievability on simple two-level networks**:
`M₁(N, adv; A)^i ≤ M₁(N, adv; A^i)` for any two-level network `N = twoLevelNetwork x y` under
`firstLevelAdv x y t`. Given an optimal one-shot network code `F₁` and outer code `C₁` over `A`,
applying `F₁` coordinatewise across `r : Fin i` makes the `i`-fold Cartesian product `C₁^i`
unambiguous over `Fin i → A`. -/
theorem twoLevel_maxCodeCard_pow_le {j : ℕ} (x y : Fin j → ℕ) (t : ℕ)
    (A : Type*) [Fintype A] [Nonempty A] (i : ℕ) :
    ((twoLevelNetwork x y).maxCodeCard (firstLevelAdv x y t) A (twoLevelGraph_isAcyclic x y)) ^ i ≤
      (twoLevelNetwork x y).maxCodeCard (firstLevelAdv x y t) (Fin i → A)
        (twoLevelGraph_isAcyclic x y) := by
  classical
  let N := twoLevelNetwork x y
  let adv := firstLevelAdv x y t
  let hacyc := twoLevelGraph_isAcyclic x y
  obtain ⟨F₁, C₁, hC₁ne, hC₁card, hC₁⟩ :=
    N.exists_isUnambiguousCode_card_eq_maxCodeCard adv A hacyc
  let F : N.NetworkCode (Fin i → A) :=
    mkTwoLevelCode x y fun k u m r ↦ extractTwoLevelMap x y F₁ k (fun s ↦ u s r) m
  let emb : (Fin i → N.graph.outEdges N.source → A) →
      (N.graph.outEdges N.source → (Fin i → A)) :=
    fun w e r ↦ w r e
  let Ci : Finset (N.graph.outEdges N.source → (Fin i → A)) :=
    (Fintype.piFinset fun _ : Fin i ↦ C₁).image emb
  have hemb_inj : Function.Injective emb := fun w₁ w₂ h ↦ by
    ext r e
    exact congrFun (congrFun h e) r
  obtain ⟨c₀, hc₀⟩ := hC₁ne
  have hCi_ne : Ci.Nonempty :=
    ⟨emb fun _ ↦ c₀, Finset.mem_image.mpr ⟨fun _ ↦ c₀, Fintype.mem_piFinset.mpr fun _ ↦ hc₀, rfl⟩⟩
  have hCi_card : Ci.card = C₁.card ^ i := by
    rw [Finset.card_image_of_injective _ hemb_inj, Fintype.card_piFinset]
    simp
  have hproj_tc : ∀ (r : Fin i) (w : Fin i → N.graph.outEdges N.source → A)
      (z : N.graph.inEdges .terminal → (Fin i → A)),
      z ∈ N.transferChannel adv (Fin i → A) hacyc F
          (N.graph.outEdges N.source) (N.graph.inEdges .terminal) (emb w) →
        (fun e ↦ z e r) ∈ N.transferChannel adv A hacyc F₁
          (N.graph.outEdges N.source) (N.graph.inEdges .terminal) (w r) := by
    intro r w z hz
    rw [mem_twoLevelTransferChannel_iff] at hz ⊢
    obtain ⟨u', hcard_u', hout_u'⟩ := hz
    let u'r : TwoLevelIn x A := fun k m ↦ u' k m r
    refine ⟨u'r, ?_, ?_⟩
    · refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans hcard_u'
      rintro ⟨k, m⟩ hp heq
      apply hp
      have hin_eq : twoLevelInEquiv x y (Fin i → A) (emb w) k m r =
          twoLevelInEquiv x y A (w r) k m := by
        rw [twoLevelInEquiv_apply, twoLevelInEquiv_apply]
      rw [← hin_eq]
      exact congrFun heq r
    · intro k
      ext m
      have hout_eq : twoLevelOutEquiv x y A (fun e ↦ z e r) k m =
          twoLevelOutEquiv x y (Fin i → A) z k m r := by
        rw [twoLevelOutEquiv_apply, twoLevelOutEquiv_apply]
      rw [hout_eq, congrFun (congrFun (hout_u' k) m) r]
      dsimp only [F]
      rw [extractTwoLevelMap_mkTwoLevelCode]
  have hCi : N.IsUnambiguousCode adv (Fin i → A) hacyc F (Ci : Set _) := by
    rw [isUnambiguousCode_twoLevel_iff, AdversarialChannel.isUnambiguous_iff]
    intro u₁ hu₁ u₂ hu₂ hu₁₂
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu₁)
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu₂)
    rw [Fintype.mem_piFinset] at hw₁ hw₂
    have hw12 : w₁ ≠ w₂ := fun h ↦ hu₁₂ (congrArg emb h)
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hw12
    have hdisj_r := ((AdversarialChannel.isUnambiguous_iff _ _).mp
      ((isUnambiguousCode_twoLevel_iff x y t A F₁ (C₁ : Set _)).mp hC₁))
      (w₁ r) (hw₁ r) (w₂ r) (hw₂ r) hr
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    exact Set.disjoint_left.mp hdisj_r (hproj_tc r w₁ z hz₁) (hproj_tc r w₂ z hz₂)
  calc (N.maxCodeCard adv A hacyc) ^ i
      = C₁.card ^ i := by rw [hC₁card]
    _ = Ci.card := hCi_card.symm
    _ ≤ N.maxCodeCard adv (Fin i → A) hacyc :=
        N.card_le_maxCodeCard adv (Fin i → A) hacyc F hCi_ne hCi

/-- **Capacity supermultiplicativity in Regime I**: for any simple two-level network
`N = twoLevelNetwork x y`, alphabet `A` with `|A| ≥ 2`, and `i ≥ 1`, `C₁(N, adv) ≤ C_i(N, adv)`. -/
theorem oneShotCapacity_le_multishotCapacityRegimeI_twoLevel {j : ℕ} (x y : Fin j → ℕ) (t : ℕ)
    (A : Type*) [Fintype A] [Nonempty A] (hA : 2 ≤ Fintype.card A) {i : ℕ} (hi : 1 ≤ i) :
    (twoLevelNetwork x y).oneShotCapacity (firstLevelAdv x y t) A (twoLevelGraph_isAcyclic x y) ≤
      multishotCapacityRegimeI (twoLevelNetwork x y) (firstLevelAdv x y t) A
        (twoLevelGraph_isAcyclic x y) i := by
  rw [AdversarialNetwork.oneShotCapacity_def, multishotCapacityRegimeI_def]
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hm_pos : (0 : ℝ) <
      (twoLevelNetwork x y).maxCodeCard (firstLevelAdv x y t) A (twoLevelGraph_isAcyclic x y) := by
    exact_mod_cast
      (twoLevelNetwork x y).one_le_maxCodeCard (firstLevelAdv x y t) A (twoLevelGraph_isAcyclic x y)
  have hpow : (((twoLevelNetwork x y).maxCodeCard (firstLevelAdv x y t) A
      (twoLevelGraph_isAcyclic x y) : ℝ) ^ i) ≤
      ((twoLevelNetwork x y).maxCodeCard (firstLevelAdv x y t) (Fin i → A)
        (twoLevelGraph_isAcyclic x y) : ℝ) := by
    exact_mod_cast twoLevel_maxCodeCard_pow_le x y t A i
  have hlog : (i : ℝ) * Real.logb (Fintype.card A)
      ((twoLevelNetwork x y).maxCodeCard (firstLevelAdv x y t) A (twoLevelGraph_isAcyclic x y)) ≤
      Real.logb (Fintype.card A) ((twoLevelNetwork x y).maxCodeCard (firstLevelAdv x y t)
        (Fin i → A) (twoLevelGraph_isAcyclic x y)) := by
    calc (i : ℝ) * Real.logb (Fintype.card A)
          ((twoLevelNetwork x y).maxCodeCard (firstLevelAdv x y t) A (twoLevelGraph_isAcyclic x y))
        = Real.logb (Fintype.card A) (((twoLevelNetwork x y).maxCodeCard (firstLevelAdv x y t) A
            (twoLevelGraph_isAcyclic x y) : ℝ) ^ i) := by
          rw [Real.logb_pow]
      _ ≤ Real.logb (Fintype.card A) ((twoLevelNetwork x y).maxCodeCard (firstLevelAdv x y t)
            (Fin i → A) (twoLevelGraph_isAcyclic x y)) :=
          Real.logb_le_logb_of_le h1q (pow_pos hm_pos i) hpow
  exact (le_div_iff₀ hi_pos).mpr (by linarith)

end TwoLevelProductAchievability

section MirroredDiamondCapacity

/-- **Mirrored Diamond Network `i`-shot code cardinality upper bound**: every finite unambiguous
`i`-shot outer code `C` on `mirroredNet` under `mirroredAdv` satisfies `|C| ≤ |A|^i` by the
Singleton Cut-Set Bound at `{.source, .mid 0}`. -/
theorem mirroredNet_regimeI_upper_bound (A : Type*) [Fintype A] [Nonempty A] {i : ℕ}
    (F : mirroredNet.NetworkCode (Fin i → A))
    {C : Finset (mirroredNet.graph.outEdges mirroredNet.source → (Fin i → A))}
    (hC : mirroredNet.IsUnambiguousCode mirroredAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) F
      (C : Set _)) :
    C.card ≤ Fintype.card A ^ i := by
  have hcut := mirroredNet.card_le_pow_forwardCut mirroredAdv (Fin i → A)
    (twoLevelGraph_isAcyclic _ _) (Finset.mem_singleton_self _)
    (isForwardCut_source_midZero _ _) hC
  rwa [familyD_cut_exponent 1, pow_one, Fintype.card_fun, Fintype.card_fin] at hcut

/-- **Mirrored Diamond Network `i`-shot maximum code size in Regime I**:
`M₁(S, A_S; A^i) = |A|^i` for every finite nonempty alphabet `A` and `i : ℕ`. -/
theorem maxCodeCard_mirroredNet_regimeI (A : Type*) [Fintype A] [Nonempty A] (i : ℕ) :
    mirroredNet.maxCodeCard mirroredAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) =
      Fintype.card A ^ i := by
  apply le_antisymm
  · rw [AdversarialNetwork.maxCodeCard_le_iff]
    exact fun F _ _ hC ↦ mirroredNet_regimeI_upper_bound A F hC
  · calc Fintype.card A ^ i
        = (mirroredNet.maxCodeCard mirroredAdv A (twoLevelGraph_isAcyclic _ _)) ^ i := by
          rw [maxCodeCard_mirroredNet A]
      _ ≤ mirroredNet.maxCodeCard mirroredAdv (Fin i → A) (twoLevelGraph_isAcyclic _ _) :=
          twoLevel_maxCodeCard_pow_le _ _ 1 A i

/-- **Mirrored Diamond Network `i`-shot capacity in Regime I**: `C_i(S, A_S) = 1` for every finite
alphabet `A` with `|A| ≥ 2` and every `i ≥ 1`. -/
theorem multishotCapacityRegimeI_mirroredNet (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {i : ℕ} (hi : 1 ≤ i) :
    multishotCapacityRegimeI mirroredNet mirroredAdv A (twoLevelGraph_isAcyclic _ _) i = 1 := by
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  rw [multishotCapacityRegimeI_def, maxCodeCard_mirroredNet_regimeI A i, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one h1q, mul_one, div_self hi_ne]

end MirroredDiamondCapacity

section NetworkFamiliesCapacity

/-- **Family `D_t` `i`-shot maximum code size in Regime I**: `M₁(D_t, A_{D_t}; A^i) = |A|^i` for
every `t ≥ 1`, finite nonempty alphabet `A`, and `i : ℕ`. -/
theorem maxCodeCard_familyD_regimeI (A : Type*) [Fintype A] [Nonempty A] {t : ℕ} (ht : 1 ≤ t)
    (i : ℕ) :
    (familyD t).maxCodeCard (familyDAdv t) (Fin i → A) (twoLevelGraph_isAcyclic _ _) =
      Fintype.card A ^ i := by
  apply le_antisymm
  · rw [AdversarialNetwork.maxCodeCard_le_iff]
    intro F C _ hC
    have hcut := (familyD t).card_le_pow_forwardCut (familyDAdv t) (Fin i → A)
      (twoLevelGraph_isAcyclic _ _) (Finset.mem_singleton_self _)
      (isForwardCut_source_midZero _ _) hC
    rwa [familyD_cut_exponent t, pow_one, Fintype.card_fun, Fintype.card_fin] at hcut
  · calc Fintype.card A ^ i
        = ((familyD t).maxCodeCard (familyDAdv t) A (twoLevelGraph_isAcyclic _ _)) ^ i := by
          rw [maxCodeCard_familyD A ht]
      _ ≤ (familyD t).maxCodeCard (familyDAdv t) (Fin i → A) (twoLevelGraph_isAcyclic _ _) :=
          twoLevel_maxCodeCard_pow_le _ _ t A i

/-- **Family `D_t` `i`-shot capacity in Regime I**: `C_i(D_t, A_{D_t}) = 1` for every `t ≥ 1`,
finite alphabet `A` with `|A| ≥ 2`, and `i ≥ 1`. -/
theorem multishotCapacityRegimeI_familyD (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {t : ℕ} (ht : 1 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    multishotCapacityRegimeI (familyD t) (familyDAdv t) A (twoLevelGraph_isAcyclic _ _) i = 1 := by
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  rw [multishotCapacityRegimeI_def, maxCodeCard_familyD_regimeI A ht i, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one h1q, mul_one, div_self hi_ne]

/-- **Family `C_t` `i`-shot maximum code size in Regime I**: `M₁(C_t, A_{C_t}; A^i) = |A|^i` for
every `t ≥ 2`, finite nonempty alphabet `A`, and `i : ℕ`. -/
theorem maxCodeCard_familyC_regimeI (A : Type*) [Fintype A] [Nonempty A] {t : ℕ} (ht : 2 ≤ t)
    (i : ℕ) :
    (familyC t).maxCodeCard (familyCAdv t) (Fin i → A) (twoLevelGraph_isAcyclic _ _) =
      Fintype.card A ^ i := by
  apply le_antisymm
  · rw [AdversarialNetwork.maxCodeCard_le_iff]
    intro F C _ hC
    have hcut := (familyC t).card_le_pow_forwardCut (familyCAdv t) (Fin i → A)
      (twoLevelGraph_isAcyclic _ _) (Finset.mem_singleton_self _)
      (isForwardCut_source _ _) hC
    rwa [familyC_cut_exponent t, pow_one, Fintype.card_fun, Fintype.card_fin] at hcut
  · calc Fintype.card A ^ i
        = ((familyC t).maxCodeCard (familyCAdv t) A (twoLevelGraph_isAcyclic _ _)) ^ i := by
          rw [maxCodeCard_familyC A ht]
      _ ≤ (familyC t).maxCodeCard (familyCAdv t) (Fin i → A) (twoLevelGraph_isAcyclic _ _) :=
          twoLevel_maxCodeCard_pow_le _ _ t A i

/-- **Family `C_t` `i`-shot capacity in Regime I**: `C_i(C_t, A_{C_t}) = 1` for every `t ≥ 2`,
finite alphabet `A` with `|A| ≥ 2`, and `i ≥ 1`. -/
theorem multishotCapacityRegimeI_familyC (A : Type*) [Fintype A] [Nonempty A]
    (hA : 2 ≤ Fintype.card A) {t : ℕ} (ht : 2 ≤ t) {i : ℕ} (hi : 1 ≤ i) :
    multishotCapacityRegimeI (familyC t) (familyCAdv t) A (twoLevelGraph_isAcyclic _ _) i = 1 := by
  have h1q : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  rw [multishotCapacityRegimeI_def, maxCodeCard_familyC_regimeI A ht i, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one h1q, mul_one, div_self hi_ne]

end NetworkFamiliesCapacity

end Papers.arxiv_2307_08839
