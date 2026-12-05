module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Coloured and Dependent Planar Matchings of Random Bipartite Graphs",
arXiv:2301.04798 (v1), https://arxiv.org/abs/2301.04798. Original paper copyright (c) 2023
Ghurumuruhan Ganesan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.IncreasingSubsequence.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2301_04798.DependentConcentration

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# General Lower Tail and Complete Theorem 3.1 for Dependent Planar Matchings

General lower-tail concentration bound and complete synthesis of Theorem 3.1
for the maximum planar matching size $T_n = T_n(k)$ of a uniformly random bottom $1$-regular
subgraph $G \in \mathcal{G}_{k,n}$ of $K_{k,n}$ (equivalently, the longest increasing
subsequence length of a uniform random injection
$\pi : \mathrm{Fin}\,n \hookrightarrow \mathrm{Fin}\,k$ for $k \ge n$, and for $k = n$ the
longest increasing subsequence length `Equiv.Perm.lis` of a uniform random permutation of
`Fin n`), corresponding to Theorem 3.1(b) (`\eqref{low_bounds_gen}`) and the complete
Theorem 3.1 in Section 3 of Ghurumuruhan Ganesan, *Coloured and Dependent Planar Matchings of
Random Bipartite Graphs* (`arXiv:2301.04798v1`).

## Main declarations

* `uniformInjectionMeasure_real_dependentPlanarMatchingRV_le`: patience-sorting / decreasing
  antichain decomposition bound $\mathbb{P}(T_n \le M) \le (M^2 e / n)^n$ for $1 \le n \le k$.
* `dependentPlanarMatchingRV_general_lower_tail`: Theorem 3.1(b) (`\eqref{low_bounds_gen}`),
  proving $\mathbb{P}(T_n \ge \sqrt{n / (b \log n)}) \ge 1 - \exp(-(\frac{b}{2} - 1)\log n)$ for
  all $2 \le n \le k$ and $2 < b \le n / (32^2 \log n)$.
* `dependentPlanarMatchingRV_asymptotic_and_general_bounds` and
  `bottomOneRegular_planarMatching_asymptotic_and_general_bounds`: complete Theorem 3.1
  (`\label{thm_dep}`, combining `\eqref{mean_bounds}`, `\eqref{dev_bounds}`, and
  `\eqref{low_bounds_gen}`) stated both on `Fin n ↪ Fin k` and on the canonical finite carrier
  `{G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph // IsBottomOneRegular G}` via
  `bottomOneRegularEquivEmbedding`.
* `maxPlanarMatchingSize_subgraphOfEmbedding_perm` and
  `perm_lis_asymptotic_and_general_bounds`: identification of $T_n(n)$ with `Equiv.Perm.lis`
  and specialization of Theorem 3.1 to uniform random permutations `Equiv.Perm.uniformMeasure`
  for $k = n$.
* `tendsto_dependentPlanarMatchingRV_whp_of_div_tendsto_zero` and
  `tendsto_dependentPlanarMatchingRV_const_sqrt_whp_of_div_tendsto_zero`: remark corollaries of
  `\eqref{dev_bounds}` showing that when $k_n \ge n$ and $n / k_n \to 0$, $T_n$ concentrates at
  order $\Theta(\sqrt{n})$ with probability tending to $1$ as $n \to \infty$.
* `exists_nontrivial_dependentPlanarMatchingRV_witness`: explicit non-vacuity witness confirming
  that Theorem 3.1's hypotheses are jointly inhabited on genuine non-degenerate instances.

## Source correspondence

* `icrtam_234_fin.tex`, Section 3 &
  Section 5:
  - $k = n$ permutation LIS interpretation (lines 258, 435):
    `maxPlanarMatchingSize_subgraphOfEmbedding_perm`, `perm_lis_asymptotic_and_general_bounds`.
  - Theorem 3.1(b) (`\eqref{low_bounds_gen}`, lines 269--272, 406--421):
    `dependentPlanarMatchingRV_general_lower_tail`.
  - Complete Theorem 3.1 (`\label{thm_dep}`, lines 261--273):
    `dependentPlanarMatchingRV_asymptotic_and_general_bounds`,
    `bottomOneRegular_planarMatching_asymptotic_and_general_bounds`.
  - Remark after Theorem 3.1 (`\eqref{dev_bounds}`, line 274):
    `tendsto_dependentPlanarMatchingRV_whp_of_div_tendsto_zero`,
    `tendsto_dependentPlanarMatchingRV_const_sqrt_whp_of_div_tendsto_zero`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_04798

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Patience-sorting antichain bound on `P(T_n ≤ M)` -/

section PatienceCover

private noncomputable def lisEndLen {k n : ℕ} (π : Fin n ↪ Fin k) (i : ℕ) : ℕ :=
  Nat.strongRecOn i fun i ih ↦
    1 + ((Finset.range i).filter fun j ↦
      ∃ (hj : j < n) (hi : i < n), π ⟨j, hj⟩ < π ⟨i, hi⟩).sup fun j ↦
        if h : j < i then ih j h else 0

private lemma lisEndLen_eq {k n : ℕ} (π : Fin n ↪ Fin k) (i : ℕ) :
    lisEndLen π i =
      1 + ((Finset.range i).filter fun j ↦
        ∃ (hj : j < n) (hi : i < n), π ⟨j, hj⟩ < π ⟨i, hi⟩).sup (lisEndLen π) := by
  unfold lisEndLen
  rw [Nat.strongRecOn_eq]
  congr 1
  refine Finset.sup_congr rfl fun j hj ↦ ?_
  have hji : j < i := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  split_ifs
  rfl

private lemma one_le_lisEndLen {k n : ℕ} (π : Fin n ↪ Fin k) (i : ℕ) :
    1 ≤ lisEndLen π i := by
  rw [lisEndLen_eq]
  exact Nat.le_add_right 1 _

private lemma lisEndLen_lt_of_lt {k n : ℕ} (π : Fin n ↪ Fin k) {i j : Fin n}
    (hij : i < j) (hpij : π i < π j) :
    lisEndLen π i.1 < lisEndLen π j.1 := by
  rw [lisEndLen_eq π j.1]
  have hmem : i.1 ∈ (Finset.range j.1).filter fun u ↦
      ∃ (hu : u < n) (hj : j.1 < n), π ⟨u, hu⟩ < π ⟨j.1, hj⟩ :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij, ⟨i.2, j.2, hpij⟩⟩
  have hle : lisEndLen π i.1 ≤ ((Finset.range j.1).filter fun u ↦
      ∃ (hu : u < n) (hj : j.1 < n), π ⟨u, hu⟩ < π ⟨j.1, hj⟩).sup (lisEndLen π) :=
    Finset.le_sup hmem
  omega

private lemma exists_strictMono_of_lisEndLen {k n : ℕ} (π : Fin n ↪ Fin k) :
    ∀ (m : ℕ) (i : Fin n), m ≤ lisEndLen π i.1 →
      ∃ g : Fin m ↪o Fin n, (∀ u : Fin m, g u ≤ i) ∧ (∀ u : Fin m, π (g u) ≤ π i) ∧
        StrictMono (π ∘ g) := by
  intro m
  induction m with
  | zero =>
    intro i _
    refine ⟨⟨⟨Fin.elim0, fun u ↦ Fin.elim0 u⟩, fun {u} ↦ Fin.elim0 u⟩,
      fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u⟩
  | succ m ih =>
    intro i hm
    rcases m with _ | m
    · refine ⟨OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ i) (fun u v huv ↦ False.elim (by
          have : u.1 < v.1 := huv
          omega)),
        fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun u v huv ↦ False.elim (by
          have : u.1 < v.1 := huv
          omega)⟩
    · rw [lisEndLen_eq] at hm
      set S := (Finset.range i.1).filter fun j ↦
        ∃ (hj : j < n) (hi : i.1 < n), π ⟨j, hj⟩ < π ⟨i.1, hi⟩
      have hsup_ge : m + 1 ≤ S.sup (lisEndLen π) := by omega
      have hS_ne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        simp [hempty] at hsup_ge
      obtain ⟨j₀, hj₀S, hj₀_max⟩ := Finset.exists_max_image S (lisEndLen π) hS_ne
      have hj₀_sup : S.sup (lisEndLen π) ≤ lisEndLen π j₀ :=
        Finset.sup_le fun j hj ↦ hj₀_max j hj
      obtain ⟨hj₀_range, hj₀_lt_n, _, hpj₀_lt⟩ := Finset.mem_filter.mp hj₀S
      have hj₀_lt_i : j₀ < i.1 := Finset.mem_range.mp hj₀_range
      let j : Fin n := ⟨j₀, hj₀_lt_n⟩
      obtain ⟨g₀, hg₀_le, hg₀_pi_le, hg₀_mono⟩ := ih j (hsup_ge.trans hj₀_sup)
      let gFun : Fin (m + 2) → Fin n := fun u ↦
        if hu : u.1 < m + 1 then g₀ ⟨u.1, hu⟩ else i
      have hg_strict : StrictMono gFun := by
        intro u v huv
        have huv1 : u.1 < v.1 := huv
        dsimp only [gFun]
        split_ifs with hu hv hv
        · exact g₀.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr huv1)
        · exact (hg₀_le ⟨u.1, hu⟩).trans_lt hj₀_lt_i
        · omega
        · omega
      refine ⟨OrderEmbedding.ofStrictMono gFun hg_strict, fun u ↦ ?_, fun u ↦ ?_,
        fun u v huv ↦ ?_⟩
      · simp only [OrderEmbedding.coe_ofStrictMono, gFun]
        split_ifs with hu
        · exact (hg₀_le ⟨u.1, hu⟩).trans hj₀_lt_i.le
        · exact le_rfl
      · simp only [OrderEmbedding.coe_ofStrictMono, gFun]
        split_ifs with hu
        · exact ((hg₀_pi_le ⟨u.1, hu⟩).trans_lt hpj₀_lt).le
        · exact le_rfl
      · have huv1 : u.1 < v.1 := huv
        simp only [Function.comp_apply, OrderEmbedding.coe_ofStrictMono, gFun]
        split_ifs with hu hv hv
        · exact hg₀_mono (Fin.mk_lt_mk.mpr huv1)
        · exact (hg₀_pi_le ⟨u.1, hu⟩).trans_lt hpj₀_lt
        · omega
        · omega

private lemma lisEndLen_le_maxPlanarMatchingSize {k n : ℕ} (π : Fin n ↪ Fin k) (i : Fin n) :
    lisEndLen π i.1 ≤ maxPlanarMatchingSize (subgraphOfEmbedding π) := by
  set m := lisEndLen π i.1
  obtain ⟨g, _, _, hmono⟩ := exists_strictMono_of_lisEndLen π m i le_rfl
  refine (le_maxPlanarMatchingSize_subgraphOfEmbedding_iff π m).mpr
    ⟨Finset.univ.image g, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
  · intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨u, _, rfl⟩ := hx
    obtain ⟨v, _, rfl⟩ := hy
    exact hmono (g.lt_iff_lt.mp hxy)

private lemma strictAntiOn_of_lisEndLen_eq {k n : ℕ} (π : Fin n ↪ Fin k) (m : ℕ) :
    StrictAntiOn π {i : Fin n | lisEndLen π i.1 = m} := by
  intro i hi j hj hij
  rw [Set.mem_ofPred_eq] at hi hj
  rcases lt_trichotomy (π j) (π i) with hlt | heq | hgt
  · exact hlt
  · exact False.elim (hij.ne (π.injective heq).symm)
  · have hlen := lisEndLen_lt_of_lt π hij hgt
    omega

private lemma strictAntiOn_eq_of_image_eq {α β : Type*} [LinearOrder α] [LinearOrder β]
    {I : Finset α} {f g : α → β} (hf : StrictAntiOn f (I : Set α))
    (hg : StrictAntiOn g (I : Set α)) (himg : I.image f = I.image g) :
    ∀ x ∈ I, f x = g x := by
  classical
  have hmain : ∀ (s : ℕ) (J : Finset α), J.card = s →
      StrictAntiOn f (J : Set α) → StrictAntiOn g (J : Set α) →
      J.image f = J.image g → ∀ x ∈ J, f x = g x := by
    intro s
    induction s with
    | zero =>
      intro J hcard _ _ _ x hx
      rw [Finset.card_eq_zero.mp hcard] at hx
      exact False.elim (Finset.notMem_empty x hx)
    | succ s ih =>
      intro J hcard hfJ hgJ himgJ x hx
      have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      let x₀ : α := J.min' hJne
      have hx₀ : x₀ ∈ J := Finset.min'_mem J hJne
      have hfx₀_le : f x₀ ≤ g x₀ := by
        have hmem_g : f x₀ ∈ J.image g := himgJ ▸ Finset.mem_image_of_mem f hx₀
        obtain ⟨z, hzJ, hgz⟩ := Finset.mem_image.mp hmem_g
        rw [← hgz]
        rcases eq_or_lt_of_le (Finset.min'_le J z hzJ) with heq | hlt
        · rw [← heq]
        · exact (hgJ hx₀ hzJ hlt).le
      have hgx₀_le : g x₀ ≤ f x₀ := by
        have hmem_f : g x₀ ∈ J.image f := himgJ.symm ▸ Finset.mem_image_of_mem g hx₀
        obtain ⟨z, hzJ, hfz⟩ := Finset.mem_image.mp hmem_f
        rw [← hfz]
        rcases eq_or_lt_of_le (Finset.min'_le J z hzJ) with heq | hlt
        · rw [← heq]
        · exact (hfJ hx₀ hzJ hlt).le
      have hfx₀ : f x₀ = g x₀ := le_antisymm hfx₀_le hgx₀_le
      rcases eq_or_lt_of_le (Finset.min'_le J x hx) with heq_x | hlt_x
      · rw [← heq_x]
        exact hfx₀
      · let J' : Finset α := J.erase x₀
        have hJ'_card : J'.card = s := by
          rw [Finset.card_erase_of_mem hx₀, hcard]
          omega
        have hfJ' : StrictAntiOn f (J' : Set α) :=
          hfJ.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
        have hgJ' : StrictAntiOn g (J' : Set α) :=
          hgJ.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))
        have hf_erase : J'.image f = (J.image f).erase (f x₀) := by
          ext y
          simp only [J', Finset.mem_image, Finset.mem_erase]
          refine ⟨?_, ?_⟩
          · rintro ⟨z, ⟨hzne, hzJ⟩, rfl⟩
            exact ⟨fun hfeq ↦ hzne (hfJ.injOn hx₀ hzJ hfeq.symm).symm, ⟨z, hzJ, rfl⟩⟩
          · rintro ⟨hyne, ⟨z, hzJ, rfl⟩⟩
            exact ⟨z, ⟨fun hzeq ↦ hyne (congrArg f hzeq), hzJ⟩, rfl⟩
        have hg_erase : J'.image g = (J.image g).erase (g x₀) := by
          ext y
          simp only [J', Finset.mem_image, Finset.mem_erase]
          refine ⟨?_, ?_⟩
          · rintro ⟨z, ⟨hzne, hzJ⟩, rfl⟩
            exact ⟨fun hgeq ↦ hzne (hgJ.injOn hx₀ hzJ hgeq.symm).symm, ⟨z, hzJ, rfl⟩⟩
          · rintro ⟨hyne, ⟨z, hzJ, rfl⟩⟩
            exact ⟨z, ⟨fun hzeq ↦ hyne (congrArg g hzeq), hzJ⟩, rfl⟩
        have himgJ' : J'.image f = J'.image g := by
          rw [hf_erase, hg_erase, himgJ, hfx₀]
        have hx' : x ∈ J' := Finset.mem_erase.mpr ⟨hlt_x.ne', hx⟩
        exact ih J' hJ'_card hfJ' hgJ' himgJ' x hx'
  exact hmain I.card I rfl hf hg himg

private lemma orderIsoOfFin_val_congr {α : Type*} [LinearOrder α] {S₁ S₂ : Finset α}
    (hS : S₁ = S₂) {n : ℕ} (h1 : S₁.card = n) (h2 : S₂.card = n) (kIdx : Fin n) :
    (S₁.orderIsoOfFin h1 kIdx).1 = (S₂.orderIsoOfFin h2 kIdx).1 := by
  subst hS
  rfl

private lemma card_bounded_lisEndLen_le (k n M : ℕ) :
    (Finset.univ.filter fun π : Fin n ↪ Fin k ↦ ∀ i : Fin n, lisEndLen π i.1 ≤ M).card ≤
      Nat.choose k n * (M ^ 2) ^ n := by
  classical
  let Dom := Finset.univ.filter fun π : Fin n ↪ Fin k ↦ ∀ i : Fin n, lisEndLen π i.1 ≤ M
  let Cod := (Finset.univ : Finset (Fin n → Fin M)) ×ˢ
    ((Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ S.card = n) ×ˢ
      (Finset.univ : Finset (Fin n → Fin M)))
  by_cases hM0 : M = 0
  · subst hM0
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hempty : Dom = ∅ := by
        ext π
        simp only [Dom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro h0
        have h1 := one_le_lisEndLen π 0
        have h2 : lisEndLen π 0 ≤ 0 := h0 ⟨0, Nat.pos_of_ne_zero hn0⟩
        omega
      change Dom.card ≤ _
      rw [hempty]
      simp
  · have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
    let encVal : (Fin n ↪ Fin k) →
        (Fin n → Fin M) × Finset (Fin k) × (Fin n → Fin M) := fun π ↦
      (fun i ↦ ⟨(lisEndLen π i.1 - 1) % M, Nat.mod_lt _ hMpos⟩,
        Finset.univ.image π,
        fun i ↦
          let S := Finset.univ.image π
          let iso : Fin n ≃o S := S.orderIsoOfFin (by
            rw [Finset.card_image_of_injective _ π.injective, Finset.card_univ, Fintype.card_fin])
          let x : Fin n := Classical.choose (Finset.mem_image.mp (iso i).2)
          ⟨(lisEndLen π x.1 - 1) % M, Nat.mod_lt _ hMpos⟩)
    have henc_mem : ∀ π ∈ Dom, encVal π ∈ Cod := by
      intro π _
      simp only [Cod, encVal, Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and,
        and_true]
      rw [Finset.card_image_of_injective _ π.injective, Finset.card_univ, Fintype.card_fin]
    have henc_inj : Set.InjOn encVal (Dom : Set (Fin n ↪ Fin k)) := by
      intro π₁ hπ₁ π₂ hπ₂ heq
      simp only [Finset.mem_coe, Dom, Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hπ₂
      have hc_eq : (encVal π₁).1 = (encVal π₂).1 := congrArg Prod.fst heq
      have hS_eq : (encVal π₁).2.1 = (encVal π₂).2.1 := congrArg (fun p ↦ p.2.1) heq
      have hd_eq : (encVal π₁).2.2 = (encVal π₂).2.2 := congrArg (fun p ↦ p.2.2) heq
      have hlen_eq : ∀ i : Fin n, lisEndLen π₁ i.1 = lisEndLen π₂ i.1 := by
        intro i
        have hci := congrArg Fin.val (congrFun hc_eq i)
        dsimp only [encVal] at hci
        have h1₁ := one_le_lisEndLen π₁ i.1
        have h1₂ := one_le_lisEndLen π₂ i.1
        have h2₁ := hπ₁ i
        have h2₂ := hπ₂ i
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hci
        omega
      ext i
      let m : ℕ := lisEndLen π₁ i.1
      let I : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ lisEndLen π₁ u.1 = m
      have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      have hfI : StrictAntiOn π₁ (I : Set (Fin n)) := by
        have hI1 : (I : Set (Fin n)) = {u : Fin n | lisEndLen π₁ u.1 = m} := by
          ext u
          simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq]
        rw [hI1]
        exact strictAntiOn_of_lisEndLen_eq π₁ m
      have hgI : StrictAntiOn π₂ (I : Set (Fin n)) := by
        have hI2 : (I : Set (Fin n)) = {u : Fin n | lisEndLen π₂ u.1 = m} := by
          ext u
          simp only [I, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq, hlen_eq u]
        rw [hI2]
        exact strictAntiOn_of_lisEndLen_eq π₂ m
      have himg_eq : I.image π₁ = I.image π₂ := by
        have hS12 : Finset.univ.image π₁ = Finset.univ.image π₂ := hS_eq
        let S1 := Finset.univ.image π₁
        have hcard1 : S1.card = n := by
          rw [Finset.card_image_of_injective _ π₁.injective, Finset.card_univ, Fintype.card_fin]
        let iso1 : Fin n ≃o S1 := S1.orderIsoOfFin hcard1
        let S2 := Finset.univ.image π₂
        have hcard2 : S2.card = n := by
          rw [Finset.card_image_of_injective _ π₂.injective, Finset.card_univ, Fintype.card_fin]
        let iso2 : Fin n ≃o S2 := S2.orderIsoOfFin hcard2
        have hS_iso_all : ∀ kIdx : Fin n, (iso1 kIdx).1 = (iso2 kIdx).1 :=
          fun kIdx ↦ orderIsoOfFin_val_congr hS12 hcard1 hcard2 kIdx
        ext y
        simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rintro ⟨u₁, hlen1, rfl⟩
          have hyS1 : π₁ u₁ ∈ S1 := Finset.mem_image_of_mem π₁ (Finset.mem_univ u₁)
          let idx : Fin n := iso1.symm ⟨π₁ u₁, hyS1⟩
          have hdi := congrArg Fin.val (congrFun hd_eq idx)
          dsimp only [encVal] at hdi
          have hx1_spec := Classical.choose_spec
            (Finset.mem_image.mp (iso1 idx).2)
          have hiso1_idx : (iso1 idx).1 = π₁ u₁ :=
            congrArg Subtype.val (iso1.apply_symm_apply ⟨π₁ u₁, hyS1⟩)
          have hx1_eq : Classical.choose (Finset.mem_image.mp (iso1 idx).2) = u₁ :=
            π₁.injective (hx1_spec.2.trans hiso1_idx)
          let u₂ : Fin n := Classical.choose (Finset.mem_image.mp (iso2 idx).2)
          have hu₂_spec := Classical.choose_spec (Finset.mem_image.mp (iso2 idx).2)
          have hlen_u₂ : lisEndLen π₁ u₂.1 = m := by
            change (lisEndLen π₁ (Classical.choose (Finset.mem_image.mp (iso1 idx).2)).1 - 1) % M =
              (lisEndLen π₂ u₂.1 - 1) % M at hdi
            rw [hx1_eq] at hdi
            have h1a := one_le_lisEndLen π₁ u₁.1
            have h1b := one_le_lisEndLen π₂ u₂.1
            have h2a := hπ₁ u₁
            have h2b := hπ₂ u₂
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdi
            have h12 := hlen_eq u₂
            omega
          refine ⟨u₂, hlen_u₂, ?_⟩
          exact hu₂_spec.2.trans ((hS_iso_all idx).symm.trans hiso1_idx)
        · rintro ⟨u₂, hlen2, rfl⟩
          have hyS2 : π₂ u₂ ∈ Finset.univ.image π₂ :=
            Finset.mem_image_of_mem π₂ (Finset.mem_univ u₂)
          have hyS1 : π₂ u₂ ∈ S1 := by
            dsimp only [S1]
            rw [hS12]
            exact hyS2
          let idx : Fin n := iso1.symm ⟨π₂ u₂, hyS1⟩
          have hdi := congrArg Fin.val (congrFun hd_eq idx)
          dsimp only [encVal] at hdi
          have hiso1_idx : (iso1 idx).1 = π₂ u₂ :=
            congrArg Subtype.val (iso1.apply_symm_apply ⟨π₂ u₂, hyS1⟩)
          let u₁ : Fin n := Classical.choose (Finset.mem_image.mp (iso1 idx).2)
          have hu₁_spec := Classical.choose_spec (Finset.mem_image.mp (iso1 idx).2)
          let u₂' : Fin n := Classical.choose (Finset.mem_image.mp (iso2 idx).2)
          have hu₂'_spec := Classical.choose_spec (Finset.mem_image.mp (iso2 idx).2)
          have hu₂'_eq : u₂' = u₂ :=
            π₂.injective (hu₂'_spec.2.trans ((hS_iso_all idx).symm.trans hiso1_idx))
          have hlen_u₁ : lisEndLen π₁ u₁.1 = m := by
            change (lisEndLen π₁ u₁.1 - 1) % M = (lisEndLen π₂ u₂'.1 - 1) % M at hdi
            rw [hu₂'_eq] at hdi
            have h1a := one_le_lisEndLen π₁ u₁.1
            have h1b := one_le_lisEndLen π₂ u₂.1
            have h2a := hπ₁ u₁
            have h2b := hπ₂ u₂
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hdi
            have h12 := hlen_eq u₂
            omega
          exact ⟨u₁, hlen_u₁, hu₁_spec.2.trans hiso1_idx⟩
      exact congrArg Fin.val (strictAntiOn_eq_of_image_eq hfI hgI himg_eq i hiI)
    have hcard_le : Dom.card ≤ Cod.card := Finset.card_le_card_of_injOn encVal henc_mem henc_inj
    have hCod_card : Cod.card = Nat.choose k n * (M ^ 2) ^ n := by
      have hchoose : ((Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ S.card = n)).card =
          Nat.choose k n := by
        have hset : (Finset.univ : Finset (Finset (Fin k))).filter (fun S ↦ S.card = n) =
            Finset.powersetCard n (Finset.univ : Finset (Fin k)) := by
          ext S
          simp
        rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      simp only [Cod, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        hchoose]
      ring
    exact hcard_le.trans_eq hCod_card

/-- **Patience-sorting lower-tail bound**: for `1 ≤ n ≤ k` and any `M : ℕ`,
`P(T_n ≤ M) ≤ ((M^2 * exp 1) / n)^n`. -/
theorem uniformInjectionMeasure_real_dependentPlanarMatchingRV_le {k n : ℕ}
    (hn1 : 1 ≤ n) (hnk : n ≤ k) (M : ℕ) :
    (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
      dependentPlanarMatchingRV k n π ≤ (M : ℝ)} ≤
      (((M : ℝ) ^ 2 * Real.exp 1) / (n : ℝ)) ^ n := by
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hsub : {π : Fin n ↪ Fin k | dependentPlanarMatchingRV k n π ≤ (M : ℝ)} ⊆
      ((Finset.univ.filter fun π : Fin n ↪ Fin k ↦ ∀ i : Fin n, lisEndLen π i.1 ≤ M) :
        Set (Fin n ↪ Fin k)) := by
    intro π hπ
    rw [Set.mem_ofPred_eq, dependentPlanarMatchingRV_apply] at hπ
    have hM_ge : maxPlanarMatchingSize (subgraphOfEmbedding π) ≤ M := by exact_mod_cast hπ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    exact (lisEndLen_le_maxPlanarMatchingSize π i).trans hM_ge
  have hmeas_le : (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
      dependentPlanarMatchingRV k n π ≤ (M : ℝ)} ≤
      ((Nat.choose k n : ℝ) * ((M : ℝ) ^ 2) ^ n) / (k.descFactorial n : ℝ) := by
    calc
      (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
          dependentPlanarMatchingRV k n π ≤ (M : ℝ)}
        ≤ (uniformInjectionMeasure k n).real
            ((Finset.univ.filter fun π : Fin n ↪ Fin k ↦
              ∀ i : Fin n, lisEndLen π i.1 ≤ M) : Set (Fin n ↪ Fin k)) :=
          measureReal_mono hsub
      _ = ((Finset.univ.filter fun π : Fin n ↪ Fin k ↦
            ∀ i : Fin n, lisEndLen π i.1 ≤ M).card : ℝ) / (k.descFactorial n : ℝ) := by
          rw [uniformInjectionMeasure_real_apply k n _]
          congr 1
          rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      _ ≤ ((Nat.choose k n * (M ^ 2) ^ n : ℕ) : ℝ) / (k.descFactorial n : ℝ) := by
          gcongr
          exact card_bounded_lisEndLen_le k n M
      _ = ((Nat.choose k n : ℝ) * ((M : ℝ) ^ 2) ^ n) / (k.descFactorial n : ℝ) := by
          push_cast
          rfl
  have hdesc_eq : (k.descFactorial n : ℝ) = (Nat.choose k n : ℝ) * (n.factorial : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose k n).trans (mul_comm _ _)
  have hchoose_pos : (0 : ℝ) < (Nat.choose k n : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hnk)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsimp : ((Nat.choose k n : ℝ) * ((M : ℝ) ^ 2) ^ n) / (k.descFactorial n : ℝ) =
      (((M : ℝ) ^ 2) ^ n) / (n.factorial : ℝ) := by
    rw [hdesc_eq]
    field_simp [hchoose_pos.ne', hfac_pos.ne']
  have hfac_bound : (((M : ℝ) ^ 2) ^ n) / (n.factorial : ℝ) ≤
      (((M : ℝ) ^ 2 * Real.exp 1) / (n : ℝ)) ^ n := by
    have hpow := pow_le_factorial_mul_exp n
    have hexp_n : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
      rw [← Real.exp_nat_mul]
      simp
    rw [hexp_n] at hpow
    rw [div_pow, mul_pow, div_le_div_iff₀ hfac_pos (pow_pos hn_pos n)]
    calc
      ((M : ℝ) ^ 2) ^ n * (n : ℝ) ^ n
        ≤ ((M : ℝ) ^ 2) ^ n * ((n.factorial : ℝ) * (Real.exp 1) ^ n) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (((M : ℝ) ^ 2) ^ n * (Real.exp 1) ^ n) * (n.factorial : ℝ) := by ring
  exact hmeas_le.trans (hsimp.le.trans hfac_bound)

end PatienceCover

/-! ### General lower-tail concentration bound in Theorem 3.1(b) -/

section GeneralLowerTail

private lemma dependentPlanarMatchingRV_general_lower_tail_small_u {k n : ℕ}
    (hn10 : 10 ≤ n) (hnk : n ≤ k) {b : ℝ} (hb2 : 2 < b)
    (hu_le : Real.sqrt (b * Real.log n / (n : ℝ)) ≤ 1 / 48) :
    1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
      (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
        Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ dependentPlanarMatchingRV k n π} := by
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hb_pos : 0 < b := by linarith
  have hblog_pos : 0 < b * Real.log n := mul_pos hb_pos hlog_pos
  have hu_def : ∀ u : ℝ, u = Real.sqrt (b * Real.log n / (n : ℝ)) →
      1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
        (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
          Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ dependentPlanarMatchingRV k n π} := by
    intro u hu
    have hu_pos : 0 < u := by
      rw [hu]
      exact Real.sqrt_pos.mpr (div_pos hblog_pos hn_pos)
    have husq : u ^ 2 = b * Real.log n / (n : ℝ) := by
      rw [hu, Real.sq_sqrt (div_nonneg hblog_pos.le hn_pos.le)]
    have husq_n : u ^ 2 * (n : ℝ) = b * Real.log n := by
      rw [husq, div_mul_cancel₀ _ hn_pos.ne']
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hlog_ge : (1 / 2 : ℝ) < Real.log n :=
      hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hun_gt3 : 3 < u * (n : ℝ) := by
      have hbn : 1 < b * Real.log n := by nlinarith only [hb2, hlog_ge]
      have hn_ge10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      have hsq_gt9 : (3 : ℝ) ^ 2 < (u * (n : ℝ)) ^ 2 := by
        calc
          (3 : ℝ) ^ 2 = 9 := by norm_num
          _ < 1 * 10 := by norm_num
          _ ≤ b * Real.log n * (n : ℝ) := by nlinarith only [hbn, hn_ge10]
          _ = (u * (n : ℝ)) ^ 2 := by
              calc
                b * Real.log n * (n : ℝ) = (u ^ 2 * (n : ℝ)) * (n : ℝ) := by rw [husq_n]
                _ = (u * (n : ℝ)) ^ 2 := by ring
      have hun_pos : 0 < u * (n : ℝ) := mul_pos hu_pos hn_pos
      nlinarith only [hsq_gt9, hun_pos]
    generalize ht_def : ⌊u * (1 - u) * (n : ℝ)⌋₊ = t
    generalize hs_def : (k * t) / n = s
    have hu_le' : u ≤ 1 / 48 := hu ▸ hu_le
    have h1mu_pos : 0 < 1 - u := by linarith only [hu_le']
    have h1mu_le1 : 1 - u ≤ 1 := by linarith only [hu_pos]
    have hu1mu_pos : 0 < u * (1 - u) := mul_pos hu_pos h1mu_pos
    have hu1mu_le : u * (1 - u) ≤ 1 / 48 := by
      nlinarith only [hu_pos, hu_le', h1mu_pos, h1mu_le1]
    have ht_le : (t : ℝ) ≤ u * (1 - u) * (n : ℝ) := by
      rw [← ht_def]
      exact Nat.floor_le (by positivity)
    have ht_gt : u * (1 - u) * (n : ℝ) - 1 < (t : ℝ) := by
      rw [← ht_def]
      linarith [Nat.lt_floor_add_one (u * (1 - u) * (n : ℝ))]
    have ht_gt1 : (1 : ℝ) < (t : ℝ) := by
      nlinarith only [hun_gt3, hu_le', ht_gt]
    have ht2 : 2 ≤ t := by
      have : (1 : ℕ) < t := Nat.one_lt_cast.mp ht_gt1
      omega
    have ht1 : 1 ≤ t := by omega
    have htn : t ≤ n := by
      have : (t : ℝ) ≤ (n : ℝ) := by nlinarith only [ht_le, hu1mu_le, hn_pos]
      exact Nat.cast_le.mp this
    have hsn_le : (s : ℝ) * (n : ℝ) ≤ (k : ℝ) * (t : ℝ) := by
      rw [← hs_def]
      exact_mod_cast Nat.div_mul_le_self (k * t) n
    have hsn_gt : (k : ℝ) * (t : ℝ) - (n : ℝ) < (s : ℝ) * (n : ℝ) := by
      have hlt : k * t < (s + 1) * n := by
        rw [← hs_def]
        exact (Nat.lt_mul_div_succ (k * t) hn1).trans_eq (mul_comm _ _)
      have hlt_real : (k : ℝ) * (t : ℝ) < ((s : ℝ) + 1) * (n : ℝ) := by exact_mod_cast hlt
      linarith
    have hs1 : 1 ≤ s := by
      have : t ≤ s := by
        rw [← hs_def]
        exact (Nat.le_div_iff_mul_le hn1).mpr ((Nat.mul_le_mul_left t hnk).trans_eq (mul_comm _ _))
      exact ht1.trans this
    have hsk : s ≤ k := by
      have hmul : s * n ≤ k * n := by
        rw [← hs_def]
        exact (Nat.div_mul_le_self (k * t) n).trans (Nat.mul_le_mul_left k htn)
      exact Nat.le_of_mul_le_mul_right hmul hn1
    have hnk_real : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hnk
    have hk_pos : (0 : ℝ) < (k : ℝ) := hn_pos.trans_le hnk_real
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
    have hstk : ((s + t : ℝ) / (k : ℝ)) ≤ 1 / 8 := by
      have hs_le : (s : ℝ) ≤ (k : ℝ) * (t : ℝ) / (n : ℝ) := (le_div_iff₀ hn_pos).mpr hsn_le
      have ht_le_kt : (t : ℝ) ≤ (k : ℝ) * (t : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have hmul := mul_le_mul_of_nonneg_left hnk_real ht_pos.le
        linarith [mul_comm (t : ℝ) (k : ℝ)]
      rw [div_le_iff₀ hk_pos]
      have h2t_le : 2 * (t : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) := by
        nlinarith only [ht_le, hu1mu_le, hn_pos]
      have h1 : 2 * ((k : ℝ) * (t : ℝ) / (n : ℝ)) ≤ (1 / 8 : ℝ) * (k : ℝ) := by
        have hmul_k := mul_le_mul_of_nonneg_left h2t_le hk_pos.le
        have hrew : (k : ℝ) * (2 * (t : ℝ)) = (2 * ((k : ℝ) * (t : ℝ) / (n : ℝ))) * (n : ℝ) := by
          field_simp [hn_pos.ne']
        have hrew2 : (k : ℝ) * ((1 / 8 : ℝ) * (n : ℝ)) = ((1 / 8 : ℝ) * (k : ℝ)) * (n : ℝ) := by
          ring
        rw [hrew, hrew2] at hmul_k
        exact le_of_mul_le_mul_right hmul_k hn_pos
      linarith
    have hnt_ge_target : Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ ((n / t : ℕ) : ℝ) := by
      have hsqrt_inv : Real.sqrt ((n : ℝ) / (b * Real.log n)) = 1 / u := by
        rw [hu, Real.sqrt_div hn_pos.le, Real.sqrt_div hblog_pos.le, one_div_div]
      rw [hsqrt_inv]
      have hnt_gt : (n : ℝ) / (t : ℝ) - 1 < ((n / t : ℕ) : ℝ) := by
        have hlt : n < (n / t + 1) * t :=
          (Nat.lt_mul_div_succ n ht1).trans_eq (mul_comm _ _)
        have hlt_real : (n : ℝ) < (((n / t : ℕ) : ℝ) + 1) * (t : ℝ) := by exact_mod_cast hlt
        have hdiv : (n : ℝ) / (t : ℝ) < ((n / t : ℕ) : ℝ) + 1 := (div_lt_iff₀ ht_pos).mpr hlt_real
        linarith
      have hdiv_ge : 1 / (u * (1 - u)) ≤ (n : ℝ) / (t : ℝ) := by
        rw [div_le_div_iff₀ hu1mu_pos ht_pos]
        linarith [one_mul (t : ℝ)]
      have h1u_le : 1 / u ≤ 1 / (u * (1 - u)) - 1 := by
        have halg : 1 / (u * (1 - u)) - 1 - 1 / u = u / (1 - u) := by
          field_simp [hu_pos.ne', h1mu_pos.ne']
          ring
        have hnn : 0 ≤ u / (1 - u) := div_nonneg hu_pos.le h1mu_pos.le
        linarith
      linarith
    have hfloor : ((n / t : ℕ) : ℝ) * (1 - Real.exp (-((s : ℝ) * (t : ℝ)) / (k : ℝ) +
        4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2)) ≤
        ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) := by
      have h := segmentedHitCountRV_mean_lower_bound_floor ht1 htn hnk
      simpa only [hs_def] using h
    have hexp_bound : ((n / t : ℕ) : ℝ) * Real.exp (-((s : ℝ) * (t : ℝ)) / (k : ℝ) +
        4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2) ≤
        Real.exp (-((b / 2 - 1) * Real.log n)) := by
      have hst_lb : u ^ 2 * (1 - u) ^ 2 * (n : ℝ) - 1 / 16 ≤
          ((s : ℝ) * (t : ℝ)) / (k : ℝ) := by
        have hs_gt : (k : ℝ) * (t : ℝ) / (n : ℝ) - 1 < (s : ℝ) := by
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hn_pos]
          linarith
        have hmul_gt : ((k : ℝ) * (t : ℝ) / (n : ℝ) - 1) * (t : ℝ) ≤ (s : ℝ) * (t : ℝ) :=
          mul_le_mul_of_nonneg_right hs_gt.le (Nat.cast_nonneg t)
        have hdiv_gt : (t : ℝ) ^ 2 / (n : ℝ) - (t : ℝ) / (k : ℝ) ≤
            ((s : ℝ) * (t : ℝ)) / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]
          have h1 : ((t : ℝ) ^ 2 / (n : ℝ) - (t : ℝ) / (k : ℝ)) * (k : ℝ) =
              ((k : ℝ) * (t : ℝ) / (n : ℝ) - 1) * (t : ℝ) := by
            field_simp [hn_pos.ne', hk_pos.ne']
          linarith
        have htsq_lb : (u * (1 - u) * (n : ℝ)) ^ 2 - 2 * u * (1 - u) * (n : ℝ) ≤ (t : ℝ) ^ 2 := by
          have hnn : 0 ≤ u * (1 - u) * (n : ℝ) - 1 := by
            nlinarith only [hun_gt3, hu_le']
          have hsq := pow_le_pow_left₀ hnn ht_gt.le 2
          nlinarith only [hsq]
        have ht2_div : u ^ 2 * (1 - u) ^ 2 * (n : ℝ) - 2 * u * (1 - u) ≤
            (t : ℝ) ^ 2 / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]
          have h1 : (u ^ 2 * (1 - u) ^ 2 * (n : ℝ) - 2 * u * (1 - u)) * (n : ℝ) =
              (u * (1 - u) * (n : ℝ)) ^ 2 - 2 * u * (1 - u) * (n : ℝ) := by ring
          linarith
        have htk_le : (t : ℝ) / (k : ℝ) ≤ u * (1 - u) := by
          rw [div_le_iff₀ hk_pos]
          have htk_n : (t : ℝ) ≤ u * (1 - u) * (k : ℝ) := by
            nlinarith only [ht_le, hnk_real, hu1mu_pos]
          linarith
        have h3u_le : 3 * (u * (1 - u)) ≤ 1 / 16 := by
          linarith only [hu1mu_le]
        linarith
      have hrem_ub : 4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2 ≤
          16 * u ^ 3 * (1 - u) ^ 3 * (n : ℝ) := by
        have hst_sum : (s + t : ℝ) * (n : ℝ) ≤ 2 * (k : ℝ) * (t : ℝ) := by
          have h2 : (n : ℝ) * (t : ℝ) ≤ (k : ℝ) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right hnk_real (Nat.cast_nonneg t)
          linarith [mul_comm (t : ℝ) (n : ℝ)]
        rw [div_le_iff₀ (sq_pos_of_pos hk_pos)]
        have h1 : ((s + t : ℝ) * (n : ℝ)) ^ 2 ≤ (2 * (k : ℝ) * (t : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hst_sum 2
        have ht3_le : (t : ℝ) ^ 3 ≤ (u * (1 - u) * (n : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 3
        have h1_mul := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) t)
        have hst_t3 : (s + t : ℝ) ^ 2 * (t : ℝ) * (n : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 * (t : ℝ) ^ 3 := by
          linarith [show ((s + t : ℝ) * (n : ℝ)) ^ 2 * (t : ℝ) =
              (s + t : ℝ) ^ 2 * (t : ℝ) * (n : ℝ) ^ 2 by ring,
            show (2 * (k : ℝ) * (t : ℝ)) ^ 2 * (t : ℝ) =
              4 * (k : ℝ) ^ 2 * (t : ℝ) ^ 3 by ring]
        have ht3_k2 : 4 * (k : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤
            4 * (k : ℝ) ^ 2 * (u * (1 - u) * (n : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left ht3_le (by positivity)
        have hfinal : 4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) * (n : ℝ) ^ 2 ≤
            16 * u ^ 3 * (1 - u) ^ 3 * (n : ℝ) * (k : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
          have hid : 4 * (4 * (k : ℝ) ^ 2 * (u * (1 - u) * (n : ℝ)) ^ 3) =
              16 * u ^ 3 * (1 - u) ^ 3 * (n : ℝ) * (k : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
          linarith
        exact le_of_mul_le_mul_right hfinal (sq_pos_of_pos hn_pos)
      have hcoeff : (1 / 2 : ℝ) * (b * Real.log n) ≤
          u ^ 2 * (1 - u) ^ 2 * (n : ℝ) - 16 * u ^ 3 * (1 - u) ^ 3 * (n : ℝ) := by
        have hfactor : u ^ 2 * (1 - u) ^ 2 * (n : ℝ) - 16 * u ^ 3 * (1 - u) ^ 3 * (n : ℝ) =
            ((1 - u) ^ 2 * (1 - 16 * u * (1 - u))) * (u ^ 2 * (n : ℝ)) := by ring
        have hsq_lb : (9 / 10 : ℝ) ≤ (1 - u) ^ 2 := by
          nlinarith only [hu_pos, hu_le']
        have hlin_lb : (2 / 3 : ℝ) ≤ 1 - 16 * u * (1 - u) := by
          nlinarith only [hu_pos, hu_le', h1mu_pos, h1mu_le1]
        have hconst : (1 / 2 : ℝ) ≤ (1 - u) ^ 2 * (1 - 16 * u * (1 - u)) := by
          nlinarith only [hsq_lb, hlin_lb]
        rw [hfactor, husq_n]
        exact mul_le_mul_of_nonneg_right hconst hblog_pos.le
      have hexp_arg : -((s : ℝ) * (t : ℝ)) / (k : ℝ) +
          4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2 ≤
          -((b / 2) * Real.log n) + 1 / 16 := by
        have hneg_div : -((s : ℝ) * (t : ℝ)) / (k : ℝ) = -(((s : ℝ) * (t : ℝ)) / (k : ℝ)) := by ring
        linarith
      have hnt_half : ((n / t : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have hdiv : n / t ≤ n / 2 := Nat.div_le_div_left ht2 (by decide)
        have hcast : ((n / t : ℕ) : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := Nat.cast_le.mpr hdiv
        have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast Nat.div_mul_le_self n 2
        exact hcast.trans h2
      have hexp16 : Real.exp (1 / 16 : ℝ) ≤ 2 := by
        have h1 : 1 - (1 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 16 : ℝ))
          linarith
        rw [Real.exp_neg, ← one_div] at h1
        have hmul : (1 - (1 / 16 : ℝ)) * Real.exp (1 / 16 : ℝ) ≤ 1 :=
          (le_div_iff₀ (Real.exp_pos (1 / 16 : ℝ))).mp h1
        linarith
      have hn_exp : (n : ℝ) * Real.exp (-((b / 2) * Real.log n)) =
          Real.exp (-((b / 2 - 1) * Real.log n)) := by
        have hlog : Real.exp (Real.log n) = (n : ℝ) := Real.exp_log hn_pos
        calc
          (n : ℝ) * Real.exp (-((b / 2) * Real.log n))
            = Real.exp (Real.log n) * Real.exp (-((b / 2) * Real.log n)) := by rw [hlog]
          _ = Real.exp (Real.log n + -((b / 2) * Real.log n)) := (Real.exp_add _ _).symm
          _ = Real.exp (-((b / 2 - 1) * Real.log n)) := by ring_nf
      calc
        ((n / t : ℕ) : ℝ) * Real.exp (-((s : ℝ) * (t : ℝ)) / (k : ℝ) +
            4 * ((s + t : ℝ) ^ 2 * (t : ℝ)) / (k : ℝ) ^ 2)
          ≤ ((n : ℝ) / 2) * Real.exp (-((b / 2) * Real.log n) + 1 / 16) :=
            mul_le_mul hnt_half (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
        _ = ((n : ℝ) / 2) * (Real.exp (-((b / 2) * Real.log n)) * Real.exp (1 / 16 : ℝ)) := by
            rw [Real.exp_add]
        _ ≤ ((n : ℝ) / 2) * (Real.exp (-((b / 2) * Real.log n)) * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp16 (Real.exp_pos _).le) (by positivity)
        _ = (n : ℝ) * Real.exp (-((b / 2) * Real.log n)) := by ring
        _ = Real.exp (-((b / 2 - 1) * Real.log n)) := hn_exp
    let I : ℕ := n / t
    let E_all : Set (Fin n ↪ Fin k) := {π | segmentedHitCountRV k n t s π = (I : ℝ)}
    have hE_sub : E_all ⊆ {π : Fin n ↪ Fin k |
        Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ dependentPlanarMatchingRV k n π} := by
      intro π hπ
      rw [Set.mem_ofPred_eq] at hπ ⊢
      have hseg_le := segmentedHitCountRV_le_dependentPlanarMatchingRV (k := k) (n := n) (t := t)
        (s := s) π
      linarith
    have hcompl_le : (uniformInjectionMeasure k n).real E_allᶜ ≤
        (I : ℝ) - ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) := by
      let Y : (Fin n ↪ Fin k) → ℝ := fun π ↦ (I : ℝ) - segmentedHitCountRV k n t s π
      have hY_nonneg : ∀ π, 0 ≤ Y π := fun π ↦ by
        have h1 := segmentedHitCountRV_le_min (k := k) (n := n) (t := t) (s := s) π
        have h2 : ((min (n / t) (k / s) : ℕ) : ℝ) ≤ (I : ℝ) :=
          Nat.cast_le.mpr (min_le_left _ _)
        dsimp only [Y]
        linarith
      have hY_int : Integrable Y (uniformInjectionMeasure k n) :=
        (integrable_const _).sub (integrable_segmentedHitCountRV k n t s)
      have hsub_markov : E_allᶜ ⊆ {π | 1 ≤ Y π} := by
        intro π hπ
        rw [Set.mem_compl_iff, Set.mem_ofPred_eq] at hπ
        rw [Set.mem_ofPred_eq]
        have hnat_ne : segmentedHitCount (subgraphOfEmbedding π) t s ≠ I := by
          intro heq
          apply hπ
          rw [segmentedHitCountRV_apply, heq]
        have hnat_le : segmentedHitCount (subgraphOfEmbedding π) t s ≤ I := by
          have h1 := segmentedHitCountRV_le_min (k := k) (n := n) (t := t) (s := s) π
          have h2 : ((min (n / t) (k / s) : ℕ) : ℝ) ≤ (I : ℝ) :=
            Nat.cast_le.mpr (min_le_left _ _)
          rw [segmentedHitCountRV_apply] at h1
          exact_mod_cast (h1.trans h2)
        have hnat_lt : segmentedHitCount (subgraphOfEmbedding π) t s + 1 ≤ I := by omega
        have hcast : segmentedHitCountRV k n t s π + 1 ≤ (I : ℝ) := by
          rw [segmentedHitCountRV_apply]
          exact_mod_cast hnat_lt
        dsimp only [Y]
        linarith
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hY_nonneg) hY_int (1 : ℝ)
      rw [one_mul] at hmarkov
      have hint_Y : ∫ π, Y π ∂(uniformInjectionMeasure k n) =
          (I : ℝ) - ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) := by
        dsimp only [Y]
        rw [integral_sub (integrable_const _) (integrable_segmentedHitCountRV k n t s),
          integral_const, probReal_univ, one_smul]
      exact (measureReal_mono hsub_markov).trans (hmarkov.trans_eq hint_Y)
    have hE_meas : MeasurableSet E_all := (Set.toFinite _).measurableSet
    have hprob_E : 1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
        (uniformInjectionMeasure k n).real E_all := by
      have hcompl_eq : (uniformInjectionMeasure k n).real E_allᶜ =
          1 - (uniformInjectionMeasure k n).real E_all := probReal_compl_eq_one_sub hE_meas
      have hdiff : (I : ℝ) - ∫ π, segmentedHitCountRV k n t s π ∂(uniformInjectionMeasure k n) ≤
          Real.exp (-((b / 2 - 1) * Real.log n)) := by
        dsimp only [I] at hfloor ⊢
        linarith
      linarith
    exact hprob_E.trans (measureReal_mono hE_sub)
  exact hu_def _ rfl

private lemma dependentPlanarMatchingRV_general_lower_tail_medium_u {k n : ℕ}
    (hn2 : 2 ≤ n) (hnk : n ≤ k) {b : ℝ} (hb2 : 2 < b)
    (hb_ub : b ≤ (n : ℝ) / (32 ^ 2 * Real.log n))
    (hu_gt : 1 / 48 < Real.sqrt (b * Real.log n / (n : ℝ))) :
    1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
      (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
        Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ dependentPlanarMatchingRV k n π} := by
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hb_pos : 0 < b := by linarith
  have hblog_pos : 0 < b * Real.log n := mul_pos hb_pos hlog_pos
  have hblog_le : b * Real.log n ≤ (n : ℝ) / 1024 := by
    have h1 := (le_div_iff₀ (by positivity)).mp hb_ub
    linarith
  have hn_gt_2048log : 2048 * Real.log n < (n : ℝ) := by
    have h1 : 2 * Real.log n < b * Real.log n := mul_lt_mul_of_pos_right hb2 hlog_pos
    linarith
  have hn_ge_19800 : 19800 ≤ n := by
    by_contra hlt
    push Not at hlt
    have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    by_cases hn_1024 : n ≤ 1024
    · have hlog_ge : Real.log 2 ≤ Real.log n :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
      have hn_le_real : (n : ℝ) ≤ 1024 := by exact_mod_cast hn_1024
      linarith
    · by_cases hn_8192 : n ≤ 8192
      · have hlog_ge : Real.log 1024 ≤ Real.log n :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 1024 ≤ n))
        have h1024 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) := by norm_num
        have hlog1024 : Real.log 1024 = 10 * Real.log 2 := by
          rw [h1024, Real.log_pow]
          norm_num
        have hn_le_real : (n : ℝ) ≤ 8192 := by exact_mod_cast hn_8192
        linarith
      · by_cases hn_18450 : n ≤ 18450
        · have hlog_ge : Real.log 8192 ≤ Real.log n :=
            Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 8192 ≤ n))
          have h8192 : (8192 : ℝ) = (2 : ℝ) ^ (13 : ℕ) := by norm_num
          have hlog8192 : Real.log 8192 = 13 * Real.log 2 := by
            rw [h8192, Real.log_pow]
            norm_num
          have hn_le_real : (n : ℝ) ≤ 18450 := by exact_mod_cast hn_18450
          linarith
        · have hlog_ge : Real.log 16384 ≤ Real.log n :=
            Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 16384 ≤ n))
          have h16384 : (16384 : ℝ) = (2 : ℝ) ^ (14 : ℕ) := by norm_num
          have hlog16384 : Real.log 16384 = 14 * Real.log 2 := by
            rw [h16384, Real.log_pow]
            norm_num
          have hn_lt_real : (n : ℝ) < 19800 := by exact_mod_cast hlt
          linarith
  have hu_le_32 : Real.sqrt (b * Real.log n / (n : ℝ)) ≤ 1 / 32 := by
    have hdiv_le : b * Real.log n / (n : ℝ) ≤ (1 / 32 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hn_pos]
      linarith
    calc
      Real.sqrt (b * Real.log n / (n : ℝ)) ≤ Real.sqrt ((1 / 32 : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt hdiv_le
      _ = 1 / 32 := Real.sqrt_sq (by norm_num)
  have htarget_le_48 : Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ 48 := by
    have hsqrt_inv : Real.sqrt ((n : ℝ) / (b * Real.log n)) =
        1 / Real.sqrt (b * Real.log n / (n : ℝ)) := by
      rw [Real.sqrt_div hn_pos.le, Real.sqrt_div hblog_pos.le, one_div_div]
    rw [hsqrt_inv, div_le_iff₀ (by linarith)]
    linarith
  let E_low : Set (Fin n ↪ Fin k) := {π | dependentPlanarMatchingRV k n π ≤ (47 : ℝ)}
  have hE_meas : MeasurableSet E_low := (Set.toFinite _).measurableSet
  have hcompl_sub : E_lowᶜ ⊆ {π : Fin n ↪ Fin k |
      Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ dependentPlanarMatchingRV k n π} := by
    intro π hπ
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hπ
    rw [Set.mem_ofPred_eq]
    have hnat_gt : 47 < maxPlanarMatchingSize (subgraphOfEmbedding π) := by
      rw [dependentPlanarMatchingRV_apply] at hπ
      exact_mod_cast hπ
    have hnat_ge : (48 : ℝ) ≤ dependentPlanarMatchingRV k n π := by
      rw [dependentPlanarMatchingRV_apply]
      exact_mod_cast hnat_gt
    exact htarget_le_48.trans hnat_ge
  have hpat := uniformInjectionMeasure_real_dependentPlanarMatchingRV_le hn1 hnk 47
  have hbase_le : (((47 : ℝ) ^ 2 * Real.exp 1) / (n : ℝ)) ≤ Real.exp (-1) := by
    have he1 : Real.exp 1 < 272 / 100 := by
      have h := Real.exp_one_lt_d9
      linarith
    have he_inv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith)
    have hn_ge_real : (19800 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_19800
    have hnum_le : ((47 : ℝ) ^ 2 * Real.exp 1) / (n : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      linarith
    exact hnum_le.trans he_inv
  have hpow_le : (((47 : ℝ) ^ 2 * Real.exp 1) / (n : ℝ)) ^ n ≤
      Real.exp (-((b / 2 - 1) * Real.log n)) := by
    calc
      (((47 : ℝ) ^ 2 * Real.exp 1) / (n : ℝ)) ^ n
        ≤ (Real.exp (-1)) ^ n := pow_le_pow_left₀ (by positivity) hbase_le n
      _ = Real.exp (-(n : ℝ)) := by
          rw [← Real.exp_nat_mul]
          ring_nf
      _ ≤ Real.exp (-((b / 2 - 1) * Real.log n)) := by
          apply Real.exp_le_exp.mpr
          linarith
  have hprob_compl : 1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
      (uniformInjectionMeasure k n).real E_lowᶜ := by
    rw [probReal_compl_eq_one_sub hE_meas]
    have hE_le : (uniformInjectionMeasure k n).real E_low ≤
        Real.exp (-((b / 2 - 1) * Real.log n)) := hpat.trans hpow_le
    linarith
  exact hprob_compl.trans (measureReal_mono hcompl_sub)

/-- **Theorem 3.1(b) (`\eqref{low_bounds_gen}`)**: for every `2 ≤ n ≤ k` and every `b : ℝ`
satisfying `2 < b ≤ n / (32^2 * log n)`,
`P(T_n ≥ √(n / (b * log n))) ≥ 1 - exp (-((b / 2 - 1) * log n))`. -/
theorem dependentPlanarMatchingRV_general_lower_tail {k n : ℕ}
    (hn2 : 2 ≤ n) (hnk : n ≤ k) {b : ℝ} (hb2 : 2 < b)
    (hb_ub : b ≤ (n : ℝ) / (32 ^ 2 * Real.log n)) :
    1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
      (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
        Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ dependentPlanarMatchingRV k n π} := by
  have hn10 : 10 ≤ n := by
    by_contra hlt
    push Not at hlt
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have h := Real.log_two_gt_d9
      linarith
    have hlog_ge : (1 / 2 : ℝ) < Real.log n :=
      hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
    have hlog_pos : 0 < Real.log n := by linarith
    have hblog_le : b * Real.log n ≤ (n : ℝ) / 1024 := by
      have h1 := (le_div_iff₀ (by positivity)).mp hb_ub
      linarith
    have hn_le9 : (n : ℝ) ≤ 9 := by exact_mod_cast (by omega : n ≤ 9)
    nlinarith only [hb2, hlog_ge, hblog_le, hn_le9]
  by_cases hu : Real.sqrt (b * Real.log n / (n : ℝ)) ≤ 1 / 48
  · exact dependentPlanarMatchingRV_general_lower_tail_small_u hn10 hnk hb2 hu
  · exact dependentPlanarMatchingRV_general_lower_tail_medium_u hn2 hnk hb2 hb_ub (not_le.mp hu)

end GeneralLowerTail

/-! ### Complete Theorem 3.1 and non-vacuity witness -/

section MainTheorem

/-- **Theorem 3.1 (`\label{thm_dep}`, complete statement on `Fin n ↪ Fin k`)**:
For every `ε > 0`, there exist positive constants `C₁, C₂ > 0`, `0 < D₀ < 1`, and threshold
`N₀ ≥ 2` such that for all `n ≥ N₀` and `k ≥ n`:
- (`\eqref{mean_bounds}`) `(1 - e⁻¹) √n - 17 / √n ≤ E[T_n] ≤ (e + ε) √n + 1`;
- (`\eqref{dev_bounds}`) `P(T_n ≤ (e + ε) √n + 1) ≥ 1 - e^{-C₁ √n}` and
  `P(T_n ≥ (1 - ε) ((1 - e⁻¹) √n - 17 / √n)) ≥ 1 - min(D₀, C₂ / √n + C₂ n / k)`;
- (`\eqref{low_bounds_gen}`) for every `2 < b ≤ n / (32² log n)`,
  `P(T_n ≥ √(n / (b log n))) ≥ 1 - exp (-((b / 2 - 1) * log n))`. -/
theorem dependentPlanarMatchingRV_asymptotic_and_general_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ (C₁ C₂ D₀ : ℝ) (N₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < D₀ ∧ D₀ < 1 ∧ 2 ≤ N₀ ∧
      ∀ n ≥ N₀, ∀ k ≥ n,
        (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n ≤
          ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) ∧
        ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) ≤
          (Real.exp 1 + ε) * Real.sqrt n + 1 ∧
        1 - Real.exp (-C₁ * Real.sqrt n) ≤
          (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
            dependentPlanarMatchingRV k n π ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} ∧
        1 - min D₀ (C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k : ℝ)) ≤
          (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
            (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤
              dependentPlanarMatchingRV k n π} ∧
        ∀ b : ℝ, 2 < b → b ≤ (n : ℝ) / (32 ^ 2 * Real.log n) →
          1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
            (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
              Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ dependentPlanarMatchingRV k n π} := by
  obtain ⟨C₁, N₁, hC₁, _, hup⟩ := integral_dependentPlanarMatchingRV_le_upper hε
  obtain ⟨C₂, D₀, N₂, hC₂, hD₀_pos, hD₀_lt1, _, hlow⟩ :=
    integral_segmentedHitCountRV_nine_eighths_ge hε
  refine ⟨C₁, C₂, D₀, max 2 (max N₁ N₂), hC₁, hC₂, hD₀_pos, hD₀_lt1, le_max_left _ _, ?_⟩
  intro n hn k hnk
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnN₁ : N₁ ≤ n := ((le_max_left N₁ N₂).trans (le_max_right 2 _)).trans hn
  have hnN₂ : N₂ ≤ n := ((le_max_right N₁ N₂).trans (le_max_right 2 _)).trans hn
  obtain ⟨hprob_up, hmean_up⟩ := hup n hnN₁ k hnk
  obtain ⟨_, hmean_low, hprob_low⟩ := hlow n hnN₂ k hnk
  exact ⟨hmean_low, hmean_up, hprob_up, hprob_low,
    fun b hb2 hb_ub ↦ dependentPlanarMatchingRV_general_lower_tail hn2 hnk hb2 hb_ub⟩

/-- **Theorem 3.1 directly on the canonical subgraph carrier `𝒢_{k,n}`**:
under the uniform probability measure `uniformOn Set.univ` on
`𝒢 k n := {G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph // IsBottomOneRegular G}`,
the maximum planar matching size `T_n(G) = (maxPlanarMatchingSize G.1 : ℝ)` satisfies all three
conclusions (`\eqref{mean_bounds}`, `\eqref{dev_bounds}`, `\eqref{low_bounds_gen}`)
of Theorem 3.1. -/
theorem bottomOneRegular_planarMatching_asymptotic_and_general_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ (C₁ C₂ D₀ : ℝ) (N₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < D₀ ∧ D₀ < 1 ∧ 2 ≤ N₀ ∧
      ∀ n ≥ N₀, ∀ k ≥ n,
        let 𝒢 :=
          {G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph // IsBottomOneRegular G}
        let _ : MeasurableSpace 𝒢 := ⊤
        let _ : DiscreteMeasurableSpace 𝒢 := ⟨fun _ ↦ trivial⟩
        let μ : Measure 𝒢 := uniformOn Set.univ
        let T : 𝒢 → ℝ := fun G ↦ (maxPlanarMatchingSize G.1 : ℝ)
        (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n ≤ ∫ G, T G ∂μ ∧
        ∫ G, T G ∂μ ≤ (Real.exp 1 + ε) * Real.sqrt n + 1 ∧
        1 - Real.exp (-C₁ * Real.sqrt n) ≤
          μ.real {G : 𝒢 | T G ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} ∧
        1 - min D₀ (C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k : ℝ)) ≤
          μ.real {G : 𝒢 |
            (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤ T G} ∧
        ∀ b : ℝ, 2 < b → b ≤ (n : ℝ) / (32 ^ 2 * Real.log n) →
          1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
            μ.real {G : 𝒢 | Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ T G} := by
  obtain ⟨C₁, C₂, D₀, N₀, hC₁, hC₂, hD₀_pos, hD₀_lt1, hN₀, hmain⟩ :=
    dependentPlanarMatchingRV_asymptotic_and_general_bounds hε
  refine ⟨C₁, C₂, D₀, N₀, hC₁, hC₂, hD₀_pos, hD₀_lt1, hN₀, fun n hn k hnk ↦ ?_⟩
  let 𝒢 := {G : (completeBipartiteGraph (Fin n) (Fin k)).Subgraph // IsBottomOneRegular G}
  let _ : MeasurableSpace 𝒢 := ⊤
  let _ : DiscreteMeasurableSpace 𝒢 := ⟨fun _ ↦ trivial⟩
  let μ : Measure 𝒢 := uniformOn Set.univ
  let T : 𝒢 → ℝ := fun G ↦ (maxPlanarMatchingSize G.1 : ℝ)
  let _ : IsProbabilityMeasure (uniformInjectionMeasure k n) :=
    isProbabilityMeasure_uniformInjectionMeasure hnk
  let e := bottomOneRegularEquivEmbedding k n
  let eMeas : (Fin n ↪ Fin k) ≃ᵐ 𝒢 :=
    { toEquiv := e.symm
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have he_mp : MeasurePreserving eMeas (uniformInjectionMeasure k n) μ :=
    { measurable := eMeas.measurable
      map_eq := by
        dsimp only [eMeas, μ]
        rw [uniformInjectionMeasure_def]
        exact e.symm.map_uniformOn_univ }
  have hmeas_eq : ∀ s : Set 𝒢,
      μ.real s = (uniformInjectionMeasure k n).real (e.symm ⁻¹' s) := by
    intro s
    rw [Measure.real, Measure.real, ← he_mp.map_eq,
      Measure.map_apply eMeas.measurable (trivial : MeasurableSet s)]
    rfl
  have hint_eq : ∫ G, T G ∂μ =
      ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) := by
    rw [← he_mp.integral_comp' T]
    rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain n hn k hnk
  change (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n ≤ ∫ G, T G ∂μ ∧
    ∫ G, T G ∂μ ≤ (Real.exp 1 + ε) * Real.sqrt n + 1 ∧
    1 - Real.exp (-C₁ * Real.sqrt n) ≤
      μ.real {G : 𝒢 | T G ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} ∧
    1 - min D₀ (C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k : ℝ)) ≤
      μ.real {G : 𝒢 |
        (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤ T G} ∧
    ∀ b : ℝ, 2 < b → b ≤ (n : ℝ) / (32 ^ 2 * Real.log n) →
      1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
        μ.real {G : 𝒢 | Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ T G}
  simp_rw [hint_eq, hmeas_eq]
  exact ⟨h1, h2, h3, h4, h5⟩

/-- If `k n ≥ n` eventually and `n / k n → 0`, then for every `ε > 0`, the maximum planar matching
size `dependentPlanarMatchingRV (k n) n` lies in the `Θ(√n)` window
`[(1 - ε) * ((1 - e⁻¹) √n - 17 / √n), (e + ε) √n + 1]` with probability tending to `1` as
`n → ∞`. -/
theorem tendsto_dependentPlanarMatchingRV_whp_of_div_tendsto_zero
    {k : ℕ → ℕ} (hk_ge : ∀ᶠ n in Filter.atTop, n ≤ k n)
    (hk_fast : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun n : ℕ ↦ (uniformInjectionMeasure (k n) n).real
        {π : Fin n ↪ Fin (k n) |
          (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤
            dependentPlanarMatchingRV (k n) n π ∧
          dependentPlanarMatchingRV (k n) n π ≤ (Real.exp 1 + ε) * Real.sqrt n + 1})
      Filter.atTop (nhds 1) := by
  obtain ⟨C₁, C₂, D₀, N₀, hC₁, _, _, _, _, hmain⟩ :=
    dependentPlanarMatchingRV_asymptotic_and_general_bounds hε
  let g : ℕ → ℝ := fun n ↦
    1 - (Real.exp (-C₁ * Real.sqrt n) + (C₂ / Real.sqrt n + C₂ * ((n : ℝ) / (k n : ℝ))))
  have hle_ev : ∀ᶠ n in Filter.atTop,
      (uniformInjectionMeasure (k n) n).real
        {π : Fin n ↪ Fin (k n) |
          (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤
            dependentPlanarMatchingRV (k n) n π ∧
          dependentPlanarMatchingRV (k n) n π ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} ≤ 1 := by
    filter_upwards [hk_ge] with n hnk
    let _ : IsProbabilityMeasure (uniformInjectionMeasure (k n) n) :=
      isProbabilityMeasure_uniformInjectionMeasure hnk
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hge_ev : ∀ᶠ n in Filter.atTop,
      g n ≤ (uniformInjectionMeasure (k n) n).real
        {π : Fin n ↪ Fin (k n) |
          (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤
            dependentPlanarMatchingRV (k n) n π ∧
          dependentPlanarMatchingRV (k n) n π ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} := by
    filter_upwards [hk_ge, Filter.eventually_ge_atTop N₀] with n hnk hn
    let _ : IsProbabilityMeasure (uniformInjectionMeasure (k n) n) :=
      isProbabilityMeasure_uniformInjectionMeasure hnk
    obtain ⟨_, _, hprob_up, hprob_low, _⟩ := hmain n hn (k n) hnk
    let A : Set (Fin n ↪ Fin (k n)) := {π |
      (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤
        dependentPlanarMatchingRV (k n) n π}
    let B : Set (Fin n ↪ Fin (k n)) := {π |
      dependentPlanarMatchingRV (k n) n π ≤ (Real.exp 1 + ε) * Real.sqrt n + 1}
    have hA_meas : MeasurableSet A := (Set.toFinite _).measurableSet
    have hB_meas : MeasurableSet B := (Set.toFinite _).measurableSet
    have hAB_meas : MeasurableSet (A ∩ B) := hA_meas.inter hB_meas
    have hunion : (uniformInjectionMeasure (k n) n).real (A ∩ B)ᶜ ≤
        (uniformInjectionMeasure (k n) n).real Aᶜ +
          (uniformInjectionMeasure (k n) n).real Bᶜ := by
      rw [Set.compl_inter]
      exact measureReal_union_le Aᶜ Bᶜ
    rw [probReal_compl_eq_one_sub hAB_meas, probReal_compl_eq_one_sub hA_meas,
      probReal_compl_eq_one_sub hB_meas] at hunion
    have hmin_le : min D₀ (C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k n : ℝ)) ≤
        C₂ / Real.sqrt n + C₂ * ((n : ℝ) / (k n : ℝ)) := by
      rw [← mul_div_assoc]
      exact min_le_right _ _
    have htarget :
        (uniformInjectionMeasure (k n) n).real (A ∩ B) =
          (uniformInjectionMeasure (k n) n).real
            {π : Fin n ↪ Fin (k n) |
              (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤
                dependentPlanarMatchingRV (k n) n π ∧
              dependentPlanarMatchingRV (k n) n π ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} := rfl
    rw [← htarget]
    dsimp only [g]
    linarith
  have hsqrt : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt n) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hexp : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-C₁ * Real.sqrt n))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (hsqrt.const_mul_atTop_of_neg (neg_lt_zero.mpr hC₁))
  have hinv_sqrt : Filter.Tendsto (fun n : ℕ ↦ (Real.sqrt n)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hsqrt
  have hdiv_sqrt : Filter.Tendsto (fun n : ℕ ↦ C₂ / Real.sqrt n) Filter.atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv_sqrt.const_mul C₂
  have hdiv_k : Filter.Tendsto (fun n : ℕ ↦ C₂ * ((n : ℝ) / (k n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hk_fast.const_mul C₂
  have hsum : Filter.Tendsto
      (fun n : ℕ ↦
        Real.exp (-C₁ * Real.sqrt n) + (C₂ / Real.sqrt n + C₂ * ((n : ℝ) / (k n : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hexp.add (hdiv_sqrt.add hdiv_k)
  have hg : Filter.Tendsto g Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_const_nhds hge_ev hle_ev

/-- Constant-multiple $\Theta(\sqrt{n})$ high-probability corollary (`icrtam_234_fin.tex:274`):
if `k n ≥ n` eventually and `n / k n → 0` as `n → ∞`, then there exist constants `0 < c₁ < c₂`
such that `P(c₁ * √n ≤ T_n ≤ c₂ * √n) → 1` as `n → ∞`. -/
theorem tendsto_dependentPlanarMatchingRV_const_sqrt_whp_of_div_tendsto_zero
    {k : ℕ → ℕ} (hk_ge : ∀ᶠ n in Filter.atTop, n ≤ k n)
    (hk_fast : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (k n : ℝ)) Filter.atTop (nhds 0)) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (uniformInjectionMeasure (k n) n).real
          {π : Fin n ↪ Fin (k n) |
            c₁ * Real.sqrt n ≤ dependentPlanarMatchingRV (k n) n π ∧
            dependentPlanarMatchingRV (k n) n π ≤ c₂ * Real.sqrt n})
        Filter.atTop (nhds 1) := by
  refine ⟨1 / 4, 4, by norm_num, by norm_num, ?_⟩
  have hwin := tendsto_dependentPlanarMatchingRV_whp_of_div_tendsto_zero hk_ge hk_fast
    (by norm_num : (0 : ℝ) < 1 / 2)
  have he1_gt : (271 / 100 : ℝ) < Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have he1_lt : Real.exp 1 < 272 / 100 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hexp_neg1_lt : Real.exp (-1) < (1 : ℝ) / (271 / 100 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he1_gt
  have hle_ev : ∀ᶠ n in Filter.atTop,
      (uniformInjectionMeasure (k n) n).real
        {π : Fin n ↪ Fin (k n) |
          (1 / 4 : ℝ) * Real.sqrt n ≤ dependentPlanarMatchingRV (k n) n π ∧
          dependentPlanarMatchingRV (k n) n π ≤ (4 : ℝ) * Real.sqrt n} ≤ 1 := by
    filter_upwards [hk_ge] with n hnk
    let _ : IsProbabilityMeasure (uniformInjectionMeasure (k n) n) :=
      isProbabilityMeasure_uniformInjectionMeasure hnk
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hge_ev : ∀ᶠ n in Filter.atTop,
      (uniformInjectionMeasure (k n) n).real
        {π : Fin n ↪ Fin (k n) |
          (1 - (1 / 2 : ℝ)) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤
            dependentPlanarMatchingRV (k n) n π ∧
          dependentPlanarMatchingRV (k n) n π ≤ (Real.exp 1 + 1 / 2) * Real.sqrt n + 1} ≤
      (uniformInjectionMeasure (k n) n).real
        {π : Fin n ↪ Fin (k n) |
          (1 / 4 : ℝ) * Real.sqrt n ≤ dependentPlanarMatchingRV (k n) n π ∧
          dependentPlanarMatchingRV (k n) n π ≤ (4 : ℝ) * Real.sqrt n} := by
    filter_upwards [hk_ge, Filter.eventually_ge_atTop 40000] with n hnk hn
    let _ : IsProbabilityMeasure (uniformInjectionMeasure (k n) n) :=
      isProbabilityMeasure_uniformInjectionMeasure hnk
    have hn_real : (40000 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hsqrt_ge : (200 : ℝ) ≤ Real.sqrt n := by
      calc
        (200 : ℝ) = Real.sqrt ((200 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt n := Real.sqrt_le_sqrt (by linarith)
    have h17 : 17 / Real.sqrt n ≤ 17 / 200 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge
    refine measureReal_mono fun π ⟨hlo, hhi⟩ ↦ ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hwin tendsto_const_nhds hge_ev hle_ev

private noncomputable def permEquivSelfEmbedding (n : ℕ) :
    Equiv.Perm (Fin n) ≃ (Fin n ↪ Fin n) :=
  Equiv.ofBijective (fun σ : Equiv.Perm (Fin n) ↦ σ.toEmbedding)
    ⟨fun _ _ h ↦ Equiv.ext fun i ↦ DFunLike.congr_fun h i,
     fun π ↦ ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp π.injective),
       DFunLike.ext _ _ fun _ ↦ rfl⟩⟩

/-- **Permutation LIS identification (`k = n`, `icrtam_234_fin.tex:258, 435`)**: for any
permutation `σ : Equiv.Perm (Fin n)`, the maximum planar matching size of
`subgraphOfEmbedding σ.toEmbedding` equals the longest increasing subsequence length `σ.lis`. -/
theorem maxPlanarMatchingSize_subgraphOfEmbedding_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    maxPlanarMatchingSize (subgraphOfEmbedding σ.toEmbedding) = σ.lis := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hscard, hmono⟩ :=
      (le_maxPlanarMatchingSize_subgraphOfEmbedding_iff σ.toEmbedding
        (maxPlanarMatchingSize (subgraphOfEmbedding σ.toEmbedding))).mp le_rfl
    exact hscard ▸ Equiv.Perm.card_le_lis hmono
  · obtain ⟨s, hmono, hscard⟩ := Equiv.Perm.exists_card_eq_lis σ
    exact (le_maxPlanarMatchingSize_subgraphOfEmbedding_iff σ.toEmbedding σ.lis).mpr
      ⟨s, hscard, hmono⟩

/-- **Theorem 3.1 specialized to `k = n` on `Equiv.Perm (Fin n)`**:
for a uniformly random permutation `σ` of `Fin n` under `Equiv.Perm.uniformMeasure (Fin n)`,
its longest increasing subsequence length `σ.lis` satisfies `\eqref{mean_bounds}`,
`\eqref{dev_bounds}` (with `k = n`), and `\eqref{low_bounds_gen}`. -/
theorem perm_lis_asymptotic_and_general_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ (C₁ C₂ D₀ : ℝ) (N₀ : ℕ), 0 < C₁ ∧ 0 < C₂ ∧ 0 < D₀ ∧ D₀ < 1 ∧ 2 ≤ N₀ ∧
      ∀ n ≥ N₀,
        let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        let _ : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
        let μ : Measure (Equiv.Perm (Fin n)) := Equiv.Perm.uniformMeasure (Fin n)
        (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n ≤ ∫ σ, (σ.lis : ℝ) ∂μ ∧
        ∫ σ, (σ.lis : ℝ) ∂μ ≤ (Real.exp 1 + ε) * Real.sqrt n + 1 ∧
        1 - Real.exp (-C₁ * Real.sqrt n) ≤
          μ.real {σ : Equiv.Perm (Fin n) | (σ.lis : ℝ) ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} ∧
        1 - min D₀ (C₂ / Real.sqrt n + C₂) ≤
          μ.real {σ : Equiv.Perm (Fin n) |
            (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤ (σ.lis : ℝ)} ∧
        ∀ b : ℝ, 2 < b → b ≤ (n : ℝ) / (32 ^ 2 * Real.log n) →
          1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
            μ.real {σ : Equiv.Perm (Fin n) |
              Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ (σ.lis : ℝ)} := by
  obtain ⟨C₁, C₂, D₀, N₀, hC₁, hC₂, hD₀_pos, hD₀_lt1, hN₀, hmain⟩ :=
    dependentPlanarMatchingRV_asymptotic_and_general_bounds hε
  refine ⟨C₁, C₂, D₀, N₀, hC₁, hC₂, hD₀_pos, hD₀_lt1, hN₀, fun n hn ↦ ?_⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  let μ : Measure (Equiv.Perm (Fin n)) := Equiv.Perm.uniformMeasure (Fin n)
  let _ : IsProbabilityMeasure (uniformInjectionMeasure n n) :=
    isProbabilityMeasure_uniformInjectionMeasure le_rfl
  let e := permEquivSelfEmbedding n
  let eMeas : Equiv.Perm (Fin n) ≃ᵐ (Fin n ↪ Fin n) :=
    { toEquiv := e
      measurable_toFun := Measurable.of_discrete
      measurable_invFun := Measurable.of_discrete }
  have he_mp : MeasurePreserving eMeas μ (uniformInjectionMeasure n n) :=
    { measurable := eMeas.measurable
      map_eq := by
        dsimp only [eMeas, μ, e]
        rw [Equiv.Perm.uniformMeasure_def, uniformInjectionMeasure_def]
        exact (permEquivSelfEmbedding n).map_uniformOn_univ }
  have hrv_comp : ∀ σ : Equiv.Perm (Fin n),
      dependentPlanarMatchingRV n n (eMeas σ) = (σ.lis : ℝ) := fun σ ↦ by
    have hσ : eMeas σ = σ.toEmbedding := rfl
    rw [hσ, dependentPlanarMatchingRV_apply, maxPlanarMatchingSize_subgraphOfEmbedding_perm]
  have hint_eq : ∫ σ, (σ.lis : ℝ) ∂μ =
      ∫ π, dependentPlanarMatchingRV n n π ∂(uniformInjectionMeasure n n) := by
    rw [← he_mp.integral_comp' (dependentPlanarMatchingRV n n)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ (hrv_comp σ).symm)
  have hmeas_eq : ∀ P : ℝ → Prop,
      μ.real {σ : Equiv.Perm (Fin n) | P (σ.lis : ℝ)} =
        (uniformInjectionMeasure n n).real
          {π : Fin n ↪ Fin n | P (dependentPlanarMatchingRV n n π)} := by
    intro P
    have hpre : {σ : Equiv.Perm (Fin n) | P (σ.lis : ℝ)} =
        eMeas ⁻¹' {π : Fin n ↪ Fin n | P (dependentPlanarMatchingRV n n π)} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hrv_comp σ]
    rw [hpre, Measure.real, Measure.real, ← he_mp.map_eq,
      Measure.map_apply eMeas.measurable (Set.toFinite _).measurableSet]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain n hn n le_rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_self : C₂ * (n : ℝ) / (n : ℝ) = C₂ := mul_div_cancel_right₀ C₂ hn_pos.ne'
  rw [hdiv_self] at h4
  change (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n ≤ ∫ σ, (σ.lis : ℝ) ∂μ ∧
    ∫ σ, (σ.lis : ℝ) ∂μ ≤ (Real.exp 1 + ε) * Real.sqrt n + 1 ∧
    1 - Real.exp (-C₁ * Real.sqrt n) ≤
      μ.real {σ : Equiv.Perm (Fin n) | (σ.lis : ℝ) ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} ∧
    1 - min D₀ (C₂ / Real.sqrt n + C₂) ≤
      μ.real {σ : Equiv.Perm (Fin n) |
        (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤ (σ.lis : ℝ)} ∧
    ∀ b : ℝ, 2 < b → b ≤ (n : ℝ) / (32 ^ 2 * Real.log n) →
      1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
        μ.real {σ : Equiv.Perm (Fin n) | Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ (σ.lis : ℝ)}
  rw [hint_eq, hmeas_eq (· ≤ (Real.exp 1 + ε) * Real.sqrt n + 1),
    hmeas_eq ((1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤ ·)]
  refine ⟨h1, h2, h3, h4, fun b hb2 hb_ub ↦ ?_⟩
  rw [hmeas_eq (Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ ·)]
  exact h5 b hb2 hb_ub

/-- **Joint non-vacuity witness for Theorem 3.1**: the general lower-tail regime `2 ≤ n < k`
with `2 < b ≤ n / (32^2 * log n)` is inhabited on `(n, k, b) = (50000, 100000, 3)`, and for every
`ε > 0`, Theorem 3.1's asymptotic parameters `(C₁, C₂, D₀, N₀)` are jointly inhabited on genuine
enlarged bipartite graphs (`n = max N₀ 50000`, `k = 2 * n`, `b = 3`). -/
theorem exists_nontrivial_dependentPlanarMatchingRV_witness :
    (∃ (n k : ℕ) (b : ℝ), 2 ≤ n ∧ n < k ∧ 2 < b ∧ b ≤ (n : ℝ) / (32 ^ 2 * Real.log n) ∧
      1 - Real.exp (-((b / 2 - 1) * Real.log n)) ≤
        (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
          Real.sqrt ((n : ℝ) / (b * Real.log n)) ≤ dependentPlanarMatchingRV k n π}) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ (C₁ C₂ D₀ : ℝ) (N₀ n k : ℕ),
      0 < C₁ ∧ 0 < C₂ ∧ 0 < D₀ ∧ D₀ < 1 ∧ 2 ≤ N₀ ∧ N₀ ≤ n ∧ n < k ∧
      (3 : ℝ) ≤ (n : ℝ) / (32 ^ 2 * Real.log n) ∧
      (1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n ≤
        ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) ∧
      ∫ π, dependentPlanarMatchingRV k n π ∂(uniformInjectionMeasure k n) ≤
        (Real.exp 1 + ε) * Real.sqrt n + 1 ∧
      1 - Real.exp (-C₁ * Real.sqrt n) ≤
        (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
          dependentPlanarMatchingRV k n π ≤ (Real.exp 1 + ε) * Real.sqrt n + 1} ∧
      1 - min D₀ (C₂ / Real.sqrt n + C₂ * (n : ℝ) / (k : ℝ)) ≤
        (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
          (1 - ε) * ((1 - Real.exp (-1)) * Real.sqrt n - 17 / Real.sqrt n) ≤
            dependentPlanarMatchingRV k n π} ∧
      1 - Real.exp (-(((3 : ℝ) / 2 - 1) * Real.log n)) ≤
        (uniformInjectionMeasure k n).real {π : Fin n ↪ Fin k |
          Real.sqrt ((n : ℝ) / (3 * Real.log n)) ≤ dependentPlanarMatchingRV k n π}) := by
  have hb_of_ge : ∀ n : ℕ, 50000 ≤ n → (3 : ℝ) ≤ (n : ℝ) / (32 ^ 2 * Real.log n) := by
    intro n hn
    have hn_real : (50000 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
    have hlog_9216 : Real.log 9216 ≤ 10 := by
      have h1 : (9216 : ℝ) ≤ (2 : ℝ) ^ (14 : ℕ) := by norm_num
      have hlog14 : Real.log ((2 : ℝ) ^ (14 : ℕ)) = 14 * Real.log 2 := by
        rw [Real.log_pow]
        norm_num
      have hlog2 : Real.log 2 < 7 / 10 := by
        have h := Real.log_two_lt_d9
        linarith
      have hmono := Real.log_le_log (by norm_num) h1
      linarith
    have hlog_quot : Real.log ((n : ℝ) / 9216) ≤ (n : ℝ) / 9216 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_split : Real.log n = Real.log 9216 + Real.log ((n : ℝ) / 9216) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      ring
    have hlog_ub : 3 * Real.log n ≤ (n : ℝ) / 1024 := by linarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine ⟨⟨50000, 100000, 3, by decide, by decide, by norm_num, hb_of_ge 50000 le_rfl,
      dependentPlanarMatchingRV_general_lower_tail (by decide) (by decide) (by norm_num)
        (hb_of_ge 50000 le_rfl)⟩, fun {ε} hε ↦ ?_⟩
  obtain ⟨C₁, C₂, D₀, N₀, hC₁, hC₂, hD₀_pos, hD₀_lt1, hN₀, hmain⟩ :=
    dependentPlanarMatchingRV_asymptotic_and_general_bounds hε
  set n : ℕ := max N₀ 50000
  have hn50 : 50000 ≤ n := le_max_right _ _
  have hn_pos : 0 < n := by omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := hmain n (le_max_left _ _) (2 * n) (by omega)
  have hb3 := hb_of_ge n hn50
  exact ⟨C₁, C₂, D₀, N₀, n, 2 * n, hC₁, hC₂, hD₀_pos, hD₀_lt1, hN₀, le_max_left _ _,
    by omega, hb3, h1, h2, h3, h4, h5 3 (by norm_num) hb3⟩

end MainTheorem

end Papers.arxiv_2301_04798
