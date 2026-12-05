module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. G. Styrt, "Groups $\Gamma_n^4$:
   algebraic properties", arXiv:2309.17317, https://arxiv.org/abs/2309.17317v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Papers.arxiv_2309_17317.Basic
import Mathlib.Tactic.Group

/-!
# Conjugacy Equivalence, Lemma `\ref{eqv}`, and Central Commutators $c^{(K)}$

This module develops the first half of Section 2 of O. G. Styrt, *Groups $\Gamma_n^4$:
algebraic properties* (`arXiv:2309.17317`):

* the conjugacy equivalence relation `conjRel` ($\sim_a$) on $\Gamma_n^4$ and the equivalence of
  conditions (1)--(4);
* Lemma `\ref{eqv}` (`conjRel_of_mem_genSetOf_insert` and `conjRel_of_mem_iUnion_genSetOf`):
  for $n \ge 6$, $P \in C_{[n]}^4$, $K \in C_P^3$, and $s \in S_P$, all elements of
  $\bigcup_{k' \notin P} S_{K \sqcup \{k'\}}$ are $\sim_s$-equivalent;
* Lemma `\ref{com}` (`commElem`, `commElem_eq_commutator`, `commElem_mul_self`,
  `commElem_mem_center`): for $n \ge 6$ and $K \in C_{[n]}^3$, all commutators $[s_i, s_j]$
  with $s_i \in S_{K \sqcup \{i\}}$, $s_j \in S_{K \sqcup \{j\}}$, $i \neq j \notin K$, equal a
  single involution $c^{(K)}$, which is central in $\Gamma_n^4$ for $n \ge 7$;
* the central normal subgroup `centralCommSubgroup` $H = \langle c^{(K)} : K \in C_{[n]}^3 \rangle$.

## Main declarations

* `Papers.arxiv_2309_17317.conjRel`: the equivalence relation $\sim_a$ on $\Gamma_n^4$.
* `Papers.arxiv_2309_17317.conjRel_of_mem_iUnion_genSetOf`: Lemma `\ref{eqv}`.
* `Papers.arxiv_2309_17317.commElem`: the commutator involution $c^{(K)}$.
* `Papers.arxiv_2309_17317.commElem_eq_commutator` and
  `Papers.arxiv_2309_17317.commElem_mem_center`: Lemma `\ref{com}`.
* `Papers.arxiv_2309_17317.centralCommSubgroup`: the subgroup $H \le \Gamma_n^4$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.17317`), Section 2,
lines 326--395 (`\label{eqv}`, and definition of $H$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_17317

open scoped commutatorElement

/-! ### 1. The Conjugacy Equivalence Relation $\sim_a$ -/

/-- For `a, x, y : Gamma4 n`, `conjRel a x y` (`x ~_a y`) holds when `x⁻¹ * y` centralizes `a`. -/
def conjRel {n : ℕ} (a x y : Gamma4 n) : Prop :=
  x⁻¹ * y ∈ Subgroup.centralizer ({a} : Set (Gamma4 n))

/-- Definitional unfolding of `conjRel`. -/
theorem conjRel_def {n : ℕ} (a x y : Gamma4 n) :
    conjRel a x y = (x⁻¹ * y ∈ Subgroup.centralizer ({a} : Set (Gamma4 n))) := by
  unfold conjRel; rfl

/-- Condition (1): `x ~_a y ↔ x⁻¹ * y ∈ Z(a)`. -/
@[simp, grind =]
theorem conjRel_iff_mem_centralizer {n : ℕ} {a x y : Gamma4 n} :
    conjRel a x y ↔ x⁻¹ * y ∈ Subgroup.centralizer ({a} : Set (Gamma4 n)) := by
  unfold conjRel; rfl

/-- Condition (2): `x ~_a y ↔ x * a * x⁻¹ = y * a * y⁻¹`. -/
theorem conjRel_iff_conj_eq {n : ℕ} {a x y : Gamma4 n} :
    conjRel a x y ↔ x * a * x⁻¹ = y * a * y⁻¹ := by
  rw [conjRel_iff_mem_centralizer, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    calc
      x * a * x⁻¹ = x * (a * (x⁻¹ * y)) * y⁻¹ := by group
      _ = x * (x⁻¹ * y * a) * y⁻¹ := by rw [← h]
      _ = y * a * y⁻¹ := by group
  · intro h
    calc
      x⁻¹ * y * a = x⁻¹ * (y * a * y⁻¹) * y := by group
      _ = x⁻¹ * (x * a * x⁻¹) * y := by rw [← h]
      _ = a * (x⁻¹ * y) := by group

/-- Condition (3): `x ~_a y ↔ ⁅x, a⁆ = ⁅y, a⁆`. -/
theorem conjRel_iff_commutator_left {n : ℕ} {a x y : Gamma4 n} :
    conjRel a x y ↔ ⁅x, a⁆ = ⁅y, a⁆ := by
  rw [conjRel_iff_conj_eq, commutatorElement_def, commutatorElement_def]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_right_cancel h⟩

/-- Condition (4): `x ~_a y ↔ ⁅a, x⁆ = ⁅a, y⁆`. -/
theorem conjRel_iff_commutator_right {n : ℕ} {a x y : Gamma4 n} :
    conjRel a x y ↔ ⁅a, x⁆ = ⁅a, y⁆ := by
  rw [conjRel_iff_commutator_left, ← commutatorElement_inv x a, ← commutatorElement_inv y a,
    inv_inj]

/-- Reflexivity of `conjRel a`. -/
theorem conjRel_refl {n : ℕ} (a x : Gamma4 n) : conjRel a x x := by
  rw [conjRel_iff_conj_eq]

/-- Symmetry of `conjRel a`. -/
theorem conjRel.symm {n : ℕ} {a x y : Gamma4 n} (h : conjRel a x y) : conjRel a y x := by
  rw [conjRel_iff_conj_eq] at h ⊢
  exact h.symm

/-- Transitivity of `conjRel a`. -/
theorem conjRel.trans {n : ℕ} {a x y z : Gamma4 n} (h₁ : conjRel a x y) (h₂ : conjRel a y z) :
    conjRel a x z := by
  rw [conjRel_iff_conj_eq] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- For fixed `a`, `conjRel a` is an equivalence relation on `Gamma4 n`. -/
theorem equivalence_conjRel {n : ℕ} (a : Gamma4 n) : Equivalence (conjRel a) where
  refl := conjRel_refl a
  symm := conjRel.symm
  trans := conjRel.trans

/-! ### 2. Generators $t_{k' k}$ on $K \sqcup \{k'\}$ and Lemma `\ref{eqv}` -/

private lemma gen_congr {n : ℕ} {i₁ i₂ j₁ j₂ k₁ k₂ l₁ l₂ : Fin n}
    (hi : i₁ = i₂) (hj : j₁ = j₂) (hk : k₁ = k₂) (hl : l₁ = l₂)
    {hij₁ : i₁ ≠ j₁} {hik₁ : i₁ ≠ k₁} {hil₁ : i₁ ≠ l₁}
    {hjk₁ : j₁ ≠ k₁} {hjl₁ : j₁ ≠ l₁} {hkl₁ : k₁ ≠ l₁}
    {hij₂ : i₂ ≠ j₂} {hik₂ : i₂ ≠ k₂} {hil₂ : i₂ ≠ l₂}
    {hjk₂ : j₂ ≠ k₂} {hjl₂ : j₂ ≠ l₂} {hkl₂ : k₂ ≠ l₂} :
    gen i₁ j₁ k₁ l₁ hij₁ hik₁ hil₁ hjk₁ hjl₁ hkl₁ =
      gen i₂ j₂ k₂ l₂ hij₂ hik₂ hil₂ hjk₂ hjl₂ hkl₂ := by
  subst hi hj hk hl; rfl

private lemma card_insert_eq_four {n : ℕ} {K : Finset (Fin n)} (hK : K.card = 3)
    {k' : Fin n} (hk' : k' ∉ K) : (insert k' K).card = 4 := by
  rw [Finset.card_insert_of_notMem hk', hK]

private noncomputable def tGen {n : ℕ} {K : Finset (Fin n)} (hK : K.card = 3)
    {k' k : Fin n} (hk' : k' ∉ K) (hk : k ∈ K) : Gamma4 n :=
  let hKe : (K.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk, hK]
  let e : Fin 2 ↪o Fin n := (K.erase k).orderEmbOfFin hKe
  have hi_mem : e 0 ∈ K.erase k := Finset.orderEmbOfFin_mem (K.erase k) hKe 0
  have hj_mem : e 1 ∈ K.erase k := Finset.orderEmbOfFin_mem (K.erase k) hKe 1
  have hk'i : k' ≠ e 0 := fun h ↦ hk' (h ▸ Finset.mem_of_mem_erase hi_mem)
  have hk'k : k' ≠ k := fun h ↦ hk' (h ▸ hk)
  have hk'j : k' ≠ e 1 := fun h ↦ hk' (h ▸ Finset.mem_of_mem_erase hj_mem)
  have hik : e 0 ≠ k := (Finset.mem_erase.mp hi_mem).1
  have hij : e 0 ≠ e 1 := e.injective.ne (by decide)
  have hkj : k ≠ e 1 := (Finset.mem_erase.mp hj_mem).1.symm
  gen k' (e 0) k (e 1) hk'i hk'k hk'j hik hij hkj

private lemma tGen_eq_gen {n : ℕ} {K : Finset (Fin n)} (hK : K.card = 3)
    {k' k i j : Fin n} (hk' : k' ∉ K) (hk : k ∈ K) (hKer : K.erase k = {i, j})
    (hk'i : k' ≠ i) (hk'k : k' ≠ k) (hk'j : k' ≠ j) (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j) :
    tGen hK hk' hk = gen k' i k j hk'i hk'k hk'j hik hij hkj := by
  unfold tGen
  dsimp only
  have hKe : (K.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk, hK]
  let e : Fin 2 ↪o Fin n := (K.erase k).orderEmbOfFin hKe
  have h0 : e 0 ∈ ({i, j} : Finset (Fin n)) := hKer ▸ Finset.orderEmbOfFin_mem _ hKe 0
  have h1 : e 1 ∈ ({i, j} : Finset (Fin n)) := hKer ▸ Finset.orderEmbOfFin_mem _ hKe 1
  have h01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1
  rcases h0 with he0 | he0 <;> rcases h1 with he1 | he1
  · exact absurd (he0.trans he1.symm) h01
  · exact gen_congr rfl he0 rfl he1
  · rw [gen_symm_right k' (e 0) k (e 1)]
    exact gen_congr rfl he1 rfl he0
  · exact absurd (he0.trans he1.symm) h01

private lemma tGen_mem_genSetOf {n : ℕ} {K : Finset (Fin n)} (hK : K.card = 3)
    {k' k : Fin n} (hk' : k' ∉ K) (hk : k ∈ K) :
    tGen hK hk' hk ∈ genSetOf n (insert k' K) := by
  unfold tGen
  dsimp only
  have hKe : (K.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk, hK]
  let e : Fin 2 ↪o Fin n := (K.erase k).orderEmbOfFin hKe
  have hsupp : ({k', e 0, k, e 1} : Finset (Fin n)) = insert k' K := by
    have hr : Set.range e = ((K.erase k : Finset (Fin n)) : Set (Fin n)) :=
      Finset.range_orderEmbOfFin (K.erase k) hKe
    have he0 : e 0 ∈ K.erase k := Finset.orderEmbOfFin_mem _ hKe 0
    have he1 : e 1 ∈ K.erase k := Finset.orderEmbOfFin_mem _ hKe 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_of_mem_erase he0)
      · exact Or.inr hk
      · exact Or.inr (Finset.mem_of_mem_erase he1)
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · by_cases hxk : x = k
        · exact Or.inr (Or.inr (Or.inl hxk))
        · have hxe : x ∈ Set.range e := by
            rw [hr]; exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxk, hx⟩)
          obtain ⟨u, rfl⟩ := hxe
          have hu : u = 0 ∨ u = 1 := by simp only [Fin.ext_iff]; omega
          rcases hu with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
  rw [← hsupp]
  exact gen_mem_genSetOf _ _ _ _ _ _ _ _ _ _

private lemma exists_tGen_of_mem_genSetOf_insert {n : ℕ} {K : Finset (Fin n)} (hK : K.card = 3)
    {k' : Fin n} (hk' : k' ∉ K) {s : Gamma4 n} (hs : s ∈ genSetOf n (insert k' K)) :
    ∃ (k : Fin n) (hk : k ∈ K), s = tGen hK hk' hk := by
  rw [mem_genSetOf_iff] at hs
  obtain ⟨g, hsupp, rfl⟩ := hs
  have hmem : k' ∈ g.support := hsupp ▸ Finset.mem_insert_self k' K
  rw [Gamma4Gen.support_def] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  have normalize : ∀ (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d),
      a = k' → ({a, b, c, d} : Finset (Fin n)) = insert k' K →
      ∃ (k : Fin n) (hk : k ∈ K),
        gen a b c d hab hac had hbc hbd hcd = tGen hK hk' hk := by
    intro a b c d hab hac had hbc hbd hcd hak' hset
    subst a
    have hsub : ∀ x, x = b ∨ x = c ∨ x = d → x ∈ K := by
      intro x hx
      have hx' : x ∈ insert k' K := by
        rw [← hset]
        rcases hx with rfl | rfl | rfl <;> simp
      exact (Finset.mem_insert.mp hx').resolve_left (by
        rcases hx with rfl | rfl | rfl
        · exact hab.symm
        · exact hac.symm
        · exact had.symm)
    have hcK : c ∈ K := hsub c (Or.inr (Or.inl rfl))
    refine ⟨c, hcK, ?_⟩
    have hKer : K.erase c = {b, d} := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxc, hxK⟩
        have hx' : x ∈ ({k', b, c, d} : Finset (Fin n)) := by
          rw [hset]; exact Finset.mem_insert_of_mem hxK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl | rfl
        · exact absurd hxK hk'
        · exact Or.inl rfl
        · exact absurd rfl hxc
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨hbc, hsub _ (Or.inl rfl)⟩
        · exact ⟨hcd.symm, hsub _ (Or.inr (Or.inr rfl))⟩
    exact (tGen_eq_gen hK hk' hcK hKer hab hac had hbc hbd hcd).symm
  rw [← gen_def g.i g.j g.k g.l g.hij g.hik g.hil g.hjk g.hjl g.hkl]
  rcases hmem with hk'i | hk'j | hk'k | hk'l
  · exact normalize g.i g.j g.k g.l g.hij g.hik g.hil g.hjk g.hjl g.hkl hk'i.symm
      (by rw [← Gamma4Gen.support_def, hsupp])
  · rw [gen_symm_swap]
    exact normalize g.j g.i g.l g.k g.hij.symm g.hjl g.hjk g.hil g.hik g.hkl.symm hk'j.symm
      (by rw [← hsupp, Gamma4Gen.support_def]; ext x; simp [or_comm, or_left_comm])
  · rw [gen_symm_left]
    exact normalize g.k g.j g.i g.l g.hjk.symm g.hik.symm g.hkl g.hij.symm g.hjl g.hil hk'k.symm
      (by rw [← hsupp, Gamma4Gen.support_def]; ext x; simp [or_left_comm])
  · rw [gen_symm_swap, gen_symm_left]
    exact normalize g.l g.i g.j g.k g.hil.symm g.hjl.symm g.hkl.symm g.hij g.hik g.hjk hk'l.symm
      (by rw [← hsupp, Gamma4Gen.support_def]; ext x; simp [or_comm, or_left_comm])

private lemma exists_third_mem_of_card_three {α : Type*} [DecidableEq α] {K : Finset α}
    (hK : K.card = 3) {a b : α} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    ∃ c ∈ K, c ≠ a ∧ c ≠ b ∧ K = {a, b, c} := by
  have hcard : ((K.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha, hK]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hc_mem : c ∈ (K.erase a).erase b := hc ▸ Finset.mem_singleton_self c
  have hcb : c ≠ b := (Finset.mem_erase.mp hc_mem).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
  have hcK : c ∈ K := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).2
  refine ⟨c, hcK, hca, hcb, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    by_cases hxa : x = a
    · simp [hxa]
    · by_cases hxb : x = b
      · simp [hxb]
      · have hx' : x ∈ (K.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
        rw [hc, Finset.mem_singleton] at hx'
        simp [hx']
  · rw [hK, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · exact Finset.notMem_singleton.mpr hcb.symm
    · simp [hab, hca.symm]

private lemma mem_centralizer_of_card_inter_le_two {n : ℕ} {P Q : Finset (Fin n)} {s t : Gamma4 n}
    (hs : s ∈ genSetOf n P) (ht : t ∈ genSetOf n Q) (hPQ : (P ∩ Q).card ≤ 2) :
    t ∈ Subgroup.centralizer ({s} : Set (Gamma4 n)) := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact (commute_of_card_inter_le_two hs ht hPQ).symm

private lemma conjRel_tGen_of_ne {n : ℕ} {P K : Finset (Fin n)}
    (hKP : K ⊆ P) (hK : K.card = 3) {s : Gamma4 n} (hs : s ∈ genSetOf n P)
    {k₁ k₂ : Fin n} (hk₁P : k₁ ∉ P) (hk₂P : k₂ ∉ P) (hk₁₂ : k₁ ≠ k₂)
    {i j : Fin n} (hiK : i ∈ K) (hjK : j ∈ K) (hij : i ≠ j) :
    conjRel s (tGen hK (fun h ↦ hk₁P (hKP h)) hiK)
      (tGen hK (fun h ↦ hk₂P (hKP h)) hjK) := by
  have hk₁K : k₁ ∉ K := fun h ↦ hk₁P (hKP h)
  have hk₂K : k₂ ∉ K := fun h ↦ hk₂P (hKP h)
  obtain ⟨k₄, hk₄K, hk₄j, hk₄i, hKeq⟩ := exists_third_mem_of_card_three hK hjK hiK hij.symm
  let k₃ := j
  let k₅ := i
  have h₁₃ : k₁ ≠ k₃ := fun h ↦ hk₁K (h ▸ hjK)
  have h₁₄ : k₁ ≠ k₄ := fun h ↦ hk₁K (h ▸ hk₄K)
  have h₁₅ : k₁ ≠ k₅ := fun h ↦ hk₁K (h ▸ hiK)
  have h₂₃ : k₂ ≠ k₃ := fun h ↦ hk₂K (h ▸ hjK)
  have h₂₄ : k₂ ≠ k₄ := fun h ↦ hk₂K (h ▸ hk₄K)
  have h₂₅ : k₂ ≠ k₅ := fun h ↦ hk₂K (h ▸ hiK)
  have h₃₄ : k₃ ≠ k₄ := hk₄j.symm
  have h₃₅ : k₃ ≠ k₅ := hij.symm
  have h₄₅ : k₄ ≠ k₅ := hk₄i
  have hpen := pentagon_cycle k₁ k₂ k₃ k₄ k₅ hk₁₂ h₁₃ h₁₄ h₁₅ h₂₃ h₂₄ h₂₅ h₃₄ h₃₅ h₄₅
  have memZ (a b c d : Fin n) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
      (hQ : (P ∩ ({a, b, c, d} : Finset (Fin n))).card ≤ 2) :
      gen a b c d hab hac had hbc hbd hcd ∈ Subgroup.centralizer ({s} : Set (Gamma4 n)) :=
    mem_centralizer_of_card_inter_le_two hs (gen_mem_genSetOf a b c d hab hac had hbc hbd hcd) hQ
  have interLe (Q : Finset (Fin n)) (a b : Fin n)
      (hsub : ∀ x ∈ Q, x ∈ P → x = a ∨ x = b) : (P ∩ Q).card ≤ 2 := by
    have hsub' : P ∩ Q ⊆ {a, b} := fun x hx ↦ by
      rcases Finset.mem_inter.mp hx with ⟨hxP, hxQ⟩
      simpa [Finset.mem_insert, Finset.mem_singleton] using hsub x hxQ hxP
    exact (Finset.card_le_card hsub').trans Finset.card_le_two
  have hInter1 : (P ∩ ({k₁, k₃, k₂, k₄} : Finset (Fin n))).card ≤ 2 :=
    interLe _ k₃ k₄ fun x hx hxP ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd hxP hk₁P
      · exact Or.inl rfl
      · exact absurd hxP hk₂P
      · exact Or.inr rfl
  have hInter4 : (P ∩ ({k₄, k₁, k₅, k₂} : Finset (Fin n))).card ≤ 2 :=
    interLe _ k₄ k₅ fun x hx hxP ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hxP hk₁P
      · exact Or.inr rfl
      · exact absurd hxP hk₂P
  have hInter5 : (P ∩ ({k₅, k₂, k₁, k₃} : Finset (Fin n))).card ≤ 2 :=
    interLe _ k₅ k₃ fun x hx hxP ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hxP hk₂P
      · exact absurd hxP hk₁P
      · exact Or.inr rfl
  have haZ := memZ k₁ k₃ k₂ k₄ h₁₃ hk₁₂ h₁₄ h₂₃.symm h₃₄ h₂₄ hInter1
  have hdZ := memZ k₄ k₁ k₅ k₂ h₁₄.symm h₄₅ h₂₄.symm h₁₅ hk₁₂ h₂₅.symm hInter4
  have heZ := memZ k₅ k₂ k₁ k₃ h₂₅.symm h₁₅.symm h₃₅.symm hk₁₂.symm h₂₃ h₁₃ hInter5
  set A := gen k₁ k₃ k₂ k₄ h₁₃ hk₁₂ h₁₄ h₂₃.symm h₃₄ h₂₄
  set B := gen k₂ k₄ k₃ k₅ h₂₄ h₂₃ h₂₅ h₃₄.symm h₄₅ h₃₅
  set C := gen k₃ k₅ k₄ k₁ h₃₅ h₃₄ h₁₃.symm h₄₅.symm h₁₅.symm h₁₄.symm
  set D := gen k₄ k₁ k₅ k₂ h₁₄.symm h₄₅ h₂₄.symm h₁₅ hk₁₂ h₂₅.symm
  set E := gen k₅ k₂ k₁ k₃ h₂₅.symm h₁₅.symm h₃₅.symm hk₁₂.symm h₂₃ h₁₃
  have hB : B = tGen hK hk₂K hjK := by
    have hKer3 : K.erase k₃ = {k₄, k₅} := by
      rw [hKeq]; ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx3, rfl | rfl | rfl⟩
        · exact absurd rfl hx3
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨h₃₄.symm, Or.inr (Or.inr rfl)⟩
        · exact ⟨h₃₅.symm, Or.inr (Or.inl rfl)⟩
    exact (tGen_eq_gen hK hk₂K hjK hKer3 h₂₄ h₂₃ h₂₅ h₃₄.symm h₄₅ h₃₅).symm
  have hC : C = tGen hK hk₁K hiK := by
    have hKer5 : K.erase k₅ = {k₃, k₄} := by
      rw [hKeq]; ext x
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx5, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact absurd rfl hx5
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨h₃₅, Or.inl rfl⟩
        · exact ⟨h₄₅, Or.inr (Or.inr rfl)⟩
    have hCeq : C = gen k₁ k₃ k₅ k₄ h₁₃ h₁₅ h₁₄ h₃₅ h₃₄ h₄₅.symm := by
      dsimp only [C]
      rw [gen_symm_swap k₃ k₅ k₄ k₁, gen_symm_left k₅ k₃ k₁ k₄]
    exact hCeq.trans (tGen_eq_gen hK hk₁K hiK hKer5 h₁₃ h₁₅ h₁₄ h₃₅ h₃₄ h₄₅.symm).symm
  have hBC : B⁻¹ * C = A * E * D := by
    have hA2 : A * A = 1 := gen_mul_self _ _ _ _ _ _ _ _ _ _
    have hB2 : B⁻¹ = B := gen_inv _ _ _ _ _ _ _ _ _ _
    have hD2 : D * D = 1 := gen_mul_self _ _ _ _ _ _ _ _ _ _
    have hE2 : E * E = 1 := gen_mul_self _ _ _ _ _ _ _ _ _ _
    rw [hB2]
    calc
      B * C = (A * A) * B * C * (D * D) := by rw [hA2, one_mul, hD2, mul_one]
      _ = A * (A * B * C * D) * D := by simp only [mul_assoc]
      _ = A * (A * B * C * D * (E * E)) * D := by rw [hE2, mul_one]
      _ = A * (A * B * C * D * E) * E * D := by simp only [mul_assoc]
      _ = A * 1 * E * D := by rw [hpen]
      _ = A * E * D := by rw [mul_one]
  have hmemZ : B⁻¹ * C ∈ Subgroup.centralizer ({s} : Set (Gamma4 n)) := by
    rw [hBC]
    exact mul_mem (mul_mem haZ heZ) hdZ
  have hrel : conjRel s B C := conjRel_iff_mem_centralizer.mpr hmemZ
  rw [hB, hC] at hrel
  exact hrel.symm

/-- For `n ≥ 6`, `P ∈ C_[n]^4`, `K ∈ C_P^3`, and `s ∈ S_P`, all generators `s₁ ∈ S_{K ⊔ {k₁}}`
and `s₂ ∈ S_{K ⊔ {k₂}}` with `k₁, k₂ ∉ P` satisfy `conjRel s s₁ s₂` (`s₁ ~_s s₂`). -/
theorem conjRel_of_mem_genSetOf_insert {n : ℕ} (hn : 6 ≤ n) {P K : Finset (Fin n)}
    (hP : P.card = 4) (hKP : K ⊆ P) (hK : K.card = 3) {s : Gamma4 n} (hs : s ∈ genSetOf n P)
    {k₁ k₂ : Fin n} (hk₁ : k₁ ∉ P) (hk₂ : k₂ ∉ P)
    {s₁ s₂ : Gamma4 n} (hs₁ : s₁ ∈ genSetOf n (insert k₁ K))
    (hs₂ : s₂ ∈ genSetOf n (insert k₂ K)) : conjRel s s₁ s₂ := by
  have hk₁K : k₁ ∉ K := fun h ↦ hk₁ (hKP h)
  have hk₂K : k₂ ∉ K := fun h ↦ hk₂ (hKP h)
  obtain ⟨k_a, hk_a, rfl⟩ := exists_tGen_of_mem_genSetOf_insert hK hk₁K hs₁
  obtain ⟨k_b, hk_b, rfl⟩ := exists_tGen_of_mem_genSetOf_insert hK hk₂K hs₂
  by_cases h12 : k₁ = k₂
  · subst h12
    by_cases hab : k_a = k_b
    · subst hab
      exact conjRel_refl s _
    · obtain ⟨k_c, hk_c, hca, hcb, _⟩ := exists_third_mem_of_card_three hK hk_a hk_b hab
      have hcomp_card : (Finset.univ \ P).card ≥ 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ P), Finset.card_univ,
          Fintype.card_fin, hP]
        omega
      have hrest : ((Finset.univ \ P).erase k₁).card ≥ 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₁, hk₁⟩)]
        omega
      obtain ⟨k', hk'⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ \ P).erase k₁).card)
      have hk'ne : k' ≠ k₁ := (Finset.mem_erase.mp hk').1
      have hk'P : k' ∉ P := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hk').2).2
      have hstep1 := conjRel_tGen_of_ne hKP hK hs hk₁ hk'P hk'ne.symm hk_a hk_c hca.symm
      have hstep2 := conjRel_tGen_of_ne hKP hK hs hk'P hk₁ hk'ne hk_c hk_b hcb
      exact hstep1.trans hstep2
  · by_cases hab : k_a = k_b
    · subst hab
      have hk_a2 : ((K.erase k_a)).card = 2 := by rw [Finset.card_erase_of_mem hk_a, hK]
      obtain ⟨k_c, hk_c⟩ := Finset.card_pos.mp (by omega : 0 < (K.erase k_a).card)
      have hca : k_c ≠ k_a := (Finset.mem_erase.mp hk_c).1
      have hk_cK : k_c ∈ K := (Finset.mem_erase.mp hk_c).2
      obtain ⟨k_d, hk_dK, hda, hdc, _⟩ := exists_third_mem_of_card_three hK hk_a hk_cK hca.symm
      have hstep1 := conjRel_tGen_of_ne hKP hK hs hk₁ hk₂ h12 hk_a hk_cK hca.symm
      have hstep2 := conjRel_tGen_of_ne hKP hK hs hk₂ hk₁ (Ne.symm h12) hk_cK hk_dK hdc.symm
      have hstep3 := conjRel_tGen_of_ne hKP hK hs hk₁ hk₂ h12 hk_dK hk_a hda
      exact (hstep1.trans hstep2).trans hstep3
    · exact conjRel_tGen_of_ne hKP hK hs hk₁ hk₂ h12 hk_a hk_b hab

/-- Union form of `conjRel_of_mem_genSetOf_insert`: all elements of
`⋃ k' ∉ P, genSetOf n (insert k' K)` are pairwise `conjRel s`-equivalent. -/
theorem conjRel_of_mem_iUnion_genSetOf {n : ℕ} (hn : 6 ≤ n) {P K : Finset (Fin n)}
    (hP : P ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin n)))
    (hK : K ∈ P.powersetCard 3) {s : Gamma4 n} (hs : s ∈ genSetOf n P)
    {s₁ s₂ : Gamma4 n}
    (hs₁ : s₁ ∈ ⋃ k' ∈ ({k' : Fin n | k' ∉ P}), genSetOf n (insert k' K))
    (hs₂ : s₂ ∈ ⋃ k' ∈ ({k' : Fin n | k' ∉ P}), genSetOf n (insert k' K)) :
    conjRel s s₁ s₂ := by
  rw [Finset.mem_powersetCard] at hP hK
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hs₁ hs₂
  obtain ⟨k₁, hk₁, hs₁'⟩ := hs₁
  obtain ⟨k₂, hk₂, hs₂'⟩ := hs₂
  exact conjRel_of_mem_genSetOf_insert hn hP.2 hK.1 hK.2 hs hk₁ hk₂ hs₁' hs₂'

/-! ### 3. The Commutator Involution $c^{(K)}$ and Lemma `\ref{com}` -/

private lemma comm_of_mem_genSetOf_insert_left {n : ℕ} (hn : 6 ≤ n) {K : Finset (Fin n)}
    (hK : K.card = 3) {i j : Fin n} (hi : i ∉ K) (hj : j ∉ K) (hij : i ≠ j)
    {sᵢ sᵢ' sⱼ : Gamma4 n} (hsᵢ : sᵢ ∈ genSetOf n (insert i K))
    (hsᵢ' : sᵢ' ∈ genSetOf n (insert i K)) (hsⱼ : sⱼ ∈ genSetOf n (insert j K)) :
    ⁅sᵢ, sⱼ⁆ = ⁅sᵢ', sⱼ⁆ := by
  have hP : (insert j K).card = 4 := card_insert_eq_four hK hj
  have hKP : K ⊆ insert j K := Finset.subset_insert j K
  have hiP : i ∉ insert j K := by simp [hi, hij]
  exact conjRel_iff_commutator_left.mp
    (conjRel_of_mem_genSetOf_insert hn hP hKP hK hsⱼ hiP hiP hsᵢ hsᵢ')

private lemma comm_of_mem_genSetOf_insert_right {n : ℕ} (hn : 6 ≤ n) {K : Finset (Fin n)}
    (hK : K.card = 3) {i j : Fin n} (hi : i ∉ K) (hj : j ∉ K) (hij : i ≠ j)
    {sᵢ sⱼ sⱼ' : Gamma4 n} (hsᵢ : sᵢ ∈ genSetOf n (insert i K))
    (hsⱼ : sⱼ ∈ genSetOf n (insert j K)) (hsⱼ' : sⱼ' ∈ genSetOf n (insert j K)) :
    ⁅sᵢ, sⱼ⁆ = ⁅sᵢ, sⱼ'⁆ := by
  have hP : (insert i K).card = 4 := card_insert_eq_four hK hi
  have hKP : K ⊆ insert i K := Finset.subset_insert i K
  have hjP : j ∉ insert i K := by simp [hj, hij.symm]
  exact conjRel_iff_commutator_right.mp
    (conjRel_of_mem_genSetOf_insert hn hP hKP hK hsᵢ hjP hjP hsⱼ hsⱼ')

private lemma comm_eq_of_ne_right {n : ℕ} (hn : 6 ≤ n) {K : Finset (Fin n)} (hK : K.card = 3)
    {i₁ i₂ j : Fin n} (hi₁ : i₁ ∉ K) (hi₂ : i₂ ∉ K) (hj : j ∉ K)
    (hi₁j : i₁ ≠ j) (hi₂j : i₂ ≠ j)
    {s₁ s₂ sⱼ : Gamma4 n} (hs₁ : s₁ ∈ genSetOf n (insert i₁ K))
    (hs₂ : s₂ ∈ genSetOf n (insert i₂ K)) (hsⱼ : sⱼ ∈ genSetOf n (insert j K)) :
    ⁅s₁, sⱼ⁆ = ⁅s₂, sⱼ⁆ := by
  have hP : (insert j K).card = 4 := card_insert_eq_four hK hj
  have hKP : K ⊆ insert j K := Finset.subset_insert j K
  have hi₁P : i₁ ∉ insert j K := by simp [hi₁, hi₁j]
  have hi₂P : i₂ ∉ insert j K := by simp [hi₂, hi₂j]
  exact conjRel_iff_commutator_left.mp
    (conjRel_of_mem_genSetOf_insert hn hP hKP hK hsⱼ hi₁P hi₂P hs₁ hs₂)

private lemma card_sdiff_ge_three {n : ℕ} (hn : 6 ≤ n) {K : Finset (Fin n)} (hK : K.card = 3) :
    3 ≤ (Finset.univ \ K).card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin, hK]
  omega

private lemma exists_two_notMem {n : ℕ} (hn : 6 ≤ n) {K : Finset (Fin n)} (hK : K.card = 3) :
    ∃ k₀ k₁ : Fin n, k₀ ∉ K ∧ k₁ ∉ K ∧ k₀ ≠ k₁ := by
  have hM := card_sdiff_ge_three hn hK
  obtain ⟨k₀, hk₀, k₁, hk₁, hk₀₁⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ K).card)
  exact ⟨k₀, k₁, (Finset.mem_sdiff.mp hk₀).2, (Finset.mem_sdiff.mp hk₁).2, hk₀₁⟩

/-- For `n ≥ 6` and a 3-element subset `K ⊆ Fin n`, `commElem hn K hK` is the canonical
commutator `c^{(K)} = [s_i, s_j]` for `s_i ∈ S_{K ⊔ {i}}`, `s_j ∈ S_{K ⊔ {j}}`, `i ≠ j ∉ K`. -/
noncomputable def commElem {n : ℕ} (hn : 6 ≤ n) (K : Finset (Fin n)) (hK : K.card = 3) :
    Gamma4 n :=
  have hM := card_sdiff_ge_three hn hK
  let e : Fin (Finset.univ \ K).card ↪o Fin n := (Finset.univ \ K).orderEmbOfFin rfl
  let k₀ := e ⟨0, by omega⟩
  let k₁ := e ⟨1, by omega⟩
  have hk₀ : k₀ ∉ K :=
    (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ K) rfl ⟨0, by omega⟩)).2
  have hk₁ : k₁ ∉ K :=
    (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ K) rfl ⟨1, by omega⟩)).2
  let k_in := (K.orderEmbOfFin hK) 0
  have hk_in : k_in ∈ K := Finset.orderEmbOfFin_mem K hK 0
  ⁅tGen hK hk₀ hk_in, tGen hK hk₁ hk_in⁆

private lemma comm_eq_comm_swap_of_card_ge_three {n : ℕ} (hn : 6 ≤ n) {K : Finset (Fin n)}
    (hK : K.card = 3) {i j : Fin n} (hi : i ∉ K) (hj : j ∉ K) (hij : i ≠ j)
    {sᵢ sⱼ : Gamma4 n} (hsᵢ : sᵢ ∈ genSetOf n (insert i K))
    (hsⱼ : sⱼ ∈ genSetOf n (insert j K)) :
    ⁅sᵢ, sⱼ⁆ = ⁅sⱼ, sᵢ⁆ := by
  have hM := card_sdiff_ge_three hn hK
  have hpos : 0 < ((Finset.univ \ K) \ {i, j}).card := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ \ K) {i, j}
    have hinter : ((Finset.univ \ K) ∩ {i, j}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  have hkK : k ∉ K := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).2
  have hkne : k ∉ ({i, j} : Finset (Fin n)) := (Finset.mem_sdiff.mp hk).2
  have hki : k ≠ i := fun h ↦ hkne (by simp [h])
  have hkj : k ≠ j := fun h ↦ hkne (by simp [h])
  have hk_in : (K.orderEmbOfFin hK) 0 ∈ K := Finset.orderEmbOfFin_mem K hK 0
  let s_k := tGen hK hkK hk_in
  have hsk : s_k ∈ genSetOf n (insert k K) := tGen_mem_genSetOf hK hkK hk_in
  have h1 : ⁅sᵢ, sⱼ⁆ = ⁅s_k, sⱼ⁆ :=
    comm_eq_of_ne_right hn hK hi hkK hj hij hkj hsᵢ hsk hsⱼ
  have h2 : ⁅s_k, sⱼ⁆ = ⁅s_k, sᵢ⁆ := by
    rw [← inv_inj, commutatorElement_inv, commutatorElement_inv]
    exact comm_eq_of_ne_right hn hK hj hi hkK hkj.symm hki.symm hsⱼ hsᵢ hsk
  have h3 : ⁅s_k, sᵢ⁆ = ⁅sⱼ, sᵢ⁆ :=
    comm_eq_of_ne_right hn hK hkK hj hi hki hij.symm hsk hsⱼ hsᵢ
  exact h1.trans (h2.trans h3)

/-- For `n ≥ 6`, `K ∈ C_[n]^3`, distinct `i, j ∉ K`, and generators `sᵢ ∈ S_{K ⊔ {i}}`,
`sⱼ ∈ S_{K ⊔ {j}}`, the commutator `⁅sᵢ, sⱼ⁆` equals `commElem hn K hK`. -/
theorem commElem_eq_commutator {n : ℕ} (hn : 6 ≤ n) {K : Finset (Fin n)} (hK : K.card = 3)
    {i j : Fin n} (hi : i ∉ K) (hj : j ∉ K) (hij : i ≠ j)
    {sᵢ sⱼ : Gamma4 n} (hsᵢ : sᵢ ∈ genSetOf n (insert i K))
    (hsⱼ : sⱼ ∈ genSetOf n (insert j K)) :
    ⁅sᵢ, sⱼ⁆ = commElem hn K hK := by
  unfold commElem
  dsimp only
  have hM := card_sdiff_ge_three hn hK
  let e : Fin (Finset.univ \ K).card ↪o Fin n := (Finset.univ \ K).orderEmbOfFin rfl
  let k₀ := e ⟨0, by omega⟩
  let k₁ := e ⟨1, by omega⟩
  have hk₀ : k₀ ∉ K :=
    (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ K) rfl ⟨0, by omega⟩)).2
  have hk₁ : k₁ ∉ K :=
    (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ K) rfl ⟨1, by omega⟩)).2
  have hk₀₁ : k₀ ≠ k₁ := e.injective.ne (by simp [Fin.ext_iff])
  let k_in := (K.orderEmbOfFin hK) 0
  have hk_in : k_in ∈ K := Finset.orderEmbOfFin_mem K hK 0
  let t₀ := tGen hK hk₀ hk_in
  let t₁ := tGen hK hk₁ hk_in
  have ht₀ : t₀ ∈ genSetOf n (insert k₀ K) := tGen_mem_genSetOf hK hk₀ hk_in
  have ht₁ : t₁ ∈ genSetOf n (insert k₁ K) := tGen_mem_genSetOf hK hk₁ hk_in
  by_cases hji₀ : j = k₀
  · subst hji₀
    have hswap : ⁅sᵢ, sⱼ⁆ = ⁅sⱼ, sᵢ⁆ :=
      comm_eq_comm_swap_of_card_ge_three hn hK hi hj hij hsᵢ hsⱼ
    have h1 : ⁅sⱼ, sᵢ⁆ = ⁅t₀, sᵢ⁆ :=
      comm_of_mem_genSetOf_insert_left hn hK hj hi hij.symm hsⱼ ht₀ hsᵢ
    have h2 : ⁅t₀, sᵢ⁆ = ⁅t₀, t₁⁆ := by
      rw [← inv_inj, commutatorElement_inv, commutatorElement_inv]
      exact comm_eq_of_ne_right hn hK hi hk₁ hj hij hk₀₁.symm hsᵢ ht₁ ht₀
    exact hswap.trans (h1.trans h2)
  · have h1 : ⁅sᵢ, sⱼ⁆ = ⁅t₀, sⱼ⁆ :=
      comm_eq_of_ne_right hn hK hi hk₀ hj hij (Ne.symm hji₀) hsᵢ ht₀ hsⱼ
    have h2 : ⁅t₀, sⱼ⁆ = ⁅t₀, t₁⁆ := by
      rw [← inv_inj, commutatorElement_inv, commutatorElement_inv]
      exact comm_eq_of_ne_right hn hK hj hk₁ hk₀ hji₀ hk₀₁.symm hsⱼ ht₁ ht₀
    exact h1.trans h2

/-- Every commutator `commElem hn K hK` equals its own inverse. -/
theorem commElem_inv {n : ℕ} (hn : 6 ≤ n) (K : Finset (Fin n)) (hK : K.card = 3) :
    (commElem hn K hK)⁻¹ = commElem hn K hK := by
  obtain ⟨k₀, k₁, hk₀, hk₁, hk₀₁⟩ := exists_two_notMem hn hK
  have hk_in : (K.orderEmbOfFin hK) 0 ∈ K := Finset.orderEmbOfFin_mem K hK 0
  let t₀ := tGen hK hk₀ hk_in
  let t₁ := tGen hK hk₁ hk_in
  have ht₀ : t₀ ∈ genSetOf n (insert k₀ K) := tGen_mem_genSetOf hK hk₀ hk_in
  have ht₁ : t₁ ∈ genSetOf n (insert k₁ K) := tGen_mem_genSetOf hK hk₁ hk_in
  have h1 := commElem_eq_commutator hn hK hk₀ hk₁ hk₀₁ ht₀ ht₁
  have h2 := commElem_eq_commutator hn hK hk₁ hk₀ hk₀₁.symm ht₁ ht₀
  calc
    (commElem hn K hK)⁻¹ = ⁅t₀, t₁⁆⁻¹ := congrArg Inv.inv h1.symm
    _ = ⁅t₁, t₀⁆ := commutatorElement_inv t₀ t₁
    _ = commElem hn K hK := h2

/-- Every commutator `commElem hn K hK` squares to `1`. -/
@[simp]
theorem commElem_mul_self {n : ℕ} (hn : 6 ≤ n) (K : Finset (Fin n)) (hK : K.card = 3) :
    commElem hn K hK * commElem hn K hK = 1 := by
  conv_lhs => rhs; rw [← commElem_inv hn K hK]
  exact mul_inv_cancel _

/-- For `n ≥ 7` and `K ∈ C_[n]^3`, `commElem _ K hK` belongs to the center of `Γ_n^4`. -/
theorem commElem_mem_center {n : ℕ} (hn : 7 ≤ n) (K : Finset (Fin n)) (hK : K.card = 3) :
    commElem (by omega : 6 ≤ n) K hK ∈ Subgroup.center (Gamma4 n) := by
  have hn6 : 6 ≤ n := by omega
  rw [Subgroup.center_eq_iInf (closure_genSet_eq_top n)]
  simp only [Subgroup.mem_iInf]
  intro s hs
  obtain ⟨P, hP_mem, hsP⟩ := exists_genSetOf_of_mem_genSet hs
  have hP : P.card = 4 := (Finset.mem_powersetCard.mp hP_mem).2
  set M := Finset.univ \ K
  have hM_card : 4 ≤ M.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ K), Finset.card_univ,
      Fintype.card_fin, hK]
    omega
  have hchoice : ∃ k₁ k₂ : Fin n, k₁ ∈ M ∧ k₂ ∈ M ∧ k₁ ≠ k₂ ∧
      (2 ≤ (M \ P).card → k₁ ∉ P ∧ k₂ ∉ P) := by
    by_cases hMP : 2 ≤ (M \ P).card
    · obtain ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (M \ P).card)
      exact ⟨k₁, k₂, (Finset.mem_sdiff.mp hk₁).1, (Finset.mem_sdiff.mp hk₂).1, hk₁₂,
        fun _ ↦ ⟨(Finset.mem_sdiff.mp hk₁).2, (Finset.mem_sdiff.mp hk₂).2⟩⟩
    · obtain ⟨k₁, hk₁, k₂, hk₂, hk₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < M.card)
      exact ⟨k₁, k₂, hk₁, hk₂, hk₁₂, fun h ↦ absurd h hMP⟩
  obtain ⟨k₁, k₂, hk₁M, hk₂M, hk₁₂, hk_avoid⟩ := hchoice
  have hk₁K : k₁ ∉ K := (Finset.mem_sdiff.mp hk₁M).2
  have hk₂K : k₂ ∉ K := (Finset.mem_sdiff.mp hk₂M).2
  have hk_in : (K.orderEmbOfFin hK) 0 ∈ K := Finset.orderEmbOfFin_mem K hK 0
  set s₁ := tGen hK hk₁K hk_in
  set s₂ := tGen hK hk₂K hk_in
  have hs₁ : s₁ ∈ genSetOf n (insert k₁ K) := tGen_mem_genSetOf hK hk₁K hk_in
  have hs₂ : s₂ ∈ genSetOf n (insert k₂ K) := tGen_mem_genSetOf hK hk₂K hk_in
  have hc_eq : commElem hn6 K hK = ⁅s₁, s₂⁆ :=
    (commElem_eq_commutator hn6 hK hk₁K hk₂K hk₁₂ hs₁ hs₂).symm
  have hs₁_sq : s₁⁻¹ = s₁ := genSet_inv (genSetOf_subset_genSet _ hs₁)
  have hs₂_sq : s₂⁻¹ = s₂ := genSet_inv (genSetOf_subset_genSet _ hs₂)
  have hc_sq : ⁅s₁, s₂⁆ = (s₁ * s₂) * (s₁ * s₂) := by
    rw [commutatorElement_def, hs₁_sq, hs₂_sq, mul_assoc]
  by_contra hc_notMem
  have hs₁₂_notMem : s₁ * s₂ ∉ Subgroup.centralizer ({s} : Set (Gamma4 n)) :=
    fun hmem ↦ hc_notMem (by rw [hc_eq, hc_sq]; exact mul_mem hmem hmem)
  have hex : s₁ ∉ Subgroup.centralizer ({s} : Set (Gamma4 n)) ∨
      s₂ ∉ Subgroup.centralizer ({s} : Set (Gamma4 n)) := by
    by_contra hboth; push Not at hboth; exact hs₁₂_notMem (mul_mem hboth.1 hboth.2)
  have hge3 (k : Fin n) (sk : Gamma4 n) (hsk : sk ∈ genSetOf n (insert k K))
      (hnot : sk ∉ Subgroup.centralizer ({s} : Set (Gamma4 n))) :
      3 ≤ ((insert k K) ∩ P).card := by
    by_contra hlt
    have hle : (P ∩ insert k K).card ≤ 2 := by
      rw [Finset.inter_comm]
      omega
    exact hnot (mem_centralizer_of_card_inter_le_two hsP hsk hle)
  have hKP_ge2 : 2 ≤ (K ∩ P).card := by
    have hmono (k : Fin n) (hk : 3 ≤ ((insert k K) ∩ P).card) : 2 ≤ (K ∩ P).card := by
      have hsub : (insert k K) ∩ P ⊆ insert k (K ∩ P) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx1, hxP⟩
        rcases Finset.mem_insert.mp hx1 with rfl | hxK
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxK, hxP⟩)
      have := (hk.trans (Finset.card_le_card hsub)).trans (Finset.card_insert_le k (K ∩ P))
      omega
    rcases hex with h1 | h2
    · exact hmono k₁ (hge3 k₁ s₁ hs₁ h1)
    · exact hmono k₂ (hge3 k₂ s₂ hs₂ h2)
  have hMP_ge2 : 2 ≤ (M \ P).card := by
    have hMsdiff : M \ P = Finset.univ \ (K ∪ P) := by
      ext x
      simp [M]
    have hcard_union := Finset.card_union_add_card_inter K P
    have hsub_le : (K ∪ P).card ≤ 7 := by omega
    rw [hMsdiff, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨hk₁P, hk₂P⟩ := hk_avoid hMP_ge2
  have hK_sub_P : K ⊆ P := by
    have h3 : 3 ≤ (K ∩ P).card := by
      rcases hex with h1 | h2
      · have h := hge3 k₁ s₁ hs₁ h1
        rwa [Finset.insert_inter_of_notMem hk₁P] at h
      · have h := hge3 k₂ s₂ hs₂ h2
        rwa [Finset.insert_inter_of_notMem hk₂P] at h
    exact Finset.inter_eq_left.mp
      (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega))
  have hrel : conjRel s s₁ s₂ :=
    conjRel_of_mem_genSetOf_insert hn6 hP hK_sub_P hK hsP hk₁P hk₂P hs₁ hs₂
  rw [conjRel_iff_mem_centralizer, hs₁_sq] at hrel
  exact hs₁₂_notMem hrel

/-! ### 4. The Central Subgroup $H = \langle c^{(K)} : K \in C_{[n]}^3 \rangle$ -/

/-- For `n ≥ 6`, the subgroup `H ≤ Γ_n^4` generated by the commutator involutions `c^{(K)}`
over all `K ∈ C_{[n]}^3`. -/
noncomputable def centralCommSubgroup (n : ℕ) (hn : 6 ≤ n) : Subgroup (Gamma4 n) :=
  Subgroup.closure
    {x : Gamma4 n | ∃ (K : Finset (Fin n)) (hK : K.card = 3), x = commElem hn K hK}

/-- Definitional unfolding of `centralCommSubgroup`. -/
theorem centralCommSubgroup_def (n : ℕ) (hn : 6 ≤ n) :
    centralCommSubgroup n hn = Subgroup.closure
      {x : Gamma4 n | ∃ (K : Finset (Fin n)) (hK : K.card = 3), x = commElem hn K hK} := by
  unfold centralCommSubgroup; rfl

/-- Every `commElem hn K hK` belongs to `centralCommSubgroup n hn`. -/
theorem commElem_mem_centralCommSubgroup {n : ℕ} (hn : 6 ≤ n) (K : Finset (Fin n))
    (hK : K.card = 3) : commElem hn K hK ∈ centralCommSubgroup n hn := by
  rw [centralCommSubgroup_def]
  exact Subgroup.subset_closure ⟨K, hK, rfl⟩

/-- For `n ≥ 7`, `centralCommSubgroup n hn` lies in the center of `Γ_n^4`. -/
theorem centralCommSubgroup_le_center {n : ℕ} (hn : 7 ≤ n) :
    centralCommSubgroup n (by omega : 6 ≤ n) ≤ Subgroup.center (Gamma4 n) := by
  rw [centralCommSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨K, hK, rfl⟩
  exact commElem_mem_center hn K hK

/-- For `n ≥ 7`, `centralCommSubgroup n hn` is a normal subgroup of `Γ_n^4`. -/
theorem centralCommSubgroup_normal {n : ℕ} (hn : 7 ≤ n) :
    (centralCommSubgroup n (by omega : 6 ≤ n)).Normal :=
  Subgroup.normal_of_le_center (centralCommSubgroup_le_center hn)

/-- For `n ≥ 6`, `centralCommSubgroup n hn` is contained in the derived subgroup `(Γ_n^4)'`. -/
theorem centralCommSubgroup_le_commutator {n : ℕ} (hn : 6 ≤ n) :
    centralCommSubgroup n hn ≤ _root_.commutator (Gamma4 n) := by
  rw [centralCommSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨K, hK, rfl⟩
  obtain ⟨k₀, k₁, hk₀, hk₁, hk₀₁⟩ := exists_two_notMem hn hK
  have hk_in : (K.orderEmbOfFin hK) 0 ∈ K := Finset.orderEmbOfFin_mem K hK 0
  have hce := commElem_eq_commutator hn hK hk₀ hk₁ hk₀₁
    (tGen_mem_genSetOf hK hk₀ hk_in) (tGen_mem_genSetOf hK hk₁ hk_in)
  rw [← hce, _root_.commutator_def]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For `n ≥ 7`, `centralCommSubgroup n hn` admits a finite generating subset of cardinality at
most `n.choose 3`, all of whose elements square to `1`. -/
theorem exists_finset_centralCommSubgroup_card_le {n : ℕ} (hn : 7 ≤ n) :
    ∃ S_H : Finset ↥(centralCommSubgroup n (by omega : 6 ≤ n)),
      S_H.card ≤ n.choose 3 ∧
      Subgroup.closure (S_H : Set ↥(centralCommSubgroup n (by omega : 6 ≤ n))) = ⊤ ∧
      ∀ x ∈ S_H, x * x = 1 := by
  classical
  let hn6 : 6 ≤ n := by omega
  let P3 := (Finset.powersetCard 3 (Finset.univ : Finset (Fin n))).attach
  let f : {K // K ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin n))} →
      ↥(centralCommSubgroup n hn6) :=
    fun K ↦ ⟨commElem hn6 K.1 (Finset.mem_powersetCard.mp K.2).2,
      commElem_mem_centralCommSubgroup hn6 K.1 (Finset.mem_powersetCard.mp K.2).2⟩
  refine ⟨P3.image f, ?_, ?_, ?_⟩
  · calc
      (P3.image f).card ≤ P3.card := Finset.card_image_le
      _ = n.choose 3 := by simp [P3, Finset.card_attach, Finset.card_powersetCard]
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hsub : centralCommSubgroup n hn6 ≤
        (Subgroup.closure (P3.image f : Set ↥(centralCommSubgroup n hn6))).map
          (centralCommSubgroup n hn6).subtype := by
      nth_rw 1 [centralCommSubgroup_def]
      rw [Subgroup.closure_le]
      rintro y ⟨K, hK, rfl⟩
      have hK_mem : K ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK⟩
      refine ⟨f ⟨K, hK_mem⟩, Subgroup.subset_closure ?_, rfl⟩
      rw [Finset.coe_image, Set.mem_image]
      exact ⟨⟨K, hK_mem⟩, by simp [P3], rfl⟩
    obtain ⟨y, hy, hyx⟩ := hsub hx
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨⟨K, hK⟩, _, rfl⟩ := hx
    exact Subtype.ext (commElem_mul_self hn6 K (Finset.mem_powersetCard.mp hK).2)

end Papers.arxiv_2309_17317
