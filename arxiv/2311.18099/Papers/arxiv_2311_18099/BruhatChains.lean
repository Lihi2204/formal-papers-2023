module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18099.CauchyIdentity
public import Papers.arxiv_2311_18099.NilCoxeter

/-!
# Bruhat Chains, Labeled Chains, and Skew Dual Schubert Polynomials

This module formalizes Bruhat chains (`BruhatChain`), $k$-Bruhat labeled chains (`LabeledChain`),
their enumeration identity (`card_labeledChain_eq_labeledChainCount`), the skew dual Schubert
polynomials `skewDualSchubert`, and Hamaker's labeled-chain
reformulation (`skewDualSchubert_eq_labeledChain_sum`).

## Main declarations

* `BruhatChain`, `BruhatChain.length`, `BruhatChain.length_eq`, `BruhatChain.bruhatLE`,
  `BruhatChain.mem_symmSubgroup`, `instFintypeBruhatChain`, `listEdgeProd`,
  `BruhatChain.edgeWeight`.
* `LabeledChain`, `LabeledChain.toBruhatChain`, `LabeledChain.labels_length`,
  `LabeledChain.mem_labels_lt`, `instFintypeLabeledChain`, `LabeledChain.snoc`,
  `card_labeledChain_eq_labeledChainCount`.
* `xDiff`, `xDiff_isHomogeneous`, `truncProj_xDiff_of_ge`, `sum_Ico_truncProj_xDiff`.
* `skewDualSchubert`, `skewDualSchubert_self`, `skewDualSchubert_eq_zero_of_not_bruhatLE`,
  `skewDualSchubert_isHomogeneous`, `skewDualSchubert_eq_labeledChain_sum`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 1
  * Section 2.1 ($\mathcal{C}(u, v)$, $\mathcal{C}_{\mathbf{k}}(u, v)$)
  * Section 2.3
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert

section BruhatChains

/-- An unlabeled saturated chain $u = v_0 \to v_1 \to \dots \to v_p = w$ in Bruhat order. -/
@[ext] structure BruhatChain (u w : SymmInf) where
  /-- The sequence of permutations `[v_0, v_1, ..., v_p]`. -/
  vertices : List SymmInf
  /-- Initial vertex condition `v_0 = u`. -/
  head_eq : vertices.head? = some u
  /-- Terminal vertex condition `v_p = w`. -/
  last_eq : vertices.getLast? = some w
  /-- Adjacent vertices form Bruhat covers. -/
  isChain : vertices.IsChain BruhatCover

/-- Number of cover steps in a Bruhat chain. -/
def BruhatChain.length {u w : SymmInf} (C : BruhatChain u w) : ℕ :=
  C.vertices.length - 1

/-- Definitional unfolding of `BruhatChain.length`. -/
lemma BruhatChain.length_def {u w : SymmInf} (C : BruhatChain u w) :
    C.length = C.vertices.length - 1 := (rfl)

private lemma list_bruhat_length_eq :
    ∀ {L : List SymmInf} {u w : SymmInf},
      L.head? = some u → L.getLast? = some w → L.IsChain BruhatCover →
      coxeterLength w = coxeterLength u + (L.length - 1)
  | [], _, _, hu, _, _ => by simp at hu
  | [a], u, w, hu, hw, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hw
    subst hu hw; simp
  | a :: b :: rest, u, w, hu, hw, hc => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    have hc' := List.isChain_cons_cons.mp hc
    have hlast : (b :: rest).getLast? = some w := by simpa using hw
    have ih := list_bruhat_length_eq rfl hlast hc'.2
    have hcov := hc'.1.length_eq
    simp only [List.length_cons] at ih ⊢
    omega

/-- Length of any Bruhat chain from `u` to `w` satisfies `ℓ(w) = ℓ(u) + C.length`. -/
theorem BruhatChain.length_eq {u w : SymmInf} (C : BruhatChain u w) :
    coxeterLength w = coxeterLength u + C.length :=
  list_bruhat_length_eq C.head_eq C.last_eq C.isChain

/-- Length of any Bruhat chain from `u` to `w` equals `ℓ(w) - ℓ(u)`. -/
theorem BruhatChain.length_sub {u w : SymmInf} (C : BruhatChain u w) :
    C.length = coxeterLength w - coxeterLength u := by
  have := C.length_eq; omega

private lemma BruhatChain.vertices_ne_nil {u w : SymmInf} (C : BruhatChain u w) :
    C.vertices ≠ [] := by
  intro h
  have hd := C.head_eq
  simp [h] at hd

/-- Number of vertices of any Bruhat chain from `u` to `w`. -/
theorem BruhatChain.vertices_length {u w : SymmInf} (C : BruhatChain u w) :
    C.vertices.length = coxeterLength w - coxeterLength u + 1 := by
  have hne := C.vertices_ne_nil
  have hpos : 0 < C.vertices.length := List.length_pos_of_ne_nil hne
  have := C.length_sub
  rw [BruhatChain.length_def] at this
  omega

private lemma list_bruhatLE :
    ∀ {L : List SymmInf} {u w : SymmInf},
      L.head? = some u → L.getLast? = some w → L.IsChain BruhatCover → BruhatLE u w
  | [], _, _, hu, _, _ => by simp at hu
  | [a], u, w, hu, hw, _ => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hw
    subst hu hw; exact bruhatLE_refl _
  | a :: b :: rest, u, w, hu, hw, hc => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    have hc' := List.isChain_cons_cons.mp hc
    have hlast : (b :: rest).getLast? = some w := by simpa using hw
    exact (bruhatLE_def _ _).mpr
      (Relation.ReflTransGen.head hc'.1 ((bruhatLE_def _ _).mp (list_bruhatLE rfl hlast hc'.2)))

/-- Existence of a Bruhat chain from `u` to `w` implies `BruhatLE u w`. -/
theorem BruhatChain.bruhatLE {u w : SymmInf} (C : BruhatChain u w) : BruhatLE u w :=
  list_bruhatLE C.head_eq C.last_eq C.isChain

private lemma list_bruhat_mem_symmSubgroup {N : ℕ} :
    ∀ {L : List SymmInf} {w : SymmInf},
      L.getLast? = some w → L.IsChain BruhatCover → w ∈ symmSubgroup N →
      ∀ v ∈ L, v ∈ symmSubgroup N
  | [], _, hw, _, _, _, hv => by simp at hv
  | [a], w, hw, _, hwn, v, hv => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hw
    subst hw
    simp only [List.mem_singleton] at hv
    exact hv ▸ hwn
  | a :: b :: rest, w, hw, hc, hwn, v, hv => by
    have hc' := List.isChain_cons_cons.mp hc
    have hlast : (b :: rest).getLast? = some w := by simpa using hw
    have ih := list_bruhat_mem_symmSubgroup hlast hc'.2 hwn
    have hb : b ∈ symmSubgroup N := ih b (List.mem_cons_self ..)
    have ha : a ∈ symmSubgroup N := (hc'.1.lt_and_mem_symmSubgroup hb).2
    exact (List.mem_cons.mp hv).elim (fun h ↦ h ▸ ha) (ih v)

/-- Every vertex in a Bruhat chain ending at $w \in S_N$ lies in $S_N$. -/
theorem BruhatChain.mem_symmSubgroup {N : ℕ} {u w : SymmInf}
    (hw : w ∈ symmSubgroup N) (C : BruhatChain u w) :
    ∀ v ∈ C.vertices, v ∈ symmSubgroup N :=
  list_bruhat_mem_symmSubgroup C.last_eq C.isChain hw

/-- Finiteness of `BruhatChain u w`. -/
theorem finite_bruhatChain (u w : SymmInf) : Finite (BruhatChain u w) := by
  obtain ⟨N, hw⟩ := exists_mem_symmSubgroup w
  refine @Finite.of_injective (BruhatChain u w)
    (Fin (coxeterLength w - coxeterLength u + 1) → symmSubgroup N) inferInstance
    (fun C i ↦ ⟨C.vertices[i.1]'(C.vertices_length.symm ▸ i.2),
      C.mem_symmSubgroup hw _ (List.getElem_mem _)⟩)
    fun C₁ C₂ h ↦ BruhatChain.ext (List.ext_getElem
      (C₁.vertices_length.trans C₂.vertices_length.symm) fun i hi _ ↦
      congrArg Subtype.val (congrFun h ⟨i, C₁.vertices_length ▸ hi⟩))

/-- Fintype instance for `BruhatChain u w`. -/
noncomputable instance instFintypeBruhatChain (u w : SymmInf) : Fintype (BruhatChain u w) :=
  @Fintype.ofFinite (BruhatChain u w) (finite_bruhatChain u w)

/-- Unique Bruhat chain from `u` to `u` (length `0`). -/
def BruhatChain.refl (u : SymmInf) : BruhatChain u u where
  vertices := [u]
  head_eq := rfl
  last_eq := rfl
  isChain := List.isChain_singleton u

/-- Product of `muEdge R` weights along consecutive edges of a vertex list. -/
noncomputable def listEdgeProd (R : Type*) [CommRing R] : List SymmInf → MvPolynomial ℕ R
  | [] => 1
  | [_] => 1
  | a :: b :: rest => muEdge R a b * listEdgeProd R (b :: rest)

@[simp] theorem listEdgeProd_nil (R : Type*) [CommRing R] :
    listEdgeProd R [] = 1 := by
  rfl

@[simp] theorem listEdgeProd_singleton (R : Type*) [CommRing R] (a : SymmInf) :
    listEdgeProd R [a] = 1 := by
  rfl

/-- Step recurrence for `listEdgeProd`. -/
theorem listEdgeProd_cons_cons (R : Type*) [CommRing R] (a b : SymmInf) (rest : List SymmInf) :
    listEdgeProd R (a :: b :: rest) = muEdge R a b * listEdgeProd R (b :: rest) := by
  rfl

private lemma listEdgeProd_eq_prod_fin (R : Type*) [CommRing R] :
    ∀ L : List SymmInf,
      listEdgeProd R L =
        ∏ i : Fin (L.length - 1), muEdge R (L[i.1]'(by omega)) (L[i.1 + 1]'(by omega))
  | [] => by simp [listEdgeProd]
  | [a] => by simp [listEdgeProd]
  | a :: b :: rest => by
    rw [listEdgeProd_cons_cons, listEdgeProd_eq_prod_fin R (b :: rest)]
    symm
    refine (Fin.prod_univ_succ (f := fun i : Fin ((b :: rest).length - 1 + 1) ↦
      muEdge R ((a :: b :: rest)[i.1]'(by
          have := i.2; simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢; omega))
        ((a :: b :: rest)[i.1 + 1]'(by
          have := i.2
          simp only [List.length_cons, Nat.add_sub_cancel] at this ⊢
          omega)))).trans ?_
    rfl

/-- Edge weight $\prod_{i=1}^p \mu(v_{i-1} \to v_i)$ of a Bruhat chain `C`. -/
noncomputable def BruhatChain.edgeWeight (R : Type*) [CommRing R] {u w : SymmInf}
    (C : BruhatChain u w) : MvPolynomial ℕ R :=
  listEdgeProd R C.vertices

/-- Definitional unfolding of `BruhatChain.edgeWeight`. -/
lemma BruhatChain.edgeWeight_def (R : Type*) [CommRing R] {u w : SymmInf}
    (C : BruhatChain u w) : C.edgeWeight R = listEdgeProd R C.vertices := (rfl)

private lemma muEdge_isHomogeneous (R : Type*) [CommRing R] {u v : SymmInf}
    (h : BruhatCover u v) : (muEdge R u v).IsHomogeneous 1 := by
  obtain ⟨a, b, hab, rfl, hlen⟩ := (bruhatCover_def u v).mp h
  rw [muEdge_eq_X_sub_X hab hlen]
  exact (MvPolynomial.isHomogeneous_X R a).sub (MvPolynomial.isHomogeneous_X R b)

private lemma listEdgeProd_isHomogeneous (R : Type*) [CommRing R] :
    ∀ L : List SymmInf, L.IsChain BruhatCover → (listEdgeProd R L).IsHomogeneous (L.length - 1)
  | [], _ => by simpa using MvPolynomial.isHomogeneous_one ℕ R
  | [a], _ => by simpa using MvPolynomial.isHomogeneous_one ℕ R
  | a :: b :: rest, hc => by
    have hc' := List.isChain_cons_cons.mp hc
    have ih := listEdgeProd_isHomogeneous R (b :: rest) hc'.2
    rw [listEdgeProd_cons_cons]
    have hlen : (a :: b :: rest).length - 1 = 1 + ((b :: rest).length - 1) := by simp; omega
    rw [hlen]
    exact (muEdge_isHomogeneous R hc'.1).mul ih

/-- Every `BruhatChain.edgeWeight R C` is homogeneous of degree `ℓ(w) - ℓ(u)`. -/
theorem BruhatChain.edgeWeight_isHomogeneous (R : Type*) [CommRing R] {u w : SymmInf}
    (C : BruhatChain u w) :
    (C.edgeWeight R).IsHomogeneous (coxeterLength w - coxeterLength u) := by
  rw [BruhatChain.edgeWeight_def, ← C.length_sub, BruhatChain.length_def]
  exact listEdgeProd_isHomogeneous R C.vertices C.isChain

end BruhatChains

section LabeledChains

/-- A labeled chain $u = v_0 \xrightarrow{k_1} \dots \xrightarrow{k_p} v_p = w$
of $k$-Bruhat covers in $S_\infty$. -/
@[ext] structure LabeledChain (u w : SymmInf) where
  /-- The sequence of permutations `[v_0, v_1, ..., v_p]`. -/
  vertices : List SymmInf
  /-- The label sequence `[k_1, ..., k_p]`. -/
  labels : List ℕ
  /-- Initial vertex condition `v_0 = u`. -/
  head_eq : vertices.head? = some u
  /-- Terminal vertex condition `v_p = w`. -/
  last_eq : vertices.getLast? = some w
  /-- Length matching `vertices.length = labels.length + 1`. -/
  length_eq : vertices.length = labels.length + 1
  /-- Each step is a $k$-Bruhat cover with label `labels[i]`. -/
  isCover : ∀ i (hi : i < labels.length),
    KBruhatCover labels[i] (vertices[i]'(by omega)) (vertices[i + 1]'(by omega))

private lemma LabeledChain.vertices_ne_nil {u w : SymmInf} (C : LabeledChain u w) :
    C.vertices ≠ [] := by
  intro h
  have hd := C.head_eq
  simp [h] at hd

private lemma getElem_zero_of_head?_eq_some {α : Type*} :
    ∀ {L : List α} {x : α}, L.head? = some x → ∀ (hp : 0 < L.length), L[0]'hp = x
  | [], _, h, _ => by simp at h
  | _ :: _, _, h, _ => by
    simp only [List.head?_cons, Option.some.injEq] at h
    exact h

/-- Forgetting the labels of a `LabeledChain` yields a `BruhatChain`. -/
def LabeledChain.toBruhatChain {u w : SymmInf} (C : LabeledChain u w) : BruhatChain u w where
  vertices := C.vertices
  head_eq := C.head_eq
  last_eq := C.last_eq
  isChain := List.isChain_iff_getElem.mpr fun i hi ↦ by
    have hlen := C.length_eq
    exact (C.isCover i (by omega)).bruhatCover

/-- Number of labels in any `LabeledChain u w` equals `ℓ(w) - ℓ(u)`. -/
theorem LabeledChain.labels_length {u w : SymmInf} (C : LabeledChain u w) :
    C.labels.length = coxeterLength w - coxeterLength u := by
  have h1 := C.toBruhatChain.vertices_length
  have h2 := C.length_eq
  change C.vertices.length = coxeterLength w - coxeterLength u + 1 at h1
  omega

/-- Every label of a `LabeledChain u w` with $w \in S_N$ is strictly less than `N`. -/
theorem LabeledChain.mem_labels_lt {N : ℕ} {u w : SymmInf} (hw : w ∈ symmSubgroup N)
    (C : LabeledChain u w) : ∀ r ∈ C.labels, r < N := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hkc := C.isCover i hi
  have hlen := C.length_eq
  have hvi1 : C.vertices[i + 1]'(by omega) ∈ symmSubgroup N :=
    C.toBruhatChain.mem_symmSubgroup hw _ (List.getElem_mem _)
  obtain ⟨a, b, hak, hkb, heq, _⟩ := (kBruhatCover_def _ _ _).mp hkc
  obtain ⟨a', b', hab', hb'N, heq'⟩ := (hkc.bruhatCover.lt_and_mem_symmSubgroup hvi1).1
  obtain ⟨_, hb_eq⟩ := BruhatCover.unique_swap (by omega) hab' (heq.symm.trans heq')
  omega

/-- Finiteness of `LabeledChain u w`. -/
theorem finite_labeledChain (u w : SymmInf) : Finite (LabeledChain u w) := by
  obtain ⟨N, hw⟩ := exists_mem_symmSubgroup w
  have : Finite {d : List ℕ // d.length = coxeterLength w - coxeterLength u ∧
      ∀ r ∈ d, r < N} :=
    (finite_lists_of_bounded N (coxeterLength w - coxeterLength u)).to_subtype
  refine @Finite.of_injective (LabeledChain u w)
    (BruhatChain u w × {d : List ℕ // d.length = coxeterLength w - coxeterLength u ∧
      ∀ r ∈ d, r < N}) inferInstance
    (fun C ↦ (C.toBruhatChain, ⟨C.labels, C.labels_length, C.mem_labels_lt hw⟩))
    fun C₁ C₂ h ↦ by
      have hv : C₁.vertices = C₂.vertices :=
        congrArg (fun p ↦ p.1.vertices) h
      have hl : C₁.labels = C₂.labels :=
        congrArg (fun p ↦ p.2.1) h
      exact LabeledChain.ext hv hl

/-- Fintype instance for `LabeledChain u w`. -/
noncomputable instance instFintypeLabeledChain (u w : SymmInf) : Fintype (LabeledChain u w) :=
  @Fintype.ofFinite (LabeledChain u w) (finite_labeledChain u w)

/-- Unique empty labeled chain from `u` to `u`. -/
def LabeledChain.refl (u : SymmInf) : LabeledChain u u where
  vertices := [u]
  labels := []
  head_eq := rfl
  last_eq := rfl
  length_eq := rfl
  isCover := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Appending one labeled cover step $v \xrightarrow{d} w$ to the end of a `LabeledChain u v`. -/
def LabeledChain.snoc {u v w : SymmInf} (C : LabeledChain u v) {d : ℕ}
    (hvw : KBruhatCover d v w) : LabeledChain u w where
  vertices := C.vertices ++ [w]
  labels := C.labels ++ [d]
  head_eq := by
    rcases hvs : C.vertices with _ | ⟨a, l⟩
    · exact absurd hvs C.vertices_ne_nil
    · simpa [hvs] using C.head_eq
  last_eq := by simp
  length_eq := by simp [C.length_eq]
  isCover := fun i hi ↦ by
    have hcl := C.length_eq
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < C.labels.length
    · have hi1 : i + 1 < C.vertices.length := by omega
      have hi_v : i < C.vertices.length := by omega
      simp only [List.getElem_append_left hilt, List.getElem_append_left hi_v,
        List.getElem_append_left hi1]
      exact C.isCover i hilt
    · have hieq : i = C.labels.length := by omega
      subst hieq
      have hlen_lt : C.labels.length < C.vertices.length := by omega
      have hv_last : C.vertices[C.labels.length]'hlen_lt = v := by
        rcases List.getLast?_eq_some_iff.mp C.last_eq with ⟨pref, hpref⟩
        have hplen : pref.length = C.labels.length := by
          have := congrArg List.length hpref
          simp [hcl] at this
          omega
        simp [hpref, hplen]
      have hlen_le : C.vertices.length ≤ C.labels.length + 1 := by omega
      simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton,
        List.getElem_append_left hlen_lt, List.getElem_append_right hlen_le,
        show C.labels.length + 1 - C.vertices.length = 0 by omega, hv_last]
      exact hvw

@[simp] theorem LabeledChain.snoc_labels {u v w : SymmInf} (C : LabeledChain u v) {d : ℕ}
    (hvw : KBruhatCover d v w) : (C.snoc hvw).labels = C.labels ++ [d] := by
  rfl

/-- Exact cardinality identity: the number of `LabeledChain u w` with label list `d` equals
`labeledChainCount d u w`. -/
theorem card_labeledChain_eq_labeledChainCount :
    ∀ (d : List ℕ) (u w : SymmInf),
      Fintype.card {C : LabeledChain u w // C.labels = d} = labeledChainCount d u w
  | [], u, w => by
    classical
    rw [labeledChainCount_nil]
    by_cases huw : u = w
    · subst huw
      rw [ite_eq_left rfl, Fintype.card_eq_one_iff]
      refine ⟨⟨LabeledChain.refl u, rfl⟩, fun ⟨C, hC⟩ ↦ ?_⟩
      ext1
      apply LabeledChain.ext _ hC
      have hlen : C.vertices.length = 1 := by rw [C.length_eq, hC]; rfl
      rcases hvs : C.vertices with _ | ⟨x, _ | _⟩
      · simp [hvs] at hlen
      · have hhd := C.head_eq
        simp only [hvs, List.head?_cons, Option.some.injEq] at hhd
        subst hhd
        rfl
      · simp [hvs] at hlen
    · rw [ite_eq_right huw, Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨C, hC⟩ ↦ huw ?_⟩
      have hlen : C.vertices.length = 1 := by rw [C.length_eq, hC]; rfl
      rcases hvs : C.vertices with _ | ⟨x, _ | _⟩
      · simp [hvs] at hlen
      · have hhd := C.head_eq
        have hlt := C.last_eq
        simp only [hvs, List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhd hlt
        exact hhd.symm.trans hlt
      · simp [hvs] at hlen
  | a :: ds, u, w => by
    classical
    rw [labeledChainCount_cons]
    let e : {C : LabeledChain u w // C.labels = a :: ds} ≃
        Σ v : kBruhatCovers a u, {C' : LabeledChain v.1 w // C'.labels = ds} :=
      { toFun := fun ⟨C, hC⟩ ↦
          have hlen : C.vertices.length = ds.length + 2 := by rw [C.length_eq, hC]; rfl
          have hv0 : C.vertices[0]'(by omega) = u :=
            getElem_zero_of_head?_eq_some C.head_eq (by omega)
          let v : SymmInf := C.vertices[1]'(by omega)
          have hv_cov : v ∈ kBruhatCovers a u := by
            rw [mem_kBruhatCovers_iff]
            have h0 := C.isCover 0 (by rw [hC]; simp)
            simp only [hC, List.getElem_cons_zero] at h0
            rwa [hv0] at h0
          ⟨⟨v, hv_cov⟩,
            { vertices := C.vertices.tail
              labels := ds
              head_eq := by
                rcases hvs : C.vertices with _ | ⟨x, _ | ⟨y, tl⟩⟩
                · simp [hvs] at hlen
                · simp [hvs] at hlen
                · have hy : y = v := by simp [v, hvs]
                  simp [hy]
              last_eq := by
                rcases hvs : C.vertices with _ | ⟨x, _ | ⟨y, tl⟩⟩
                · simp [hvs] at hlen
                · simp [hvs] at hlen
                · simpa [hvs] using C.last_eq
              length_eq := by simp [hlen]
              isCover := fun i hi ↦ by
                have h := C.isCover (i + 1) (by rw [hC]; simp; omega)
                simp only [hC, List.getElem_cons_succ, List.getElem_tail] at h ⊢
                exact h }, rfl⟩
        invFun := fun ⟨v, ⟨C', hC'⟩⟩ ↦
          ⟨{ vertices := u :: C'.vertices
             labels := a :: ds
             head_eq := rfl
             last_eq := by
               simpa [List.getLast?_cons_of_ne_nil C'.vertices_ne_nil] using C'.last_eq
             length_eq := by simp [C'.length_eq, hC']
             isCover := fun i hi ↦ by
               cases i with
               | zero =>
                 have hpos : 0 < C'.vertices.length := by rw [C'.length_eq]; omega
                 have h0 : C'.vertices[0]'hpos = v.1 :=
                   getElem_zero_of_head?_eq_some C'.head_eq hpos
                 simpa [h0] using mem_kBruhatCovers_iff.mp v.2
               | succ i =>
                 have hi' : i < C'.labels.length := by rw [hC']; simpa using hi
                 simpa [hC'] using C'.isCover i hi' }, rfl⟩
        left_inv := fun ⟨C, hC⟩ ↦ by
          ext1
          apply LabeledChain.ext _ hC.symm
          have hlen : C.vertices.length = ds.length + 2 := by rw [C.length_eq, hC]; rfl
          rcases hvs : C.vertices with _ | ⟨x, _ | ⟨y, tl⟩⟩
          · simp [hvs] at hlen
          · simp [hvs] at hlen
          · have hx := C.head_eq
            simp [hvs] at hx
            simp [hvs, hx]
        right_inv := fun ⟨v, ⟨C', hC'⟩⟩ ↦ by
          have hpos : 0 < C'.vertices.length := by rw [C'.length_eq]; omega
          have h0 : C'.vertices[0]'hpos = v.1 :=
            getElem_zero_of_head?_eq_some C'.head_eq hpos
          have hpair : ∀ {v₁ v₂ : ↥(kBruhatCovers a u)} (hv : v₁ = v₂)
              {C₁ : {C : LabeledChain v₁.1 w // C.labels = ds}}
              {C₂ : {C : LabeledChain v₂.1 w // C.labels = ds}},
              C₁.1.vertices = C₂.1.vertices →
              (⟨v₁, C₁⟩ : Σ v : ↥(kBruhatCovers a u),
                {C : LabeledChain v.1 w // C.labels = ds}) = ⟨v₂, C₂⟩ := by
            rintro v₁ v₂ rfl ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ hv
            have hC : C₁ = C₂ := LabeledChain.ext hv (h₁.trans h₂.symm)
            subst hC; rfl
          exact hpair (Subtype.ext h0) rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma,
      ← Finset.sum_coe_sort (kBruhatCovers a u) (fun v ↦ labeledChainCount ds v w)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact card_labeledChain_eq_labeledChainCount ds v.1 w

end LabeledChains

section SkewDualSchubert

/-- Fundamental root-difference polynomial $X_d = x_d - x_{d+1} \in R[x]$. -/
noncomputable def xDiff (R : Type*) [CommRing R] (d : ℕ) : MvPolynomial ℕ R :=
  MvPolynomial.X d - MvPolynomial.X (d + 1)

/-- Definitional unfolding of `xDiff`. -/
lemma xDiff_def (R : Type*) [CommRing R] (d : ℕ) :
    xDiff R d = MvPolynomial.X d - MvPolynomial.X (d + 1) := (rfl)

/-- Every `xDiff R d` is homogeneous of degree `1`. -/
theorem xDiff_isHomogeneous (R : Type*) [CommRing R] (d : ℕ) :
    (xDiff R d).IsHomogeneous 1 :=
  (MvPolynomial.isHomogeneous_X R d).sub (MvPolynomial.isHomogeneous_X R (d + 1))

/-- Truncation annihilates `xDiff R d` whenever `N ≤ d`. -/
theorem truncProj_xDiff_of_ge (R : Type*) [CommRing R] {N d : ℕ} (hd : N ≤ d) :
    truncProj R N (xDiff R d) = 0 := by
  rw [xDiff_def, map_sub, truncProj_X, truncProj_X,
    ite_eq_right (Nat.not_lt.mpr hd), ite_eq_right (by omega), sub_self]

private lemma sum_Ico_sub_succ {M : Type*} [AddCommGroup M] (f : ℕ → M) :
    ∀ {i m : ℕ}, i ≤ m → ∑ d ∈ Finset.Ico i m, (f d - f (d + 1)) = f i - f m
  | i, 0, him => by
    obtain rfl : i = 0 := by omega
    simp
  | i, m + 1, him => by
    by_cases heq : i = m + 1
    · subst heq; simp
    · rw [Finset.sum_Ico_succ_top (by omega : i ≤ m), sum_Ico_sub_succ f (by omega)]
      abel

/-- Telescoping sum of truncated differences: for `i < N`,
$\sum_{d=i}^{N-1} P_N(X_d) = x_i$. -/
theorem sum_Ico_truncProj_xDiff (R : Type*) [CommRing R] {N i : ℕ} (hi : i < N) :
    ∑ d ∈ Finset.Ico i N, truncProj R N (xDiff R d) = MvPolynomial.X i := by
  simp_rw [xDiff_def, map_sub]
  rw [sum_Ico_sub_succ (fun d ↦ truncProj R N (MvPolynomial.X d)) hi.le,
    truncProj_X, truncProj_X, ite_eq_left hi, ite_eq_right (lt_irrefl N), sub_zero]

/-- Skew dual Schubert polynomial:
$\mathfrak{D}_{u, w} = \frac{1}{p!} \sum_{C : u \to \dots \to w}
\prod_{i=1}^p \mu(v_{i-1} \to v_i)$, where $p = \ell(w) - \ell(u)$. -/
noncomputable def skewDualSchubert (A : Type*) [CommRing A] [Algebra ℚ A]
    (u w : SymmInf) : MvPolynomial ℕ A :=
  algebraMap ℚ A (1 / ((coxeterLength w - coxeterLength u).factorial : ℚ)) •
    ∑ C : BruhatChain u w, C.edgeWeight A

/-- Definitional unfolding of `skewDualSchubert`. -/
lemma skewDualSchubert_def (A : Type*) [CommRing A] [Algebra ℚ A] (u w : SymmInf) :
    skewDualSchubert A u w =
      algebraMap ℚ A (1 / ((coxeterLength w - coxeterLength u).factorial : ℚ)) •
        ∑ C : BruhatChain u w, C.edgeWeight A := (rfl)

/-- Diagonal normalization $\mathfrak{D}_{u, u} = 1$. -/
@[simp] theorem skewDualSchubert_self (A : Type*) [CommRing A] [Algebra ℚ A] (u : SymmInf) :
    skewDualSchubert A u u = 1 := by
  classical
  rw [skewDualSchubert_def, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, map_one,
    one_smul]
  have h1 : Fintype.card (BruhatChain u u) = 1 := Fintype.card_eq_one_iff.mpr
    ⟨BruhatChain.refl u, fun C ↦ by
      have hlen : C.vertices.length = 1 := by simpa using C.vertices_length
      rcases hvs : C.vertices with _ | ⟨x, _ | _⟩
      · simp [hvs] at hlen
      · have hx : C.vertices.head? = some u := C.head_eq
        simp only [hvs, List.head?_cons, Option.some.injEq] at hx
        subst hx
        exact BruhatChain.ext (by simp [hvs, BruhatChain.refl])
      · simp [hvs] at hlen⟩
  rw [Fintype.sum_eq_single (BruhatChain.refl u) fun C hne ↦ by
    exfalso
    exact hne (Fintype.card_le_one_iff.mp h1.le C _)]
  simp [BruhatChain.edgeWeight_def, BruhatChain.refl]

/-- Vanishing $\mathfrak{D}_{u, w} = 0$ when $u \not\le w$ in Bruhat order. -/
theorem skewDualSchubert_eq_zero_of_not_bruhatLE (A : Type*) [CommRing A] [Algebra ℚ A]
    {u w : SymmInf} (h : ¬ BruhatLE u w) : skewDualSchubert A u w = 0 := by
  have : IsEmpty (BruhatChain u w) := ⟨fun C ↦ h C.bruhatLE⟩
  rw [skewDualSchubert_def, Fintype.sum_empty, smul_zero]

/-- Homogeneity: `skewDualSchubert A u w` is homogeneous of degree $\ell(w) - \ell(u)$. -/
theorem skewDualSchubert_isHomogeneous (A : Type*) [CommRing A] [Algebra ℚ A] (u w : SymmInf) :
    (skewDualSchubert A u w).IsHomogeneous (coxeterLength w - coxeterLength u) := by
  rw [skewDualSchubert_def, MvPolynomial.smul_eq_C_mul]
  rw [← zero_add (coxeterLength w - coxeterLength u)]
  exact (@MvPolynomial.isHomogeneous_C ℕ A _ _).mul
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun C _ ↦ C.edgeWeight_isHomogeneous A)

private lemma finite_kBruhatLabels (u v : SymmInf) : {d : ℕ | KBruhatCover d u v}.Finite := by
  by_cases h : BruhatCover u v
  · obtain ⟨a, b, hab, rfl, hlen⟩ := (bruhatCover_def u v).mp h
    refine (Finset.Ico a b).finite_toSet.subset fun d hd ↦ Finset.mem_coe.mpr ?_
    exact Finset.mem_Ico.mpr ((kBruhatCover_iff_of_bruhatCover hab hlen).mp hd)
  · refine Set.finite_empty.subset fun d hd ↦ False.elim (h hd.bruhatCover)

private lemma muEdge_eq_sum_kBruhatLabels (R : Type*) [CommRing R] {u v : SymmInf}
    (h : BruhatCover u v) :
    muEdge R u v = ∑ d ∈ (finite_kBruhatLabels u v).toFinset, xDiff R d := by
  classical
  obtain ⟨a, b, hab, rfl, hlen⟩ := (bruhatCover_def u v).mp h
  rw [muEdge_eq_sum_Ico hab hlen]
  refine Finset.sum_congr (Finset.ext fun d ↦ ?_) fun _ _ ↦ rfl
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_Ico]
  exact (kBruhatCover_iff_of_bruhatCover hab hlen).symm

private lemma BruhatChain.getElem_lt {u w : SymmInf} (C : BruhatChain u w) (i : Fin C.length) :
    i.1 < C.vertices.length := by
  have hlen := C.length_def
  omega

private lemma BruhatChain.getElem_succ_lt {u w : SymmInf} (C : BruhatChain u w)
    (i : Fin C.length) : i.1 + 1 < C.vertices.length := by
  have hlen := C.length_def
  have hne := C.vertices_ne_nil
  have hpos := List.length_pos_of_ne_nil hne
  omega

/-- **Hamaker's labeled-chain formula**:
$\mathfrak{D}_{u, w} = \frac{1}{p!} \sum_{C : u \xrightarrow{d_1} \dots \xrightarrow{d_p} w}
X_{d_1} \cdots X_{d_p}$. -/
theorem skewDualSchubert_eq_labeledChain_sum (A : Type*) [CommRing A] [Algebra ℚ A]
    (u w : SymmInf) :
    skewDualSchubert A u w =
      algebraMap ℚ A (1 / ((coxeterLength w - coxeterLength u).factorial : ℚ)) •
        ∑ C : LabeledChain u w, (C.labels.map (xDiff A)).prod := by
  classical
  rw [skewDualSchubert_def]
  congr 1
  let S (C : BruhatChain u w) (i : Fin C.length) : Finset ℕ :=
    (finite_kBruhatLabels (C.vertices[i.1]'(C.getElem_lt i))
      (C.vertices[i.1 + 1]'(C.getElem_succ_lt i))).toFinset
  have hchain : ∀ C : BruhatChain u w,
      C.edgeWeight A =
        ∑ f : (∀ i : Fin C.length, ↥(S C i)), ∏ i : Fin C.length, xDiff A (f i).1 := fun C ↦ by
    rw [BruhatChain.edgeWeight_def, listEdgeProd_eq_prod_fin]
    have hcov : ∀ i : Fin C.length,
        BruhatCover (C.vertices[i.1]'(C.getElem_lt i))
          (C.vertices[i.1 + 1]'(C.getElem_succ_lt i)) :=
      fun i ↦ (List.isChain_iff_getElem.mp C.isChain) i.1 (by have := C.getElem_succ_lt i; omega)
    calc ∏ i : Fin C.length,
          muEdge A (C.vertices[i.1]'(C.getElem_lt i)) (C.vertices[i.1 + 1]'(C.getElem_succ_lt i))
        = ∏ i : Fin C.length, ∑ d ∈ S C i, xDiff A d :=
          Finset.prod_congr rfl fun i _ ↦ muEdge_eq_sum_kBruhatLabels A (hcov i)
      _ = ∏ i : Fin C.length, ∑ d : ↥(S C i), xDiff A d.1 :=
          Finset.prod_congr rfl fun i _ ↦ (Finset.sum_coe_sort (S C i) (xDiff A)).symm
      _ = ∑ f : (∀ i : Fin C.length, ↥(S C i)), ∏ i : Fin C.length, xDiff A (f i).1 :=
          Fintype.prod_sum fun i (d : ↥(S C i)) ↦ xDiff A d.1
  simp_rw [hchain]
  rw [← Fintype.sum_sigma']
  let e : (Σ C : BruhatChain u w, ∀ i : Fin C.length, ↥(S C i)) ≃ LabeledChain u w :=
    { toFun := fun ⟨C, f⟩ ↦
        { vertices := C.vertices
          labels := List.ofFn fun i : Fin C.length ↦ (f i).1
          head_eq := C.head_eq
          last_eq := C.last_eq
          length_eq := by
            have := C.vertices_length
            rw [List.length_ofFn, C.length_sub]
            exact this
          isCover := fun i hi ↦ by
            rw [List.length_ofFn] at hi
            have hmem := (f ⟨i, hi⟩).2
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem
            simpa using hmem }
      invFun := fun L ↦
        ⟨L.toBruhatChain, fun i ↦
          have hi : i.1 < L.labels.length := by
            have h1 := L.length_eq
            have h2 : i.1 < L.vertices.length - 1 := i.2
            omega
          ⟨L.labels[i.1]'hi, by
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            exact L.isCover i.1 hi⟩⟩
      left_inv := fun ⟨C, f⟩ ↦ by
        have hpair : ∀ {C₁ C₂ : BruhatChain u w} (hC : C₁ = C₂)
            {f₁ : ∀ i : Fin C₁.length, ↥(S C₁ i)} {f₂ : ∀ i : Fin C₂.length, ↥(S C₂ i)},
            (∀ (i : Fin C₁.length) (j : Fin C₂.length), i.1 = j.1 → (f₁ i).1 = (f₂ j).1) →
            (⟨C₁, f₁⟩ : Σ C : BruhatChain u w, ∀ i : Fin C.length, ↥(S C i)) = ⟨C₂, f₂⟩ := by
          rintro C₁ C₂ rfl f₁ f₂ hf
          congr 1; funext i; exact Subtype.ext (hf i i rfl)
        refine hpair (BruhatChain.ext rfl) fun i j hij ↦ ?_
        dsimp only
        rw [List.getElem_ofFn]
        exact congrArg (fun k ↦ (f k).1) (Fin.ext hij)
      right_inv := fun L ↦ LabeledChain.ext rfl (List.ext_getElem
        (by rw [List.length_ofFn, L.toBruhatChain.length_sub, L.labels_length])
        fun i hi _ ↦ by simp) }
  have hlab : ∀ x : (Σ C : BruhatChain u w, ∀ i : Fin C.length, ↥(S C i)),
      (e x).labels = List.ofFn fun i : Fin x.1.length ↦ (x.2 i).1 := fun ⟨_, _⟩ ↦ rfl
  refine Fintype.sum_equiv e _ _ fun ⟨C, f⟩ ↦ ?_
  rw [hlab ⟨C, f⟩, List.map_ofFn, List.prod_ofFn]
  rfl

/-- Grouping `skewDualSchubert_eq_labeledChain_sum` by label lists of bounded length. -/
theorem skewDualSchubert_eq_sum_labeledChainCount (A : Type*) [CommRing A] [Algebra ℚ A]
    (u w : SymmInf) (N : ℕ) (hw : w ∈ symmSubgroup N) :
    skewDualSchubert A u w =
      algebraMap ℚ A (1 / ((coxeterLength w - coxeterLength u).factorial : ℚ)) •
        ∑ d ∈ (finite_lists_of_bounded N (coxeterLength w - coxeterLength u)).toFinset,
          (labeledChainCount d u w : A) • (d.map (xDiff A)).prod := by
  classical
  rw [skewDualSchubert_eq_labeledChain_sum]
  congr 1
  let B := (finite_lists_of_bounded N (coxeterLength w - coxeterLength u)).toFinset
  have hpart : (∑ C : LabeledChain u w, (C.labels.map (xDiff A)).prod) =
      ∑ d ∈ B, ∑ C : {C : LabeledChain u w // C.labels = d},
        (C.1.labels.map (xDiff A)).prod := by
    rw [← Finset.sum_coe_sort B, ← Fintype.sum_sigma']
    let e : LabeledChain u w ≃ Σ d : B, {C : LabeledChain u w // C.labels = d.1} :=
      { toFun := fun C ↦
          ⟨⟨C.labels, (finite_lists_of_bounded N _).mem_toFinset.mpr
            ⟨C.labels_length, C.mem_labels_lt hw⟩⟩, ⟨C, rfl⟩⟩
        invFun := fun ⟨_, C⟩ ↦ C.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨d, ⟨C, hC⟩⟩ ↦ by
          have hpair : ∀ {d₁ d₂ : ↥B} (hd : d₁ = d₂)
              {C₁ : {C : LabeledChain u w // C.labels = d₁.1}}
              {C₂ : {C : LabeledChain u w // C.labels = d₂.1}},
              C₁.1 = C₂.1 →
              (⟨d₁, C₁⟩ : Σ d : ↥B, {C : LabeledChain u w // C.labels = d.1}) = ⟨d₂, C₂⟩ := by
            rintro d₁ d₂ rfl ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ rfl; rfl
          exact hpair (Subtype.ext hC) rfl }
    exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
  rw [hpart]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hc : ∀ C : {C : LabeledChain u w // C.labels = d},
      (C.1.labels.map (xDiff A)).prod = (d.map (xDiff A)).prod :=
    fun ⟨_, hC⟩ ↦ by rw [hC]
  simp_rw [hc, Finset.sum_const, Finset.card_univ,
    card_labeledChain_eq_labeledChainCount d u w, ← Nat.cast_smul_eq_nsmul A]

end SkewDualSchubert

end Papers.arxiv_2311_18099
