module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: DARÍO GARCÍA, MELISSA ROBLES,
   "PSEUDOFINITENESS AND MEASURABILITY OF THE EVERYWHERE INFINITE FOREST", arXiv:2309.00991,
   https://arxiv.org/abs/2309.00991, DOI: https://doi.org/10.1017/jsl.2025.10172. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00991.Defs
public import Papers.arxiv_2309_00991.AcyclicGraphs
public import Papers.arxiv_2309_00991.DistLangBridge

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases

/-!
# Quantifier Elimination in $\mathcal{L}'$ (`arXiv:2309.00991v1`, Proposition 3.3)

Formalization of Proposition `\label{qe-Tr-Tinfty}` in Section 3.1 of Darío García & Melissa
Robles, *"Pseudofiniteness and measurability of the everywhere infinite forest"*, *J. Symbolic
Logic* (2025), DOI `10.1017/jsl.2025.10172` (`arXiv:2309.00991v1`), verified under standard Lean
axioms. Completeness, prime models, strong minimality, and $\omega$-stability appear in
`TreeStability.lean`.

## Main declarations

* `qe_T_infty_dist`: `T_infty_dist.HasQuantifierElimination` in `distLang`
* `qe_T_reg_inf_dist`: `(T_reg_inf_dist r).HasQuantifierElimination` for every `r : ℕ`
* `qe_T_reg_dist`: `(T_reg_dist r).HasQuantifierElimination` for `2 ≤ r`
* `structure_qe_of_model_T_infty_dist`, `structure_qe_of_model_T_reg_inf_dist`,
  `structure_qe_of_model_T_reg_dist`
* `exists_isQF_distLang_of_graphBoundedFormula`,
  `exists_isQF_distLang_of_graphBoundedFormula_T_reg_inf`,
  `exists_isQF_distLang_of_graphBoundedFormula_T_reg`

## Source correspondence

* `main.tex` (`arXiv:2309.00991v1`):
  Proposition `\label{qe-Tr-Tinfty}` (`L762–780`).

## Formalization notes

* For the literal theory `T_reg_dist r` (`\label{def:Tr}`, `L745–751`, where the infinity
  scheme is commented out in the compiled TeX), quantifier elimination in `distLang` fails for
  $r \in \{0, 1\}$ and is established in `TreeStability.lean`; adjoining the infinity scheme
  (`T_reg_inf_dist r`) repairs quantifier elimination for all $r \in \mathbb{N}$, and for `2 ≤ r`
  every nonempty model already models `T_reg_inf_dist r`.
-/

public section

namespace Papers.arxiv_2309_00991

open FirstOrder FirstOrder.Language SimpleGraph Set

/-! ## Quantifier Elimination in $\mathcal{L}'$ (Proposition 3.3) -/

private def shiftVarEquiv (k n : ℕ) : (Fin k ⊕ Fin (n + 1)) ≃ (Fin (k + n) ⊕ Fin 1) where
  toFun
    | .inl i => .inl (Fin.castAdd n i)
    | .inr j => j.lastCases (.inr 0) (fun m ↦ .inl (Fin.natAdd k m))
  invFun
    | .inl p => Fin.addCases .inl (fun m ↦ .inr m.castSucc) p
    | .inr _ => .inr (Fin.last n)
  left_inv x := by
    rcases x with i | j
    · simp [Fin.addCases]
    · refine j.lastCases ?_ fun m ↦ ?_
      · simp
      · simp [Fin.addCases]
  right_inv x := by
    rcases x with p | j
    · refine Fin.addCases (fun i ↦ ?_) (fun m ↦ ?_) p <;> simp [Fin.addCases]
    · rw [Fin.eq_zero j]
      simp

private noncomputable def shiftQF {L : Language} {k n : ℕ}
    (φ : L.BoundedFormula (Fin k) (n + 1)) : L.BoundedFormula (Fin (k + n)) 1 :=
  BoundedFormula.relabel (shiftVarEquiv k n) φ.toFormula

private lemma isAtomic_toFormula {L : Language} {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsAtomic) : φ.toFormula.IsAtomic := by
  cases hφ with
  | equal t₁ t₂ => exact BoundedFormula.IsAtomic.equal _ _
  | rel R ts => exact BoundedFormula.IsAtomic.rel _ _

private lemma shiftQF_isAtomic {L : Language} {k n : ℕ}
    {φ : L.BoundedFormula (Fin k) (n + 1)} (hφ : φ.IsAtomic) : (shiftQF φ).IsAtomic :=
  (isAtomic_toFormula hφ).relabel _

private lemma shiftQF_isLiteral {L : Language} {k n : ℕ}
    {φ : L.BoundedFormula (Fin k) (n + 1)} (hφ : φ.IsLiteral) : (shiftQF φ).IsLiteral := by
  rcases (BoundedFormula.isLiteral_iff φ).mp hφ with hA | ⟨ψ, hψ, rfl⟩
  · exact (shiftQF_isAtomic hA).isLiteral
  · have heq : shiftQF (∼ψ) = ∼(shiftQF ψ) := rfl
    rw [heq]
    exact (shiftQF_isAtomic hψ).isLiteral_not

private lemma realize_shiftQF {L : Language} {M : Type*} [L.Structure M]
    {k n : ℕ} {φ : L.BoundedFormula (Fin k) (n + 1)}
    (v : Fin k → M) (xs : Fin n → M) (x : M) :
    (shiftQF φ).Realize (Fin.addCases v xs) ![x] ↔ φ.Realize v (Fin.snoc xs x) := by
  dsimp only [shiftQF]
  rw [BoundedFormula.realize_relabel]
  have hsum : (Sum.elim (Fin.addCases v xs) (![x] ∘ Fin.castAdd 0) ∘ shiftVarEquiv k n) =
      Sum.elim v (Fin.snoc xs x) := by
    ext (i | m)
    · simp [shiftVarEquiv]
    · refine m.lastCases ?_ fun p ↦ ?_
      · simp [shiftVarEquiv]
      · simp [shiftVarEquiv]
  have hxs : (![x] ∘ Fin.natAdd 1) = (default : Fin 0 → M) := Subsingleton.elim _ _
  rw [hsum, hxs]
  exact BoundedFormula.realize_toFormula φ (Sum.elim v (Fin.snoc xs x))

private lemma restrictFreeVar_isAtomic {L : Language} {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsAtomic) (f : ↥φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsAtomic := by
  cases hφ with
  | equal t₁ t₂ => exact BoundedFormula.IsAtomic.equal _ _
  | rel R ts => exact BoundedFormula.IsAtomic.rel _ _

private lemma restrictFreeVar_isLiteral {L : Language} {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsLiteral) (f : ↥φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsLiteral := by
  rcases (BoundedFormula.isLiteral_iff φ).mp hφ with hA | ⟨ψ, hψ, rfl⟩
  · exact (restrictFreeVar_isAtomic hA f).isLiteral
  · have hA : (∼ψ).restrictFreeVar f = ∼(ψ.restrictFreeVar
        (f ∘ Set.inclusion Finset.subset_union_left)) := rfl
    rw [hA]
    exact (restrictFreeVar_isAtomic hψ _).isLiteral_not

private lemma mem_freeVarUnion_of_mem {L : Language} {α : Type*} [DecidableEq α] {n : ℕ}
    {δ : L.BoundedFormula α n} {l : List (L.BoundedFormula α n)} (hδ : δ ∈ l) :
    δ.freeVarFinset ⊆ l.foldr (fun φ acc ↦ φ.freeVarFinset ∪ acc) ∅ := by
  induction l with
  | nil => simp at hδ
  | cons a t ih =>
    rcases List.mem_cons.mp hδ with rfl | ht
    · exact Finset.subset_union_left
    · exact (ih ht).trans Finset.subset_union_right

private lemma isQF_mapFreeVar {L : Language} {α β : Type*} (g : α → β) :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsQF → (φ.mapFreeVar g).IsQF
  | _, .falsum, _ => .falsum
  | _, .equal _ _, _ => (BoundedFormula.IsAtomic.equal _ _).isQF
  | _, .rel _ _, _ => (BoundedFormula.IsAtomic.rel _ _).isQF
  | _, .imp _ _, .imp h₁ h₂ => (isQF_mapFreeVar g h₁).imp (isQF_mapFreeVar g h₂)

private lemma hasQuantifierElimination_of_ex_listInf_fin_one {L : Language}
    {T : L.Theory}
    (hFin1 : ∀ (s : ℕ) (l : List (L.BoundedFormula (Fin s) 1)),
      (∀ δ ∈ l, δ.IsLiteral) →
        ∃ ψ : L.BoundedFormula (Fin s) 0, ψ.IsQF ∧ ((BoundedFormula.listInf l).ex ⇔[T] ψ)) :
    T.HasQuantifierElimination := by
  rw [Theory.hasQuantifierElimination_iff_ex_listInf_isLiteral]
  intro α n l hl
  classical
  let s : Finset α := l.foldr (fun φ acc ↦ φ.freeVarFinset ∪ acc) ∅
  let e : ↥s ≃ Fin s.card := s.equivFin
  let l₀ : List (L.BoundedFormula (Fin (s.card + n)) 1) :=
    l.pmap (fun δ hδ ↦ shiftQF (δ.restrictFreeVar
      (fun a ↦ e ⟨a.1, mem_freeVarUnion_of_mem hδ a.2⟩))) (fun _ h ↦ h)
  have hl₀ : ∀ δ' ∈ l₀, δ'.IsLiteral := by
    intro δ' hδ'
    obtain ⟨δ, hδ, rfl⟩ := List.mem_pmap.mp hδ'
    exact shiftQF_isLiteral (restrictFreeVar_isLiteral (hl δ hδ) _)
  obtain ⟨ψ₀, hψ₀, h₀⟩ := hFin1 (s.card + n) l₀ hl₀
  let g : Fin (s.card + n) → α ⊕ Fin n :=
    Fin.addCases (fun k ↦ Sum.inl (e.symm k).1) Sum.inr
  let ψ : L.BoundedFormula α n :=
    ((ψ₀.mapFreeVar g).relabel (Sum.elim Sum.inl Sum.inr)).castLE (Nat.add_zero n).le
  have hψ_qf : ψ.IsQF := ((isQF_mapFreeVar g hψ₀).relabel _).castLE
  refine ⟨ψ, hψ_qf, fun M v xs ↦ ?_⟩
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex]
  let v₀ : Fin s.card → M := fun k ↦ v (e.symm k).1
  have h₀M := BoundedFormula.realize_iff.mp
    (Theory.ModelsBoundedFormula.realize_boundedFormula h₀ M (v := Fin.addCases v₀ xs)
      (xs := default))
  rw [BoundedFormula.realize_ex] at h₀M
  have hψ_real : ψ.Realize v xs ↔ ψ₀.Realize (Fin.addCases v₀ xs) default := by
    dsimp only [ψ]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero n), BoundedFormula.realize_relabel,
      BoundedFormula.realize_mapFreeVar]
    have hxs : ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.natAdd n) = (default : Fin 0 → M) :=
      Subsingleton.elim _ _
    have hcomp : ((Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘
        Sum.elim Sum.inl Sum.inr) ∘ g) = Fin.addCases v₀ xs := by
      ext p
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) p
      · simp [g, v₀]
      · simp [g, Fin.castAdd]
    rw [hxs, hcomp]
  have hex_eq : (∃ x : M, (BoundedFormula.listInf l).Realize v (Fin.snoc xs x)) ↔
      (∃ x : M, (BoundedFormula.listInf l₀).Realize (Fin.addCases v₀ xs) (Fin.snoc default x)) := by
    refine exists_congr fun x ↦ ?_
    have hsnoc : Fin.snoc (default : Fin 0 → M) x = ![x] := by
      ext i
      rw [Fin.eq_zero i]
      rfl
    rw [hsnoc]
    simp only [BoundedFormula.realize_listInf, l₀, List.mem_pmap]
    constructor
    · rintro h δ' ⟨δ, hδ, rfl⟩
      rw [realize_shiftQF]
      exact (BoundedFormula.realize_restrictFreeVar (M := M) (v := v₀) (v' := v)
        (xs := Fin.snoc xs x) fun a ↦ by simp [v₀]).mpr (h δ hδ)
    · rintro h δ hδ
      have h1 := h _ ⟨δ, hδ, rfl⟩
      rw [realize_shiftQF] at h1
      exact (BoundedFormula.realize_restrictFreeVar (M := M) (v := v₀) (v' := v)
        (xs := Fin.snoc xs x) fun a ↦ by simp [v₀]).mp h1
  exact hex_eq.trans (h₀M.trans hψ_real.symm)

private def distLitMaxK {α : Type*} {n : ℕ} : distLang.BoundedFormula α n → ℕ
  | .rel (.dist k) _ => k
  | .imp (.rel (.dist k) _) .falsum => k
  | _ => 0

private def distListMaxK {α : Type*} {n : ℕ} : List (distLang.BoundedFormula α n) → ℕ
  | [] => 0
  | δ :: l => max (distLitMaxK δ) (distListMaxK l)

private lemma le_distListMaxK_of_mem {α : Type*} {n : ℕ}
    {δ : distLang.BoundedFormula α n} {l : List (distLang.BoundedFormula α n)} (h : δ ∈ l) :
    distLitMaxK δ ≤ distListMaxK l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact le_max_left _ _
    · exact (ih ht).trans (le_max_right _ _)

private abbrev DistDiagram (s K : ℕ) : Type := Fin s → Fin s → Option (Fin (K + 1))

private noncomputable def diagLiteral {s K : ℕ} (i j : Fin s) (o : Option (Fin (K + 1))) :
    distLang.BoundedFormula (Fin s) 0 :=
  match o with
  | some d => distAtomBoundedFormula d.1 (.var (.inl i)) (.var (.inl j))
  | none => BoundedFormula.iInf fun d : Fin (K + 1) ↦
      ∼(distAtomBoundedFormula d.1 (.var (.inl i)) (.var (.inl j)))

private lemma isQF_iInf {L : Language} {α β : Type*} [Finite β] {n : ℕ}
    (f : β → L.BoundedFormula α n) (hf : ∀ b, (f b).IsQF) :
    (BoundedFormula.iInf f).IsQF := by
  let _ := Fintype.ofFinite β
  change (((Finset.univ : Finset β).toList.map f).foldr (· ⊓ ·) ⊤).IsQF
  induction (Finset.univ : Finset β).toList with
  | nil => exact BoundedFormula.IsQF.top
  | cons b t ih => exact (hf b).inf ih

private lemma isQF_iSup {L : Language} {α β : Type*} [Finite β] {n : ℕ}
    (f : β → L.BoundedFormula α n) (hf : ∀ b, (f b).IsQF) :
    (BoundedFormula.iSup f).IsQF := by
  let _ := Fintype.ofFinite β
  change (((Finset.univ : Finset β).toList.map f).foldr (· ⊔ ·) ⊥).IsQF
  induction (Finset.univ : Finset β).toList with
  | nil => exact BoundedFormula.isQF_bot
  | cons b t ih => exact (hf b).sup ih

private lemma isQF_diagLiteral {s K : ℕ} (i j : Fin s) (o : Option (Fin (K + 1))) :
    (diagLiteral i j o).IsQF := by
  cases o with
  | some d =>
    dsimp only [diagLiteral]
    rw [distAtomBoundedFormula_def]
    exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | none =>
    refine isQF_iInf _ fun d ↦ ?_
    rw [distAtomBoundedFormula_def]
    exact (BoundedFormula.IsAtomic.rel _ _).isQF.not

private noncomputable def diagFormula {s K : ℕ} (δ : DistDiagram s K) :
    distLang.BoundedFormula (Fin s) 0 :=
  BoundedFormula.iInf fun p : Fin s × Fin s ↦ diagLiteral p.1 p.2 (δ p.1 p.2)

private lemma isQF_diagFormula {s K : ℕ} (δ : DistDiagram s K) : (diagFormula δ).IsQF :=
  isQF_iInf _ fun p ↦ isQF_diagLiteral p.1 p.2 (δ p.1 p.2)

private noncomputable def diagramOf {M : Type*} (G : SimpleGraph M) {s : ℕ} (K : ℕ)
    (u : Fin s → M) : DistDiagram s K :=
  fun i j ↦
    if h : G.edist (u i) (u j) ≤ K then
      some ⟨(G.edist (u i) (u j)).toNat, Nat.lt_succ_of_le (ENat.toNat_le_of_le_natCast h)⟩
    else none

private lemma realize_diagFormula_diagramOf {M : Type*} (G : SimpleGraph M) {s : ℕ} (K : ℕ)
    (u : Fin s → M) :
    @BoundedFormula.Realize distLang M (distStructure G) (Fin s) 0
      (diagFormula (diagramOf G K u)) u default := by
  let _ : distLang.Structure M := distStructure G
  simp only [diagFormula, BoundedFormula.realize_iInf]
  rintro ⟨i, j⟩
  dsimp only [diagramOf]
  split_ifs with h
  · rw [diagLiteral, realize_distAtomBoundedFormula_eq_relMap, relMap_distStructure]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inl]
    exact (ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top K) h)).symm
  · simp only [diagLiteral, BoundedFormula.realize_iInf, BoundedFormula.realize_not,
      realize_distAtomBoundedFormula_eq_relMap, relMap_distStructure, Matrix.cons_val_zero,
      Matrix.cons_val_one, Term.realize_var, Sum.elim_inl]
    intro d hd
    exact h (hd ▸ Nat.cast_le.mpr (Nat.lt_succ_iff.mp d.2))

private lemma lt_edist_iff_forall_le_ne {A : Type*} (GA : SimpleGraph A) (K : ℕ) (x y : A) :
    (K : ℕ∞) < GA.edist x y ↔ ∀ k ≤ K, GA.edist x y ≠ k := by
  constructor
  · intro hlt k hk heq
    exact absurd (heq ▸ Nat.cast_le.mpr hk) (not_le_of_gt hlt)
  · intro hall
    by_contra hle
    push Not at hle
    have hne : GA.edist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top K) hle
    exact hall (GA.edist x y).toNat (ENat.toNat_le_of_le_natCast hle)
      (ENat.natCast_toNat hne).symm

private lemma edist_agree_of_realize_diagFormula {M : Type*} {N : Type*} (G : SimpleGraph M)
    (H : SimpleGraph N) {s K : ℕ} {δ : DistDiagram s K} {u : Fin s → M} {u' : Fin s → N}
    (hM : @BoundedFormula.Realize distLang M (distStructure G) (Fin s) 0
      (diagFormula δ) u default)
    (hN : @BoundedFormula.Realize distLang N (distStructure H) (Fin s) 0
      (diagFormula δ) u' default) :
    (∀ i j : Fin s, ∀ k ≤ K, G.edist (u i) (u j) = k ↔ H.edist (u' i) (u' j) = k) ∧
      (∀ i j : Fin s, u i = u j ↔ u' i = u' j) ∧
      (∀ i j : Fin s, (K : ℕ∞) < G.edist (u i) (u j) ↔ (K : ℕ∞) < H.edist (u' i) (u' j)) := by
  let _ : distLang.Structure M := distStructure G
  let _ : distLang.Structure N := distStructure H
  simp only [diagFormula, BoundedFormula.realize_iInf] at hM hN
  have hk_iff : ∀ i j : Fin s, ∀ k ≤ K,
      G.edist (u i) (u j) = k ↔ H.edist (u' i) (u' j) = k := by
    intro i j k hk
    have hMi := hM (i, j)
    have hNi := hN (i, j)
    cases hδ : δ i j with
    | some d =>
      rw [hδ] at hMi hNi
      simp only [diagLiteral, realize_distAtomBoundedFormula_eq_relMap, relMap_distStructure,
        Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inl] at hMi hNi
      rw [hMi, hNi]
    | none =>
      rw [hδ] at hMi hNi
      simp only [diagLiteral, BoundedFormula.realize_iInf, BoundedFormula.realize_not,
        realize_distAtomBoundedFormula_eq_relMap, relMap_distStructure, Matrix.cons_val_zero,
        Matrix.cons_val_one, Term.realize_var, Sum.elim_inl] at hMi hNi
      exact iff_of_false (hMi ⟨k, Nat.lt_succ_of_le hk⟩) (hNi ⟨k, Nat.lt_succ_of_le hk⟩)
  refine ⟨hk_iff, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have h0 := hk_iff i j 0 (Nat.zero_le K)
    simpa [SimpleGraph.edist_eq_zero_iff] using h0
  · rw [lt_edist_iff_forall_le_ne G K, lt_edist_iff_forall_le_ne H K]
    exact forall₂_congr fun k hk ↦ not_congr (hk_iff i j k hk)

private lemma edist_to_path_point_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a₁ a₂ c y : V} {d₁₂ r₁ d₁ d₂ : ℕ} (hd₁₂ : G.edist a₁ a₂ = d₁₂)
    (hc : c ∈ pathSet G a₁ a₂) (hr₁ : G.edist a₁ c = r₁)
    (hd₁ : G.edist y a₁ = d₁) (hd₂ : G.edist y a₂ = d₂) :
    let m := (d₁ + d₂ - d₁₂) / 2
    let s := d₁ - m
    G.edist y c = (m + if s ≤ r₁ then r₁ - s else s - r₁ : ℕ) := by
  intro m s
  obtain ⟨hd_le, hk₁, hk₂, ⟨m₀, hm₀⟩, _⟩ :=
    edistToSet_pathSet_eq_of_edist_pair hG hd₁₂ hd₁ hd₂
  have hm_eq : 2 * m = d₁ + d₂ - d₁₂ := by dsimp only [m]; omega
  obtain ⟨e, ⟨he_p, ha₁e, _, hiff⟩, _⟩ :=
    exists_center_in_pathSet_of_bounds hG hd₁₂ hk₁ hk₂ hd_le ⟨m₀, hm₀⟩
  have hye_pair := (hiff y).mp ⟨hd₁, hd₂⟩
  have hye : G.edist y e = m := by simpa [m] using hye_pair.1
  have hadd := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_pathSet hG a₁ a₂)
    he_p (hye ▸ ENat.natCast_lt_top m) hye_pair.2 c hc
  have r₁_le : r₁ ≤ d₁₂ := by
    have hsp := (pathSet_split_of_mem hG hc).1
    rw [hd₁₂, hr₁] at hsp
    have hca₂ : G.edist c a₂ < ⊤ :=
      lt_of_le_of_lt le_add_self (hsp.symm ▸ ENat.natCast_lt_top d₁₂)
    rw [← ENat.natCast_toNat hca₂.ne, ← Nat.cast_add, Nat.cast_inj] at hsp
    omega
  have s_le : s ≤ d₁₂ := by dsimp only [m, s]; omega
  have hec : G.edist e c = (if s ≤ r₁ then r₁ - s else s - r₁ : ℕ) := by
    by_cases hsr : s ≤ r₁
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsr h]
      obtain ⟨⟨e', ⟨he'_p, ha₁e'⟩, _⟩, he'c⟩ := existsUnique_mem_pathSet_edist hG hr₁ hsr
      have he'_in : e' ∈ pathSet G a₁ a₂ := (pathSet_split_of_mem hG hc).2.1 ▸ Or.inl he'_p
      have he'_eq : e' = e :=
        (existsUnique_mem_pathSet_edist hG hd₁₂ s_le).1.unique ⟨he'_in, ha₁e'⟩ ⟨he_p, ha₁e⟩
      exact he'_eq ▸ he'c e' he'_p ha₁e'
    · have hrs : r₁ ≤ s := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsr]
      obtain ⟨⟨c', ⟨hc'_p, ha₁c'⟩, _⟩, hc'e⟩ :=
        existsUnique_mem_pathSet_edist hG (by simpa [m, s] using ha₁e) hrs
      have hc'_in : c' ∈ pathSet G a₁ a₂ := (pathSet_split_of_mem hG he_p).2.1 ▸ Or.inl hc'_p
      have hc'_eq : c' = c :=
        (existsUnique_mem_pathSet_edist hG hd₁₂ r₁_le).1.unique ⟨hc'_in, ha₁c'⟩ ⟨hc, hr₁⟩
      rw [SimpleGraph.edist_comm]
      exact hc'_eq ▸ hc'e c' hc'_p ha₁c'
  rw [hadd, hye, hec, Nat.cast_add]

private lemma edist_lt_top_of_mem_convClosure_of_all_lt_top {V : Type*} {G : SimpleGraph V}
    {A : Set V} {c : V} (hc : c ∈ convClosure G A)
    (hfin : ∀ a ∈ A, ∀ b ∈ A, G.edist a b < ⊤) {x : V} (hx : x ∈ convClosure G A) :
    G.edist c x < ⊤ := by
  have edist_conv_left : ∀ {z : V}, z ∈ convClosure G A → ∃ a ∈ A, G.edist z a < ⊤ := by
    intro z hz
    obtain ⟨a₁, ha₁, _, _, hza⟩ := mem_convClosure_iff.mp hz
    obtain ⟨p, _, hpz⟩ := mem_pathSet_iff.mp hza
    obtain ⟨q, _, rfl⟩ := p.mem_support_iff_exists_append.mp hpz
    exact ⟨a₁, ha₁, lt_of_le_of_lt (by rw [SimpleGraph.edist_comm]; exact q.edist_le)
      (ENat.natCast_lt_top q.length)⟩
  obtain ⟨a, ha, hca⟩ := edist_conv_left hc
  obtain ⟨b, hb, hxb⟩ := edist_conv_left hx
  exact lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hca,
    lt_of_le_of_lt G.edist_triangle (ENat.add_lt_top.mpr ⟨hfin a ha b hb,
      by rwa [SimpleGraph.edist_comm]⟩)⟩)

private lemma dist_literal_realize_iff_of_agree {M N : Type*} (G : SimpleGraph M)
    (H : SimpleGraph N) {s : ℕ} {l : List (distLang.BoundedFormula (Fin s) 1)}
    (hl : ∀ δ ∈ l, δ.IsLiteral) {u : Fin s → M} {u' : Fin s → N} {x : M} {x' : N}
    (hUU : ∀ i j : Fin s, ∀ k ≤ distListMaxK l,
      G.edist (u i) (u j) = k ↔ H.edist (u' i) (u' j) = k)
    (hUX : ∀ i : Fin s, ∀ k ≤ distListMaxK l,
      G.edist x (u i) = k ↔ H.edist x' (u' i) = k)
    {δ : distLang.BoundedFormula (Fin s) 1} (hδ : δ ∈ l) :
    @BoundedFormula.Realize distLang M (distStructure G) (Fin s) 1 δ u ![x] →
      @BoundedFormula.Realize distLang N (distStructure H) (Fin s) 1 δ u' ![x'] := by
  let _ : distLang.Structure M := distStructure G
  let _ : distLang.Structure N := distStructure H
  have hmax : distLitMaxK δ ≤ distListMaxK l := le_distListMaxK_of_mem hδ
  have hpair : ∀ (t₁ t₂ : distLang.Term (Fin s ⊕ Fin 1)) (k : ℕ), k ≤ distListMaxK l →
      (G.edist (t₁.realize (Sum.elim u ![x])) (t₂.realize (Sum.elim u ![x])) = k ↔
        H.edist (t₁.realize (Sum.elim u' ![x'])) (t₂.realize (Sum.elim u' ![x'])) = k) := by
    intro t₁ t₂ k hk
    cases t₁ with
    | func f _ => exact Empty.elim f
    | var z₁ =>
      cases t₂ with
      | func f _ => exact Empty.elim f
      | var z₂ =>
        rcases z₁ with i₁ | j₁ <;> rcases z₂ with i₂ | j₂
        · simpa using hUU i₁ i₂ k hk
        · simp only [Fin.eq_zero j₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
            Matrix.cons_val_zero]
          rw [@SimpleGraph.edist_comm _ G, @SimpleGraph.edist_comm _ H]
          exact hUX i₁ k hk
        · simp only [Fin.eq_zero j₁, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
            Matrix.cons_val_zero]
          exact hUX i₂ k hk
        · simp only [Fin.eq_zero j₁, Fin.eq_zero j₂, Term.realize_var, Sum.elim_inr,
            Matrix.cons_val_zero, SimpleGraph.edist_self]
  have hAt : ∀ (ψ : distLang.BoundedFormula (Fin s) 1), ψ.IsAtomic →
      distLitMaxK ψ ≤ distListMaxK l →
      (ψ.Realize u ![x] ↔ ψ.Realize u' ![x']) := by
    intro ψ hψ hψm
    cases hψ with
    | equal t₁ t₂ =>
      simp only [BoundedFormula.realize_bdEqual]
      have h0 := hpair t₁ t₂ 0 (Nat.zero_le _)
      simpa [SimpleGraph.edist_eq_zero_iff] using h0
    | @rel n R ts =>
      cases R with
      | dist k =>
        change (Relations.boundedFormula (distRelSym k) ts).Realize u ![x] ↔
          (Relations.boundedFormula (distRelSym k) ts).Realize u' ![x']
        simp only [BoundedFormula.realize_rel, relMap_distStructure]
        exact hpair (ts 0) (ts 1) k (le_trans (by rfl) hψm)
  rcases (BoundedFormula.isLiteral_iff δ).mp (hl δ hδ) with hA | ⟨ψ, hψ, rfl⟩
  · exact (hAt δ hA hmax).mp
  · simp only [BoundedFormula.realize_not]
    refine mt (hAt ψ hψ ?_).mpr
    cases hψ with
    | equal t₁ t₂ => exact Nat.zero_le _
    | @rel n R ts =>
      cases R with
      | dist k => exact hmax

private lemma pathSet_subset_union_of_edist_lt_top' {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {u c v : V} (huc : G.edist u c < ⊤) (hcv : G.edist c v < ⊤) :
    pathSet G u v ⊆ pathSet G u c ∪ pathSet G c v := by
  classical
  obtain ⟨p₁, hp₁, _⟩ := existsUnique_isPath_of_edist_lt_top hG huc
  obtain ⟨p₂, hp₂, _⟩ := existsUnique_isPath_of_edist_lt_top hG hcv
  rw [pathSet_eq_support_of_isPath hG (p₁.append p₂).bypass_isPath,
    pathSet_eq_support_of_isPath hG hp₁, pathSet_eq_support_of_isPath hG hp₂]
  exact fun x hx ↦ (p₁.mem_support_append_iff p₂).mp
    ((p₁.append p₂).support_bypass_subset_support hx)

private lemma exists_mem_pathSet_to_range_of_mem_convClosure {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {κ : Type*} {u : κ → V}
    (hfin : ∀ i j : κ, G.edist (u i) (u j) < ⊤) {c e : V}
    (hc : c ∈ convClosure G (Set.range u)) (he : e ∈ convClosure G (Set.range u)) :
    ∃ i : κ, e ∈ pathSet G c (u i) := by
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, hij⟩ := mem_convClosure_iff.mp he
  have hlt_a : ∀ a : κ, G.edist c (u a) < ⊤ := fun a ↦
    edist_lt_top_of_mem_convClosure_of_all_lt_top hc
      (by rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact hfin p q)
      (subset_convClosure G _ ⟨a, rfl⟩)
  rcases pathSet_subset_union_of_edist_lt_top' hG (by rw [SimpleGraph.edist_comm]; exact hlt_a i)
      (hlt_a j) hij with hi | hj
  · exact ⟨i, by rwa [pathSet_comm] at hi⟩
  · exact ⟨j, hj⟩

private lemma first_step_unique_in_pathSet' {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {c y w₁ w₂ : V} (ha₁ : G.Adj c w₁) (ha₂ : G.Adj c w₂)
    (hw₁ : w₁ ∈ pathSet G c y) (hw₂ : w₂ ∈ pathSet G c y) : w₁ = w₂ := by
  have hy : G.edist c y < ⊤ := edist_lt_top_of_mem_pathSet hw₁
  have h1 : 1 ≤ G.dist c y := Nat.cast_le.mp (by
    obtain ⟨p, hp, _⟩ := existsUnique_isPath_of_edist_lt_top hG hy
    have hcy : G.edist c y = G.dist c y := by
      rw [p.reachable.coe_dist_eq_edist]
    rw [← hcy, Nat.cast_one, ← edist_eq_one_iff_adj.mpr ha₁]
    exact le_self_add.trans (pathSet_split_of_mem hG hw₁).1.le)
  obtain ⟨p, hp, _⟩ := existsUnique_isPath_of_edist_lt_top hG hy
  have hcy : G.edist c y = G.dist c y := p.reachable.coe_dist_eq_edist.symm
  exact (existsUnique_mem_pathSet_edist hG hcy h1).1.unique
    ⟨hw₁, edist_eq_one_iff_adj.mpr ha₁⟩ ⟨hw₂, edist_eq_one_iff_adj.mpr ha₂⟩

private lemma exists_injective_convNeighbor_map {M N : Type*} {G : SimpleGraph M}
    {H : SimpleGraph N} (hG : G.IsAcyclic) (hH : H.IsAcyclic)
    {κ : Type*} (u : κ → M) (u' : κ → N)
    (hfin : ∀ i j : κ, G.edist (u i) (u j) = H.edist (u' i) (u' j) ∧
      H.edist (u' i) (u' j) < ⊤)
    {c : M} {c' : N} (hc : c ∈ convClosure G (Set.range u))
    (hc' : c' ∈ convClosure H (Set.range u'))
    (hcd : ∀ i : κ, G.edist (u i) c = H.edist (u' i) c') :
    ∃ f : ↥(G.neighborSet c ∩ convClosure G (Set.range u)) →
        ↥(H.neighborSet c' ∩ convClosure H (Set.range u')),
      Function.Injective f := by
  classical
  have hfinG : ∀ i j : κ, G.edist (u i) (u j) < ⊤ := fun i j ↦ (hfin i j).1 ▸ (hfin i j).2
  have hex : ∀ e ∈ G.neighborSet c ∩ convClosure G (Set.range u),
      ∃ i : κ, e ∈ pathSet G c (u i) := fun e he ↦
    exists_mem_pathSet_to_range_of_mem_convClosure hG hfinG hc he.2
  have hstep : ∀ (e : ↥(G.neighborSet c ∩ convClosure G (Set.range u))),
      let i := Classical.choose (hex e.1 e.2)
      ∃ e' : N, H.Adj c' e' ∧ e' ∈ pathSet H c' (u' i) ∧
        e' ∈ convClosure H (Set.range u') := by
    intro ⟨e, heN, heC⟩
    let i := Classical.choose (hex e ⟨heN, heC⟩)
    have hei : e ∈ pathSet G c (u i) := Classical.choose_spec (hex e ⟨heN, heC⟩)
    have hcu_lt : G.edist c (u i) < ⊤ := edist_lt_top_of_mem_convClosure_of_all_lt_top hc
      (by rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact hfinG p q) (subset_convClosure G _ ⟨i, rfl⟩)
    obtain ⟨pG, hpG, _⟩ := existsUnique_isPath_of_edist_lt_top hG hcu_lt
    have hcu_eq : G.edist c (u i) = G.dist c (u i) := pG.reachable.coe_dist_eq_edist.symm
    have h1_G : (1 : ℕ∞) ≤ G.edist c (u i) := by
      have hsp := (pathSet_split_of_mem hG hei).1
      rw [edist_eq_one_iff_adj.mpr heN] at hsp
      exact hsp ▸ le_self_add
    have hcu'_eq : H.edist c' (u' i) = G.dist c (u i) := by
      rw [@SimpleGraph.edist_comm _ H, ← hcd i, @SimpleGraph.edist_comm _ G, hcu_eq]
    have h1_dist : 1 ≤ G.dist c (u i) := Nat.cast_le.mp (hcu_eq ▸ h1_G)
    obtain ⟨e', ⟨he'_p, hc'e'⟩, _⟩ := (existsUnique_mem_pathSet_edist hH hcu'_eq h1_dist).1
    refine ⟨e', edist_eq_one_iff_adj.mp hc'e', he'_p, ?_⟩
    exact (convClosure_idem hH _ ▸ mem_convClosure_iff.mpr
      ⟨c', hc', u' i, subset_convClosure H _ ⟨i, rfl⟩, he'_p⟩)
  let f : ↥(G.neighborSet c ∩ convClosure G (Set.range u)) →
      ↥(H.neighborSet c' ∩ convClosure H (Set.range u')) := fun e ↦
    ⟨Classical.choose (hstep e),
      (Classical.choose_spec (hstep e)).1,
      (Classical.choose_spec (hstep e)).2.2⟩
  refine ⟨f, fun e₁ e₂ hfeq ↦ ?_⟩
  by_contra hne
  have hval_ne : e₁.1 ≠ e₂.1 := fun h ↦ hne (Subtype.ext h)
  let i₁ := Classical.choose (hex e₁.1 e₁.2)
  let i₂ := Classical.choose (hex e₂.1 e₂.2)
  have hi₁ : e₁.1 ∈ pathSet G c (u i₁) := Classical.choose_spec (hex e₁.1 e₁.2)
  have hi₂ : e₂.1 ∈ pathSet G c (u i₂) := Classical.choose_spec (hex e₂.1 e₂.2)
  have hc_u1_lt : G.edist (u i₁) c < ⊤ := by
    rw [@SimpleGraph.edist_comm _ G]
    exact edist_lt_top_of_mem_convClosure_of_all_lt_top hc
      (by rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact hfinG p q) (subset_convClosure G _ ⟨i₁, rfl⟩)
  have hc_u2_lt : G.edist c (u i₂) < ⊤ :=
    edist_lt_top_of_mem_convClosure_of_all_lt_top hc
      (by rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact hfinG p q) (subset_convClosure G _ ⟨i₂, rfl⟩)
  have hinterG : pathSet G (u i₁) c ∩ pathSet G c (u i₂) ⊆ {c} := by
    intro z ⟨hz₁, hz₂⟩
    rw [Set.mem_singleton_iff]
    by_contra hzc
    rw [pathSet_comm] at hz₁
    have hcz : G.edist c z < ⊤ :=
      (ENat.add_lt_top.mp ((pathSet_split_of_mem hG hz₂).1.symm ▸ hc_u2_lt)).1
    obtain ⟨pz, hpz, _⟩ := existsUnique_isPath_of_edist_lt_top hG hcz
    have hcz_eq : G.edist c z = G.dist c z := pz.reachable.coe_dist_eq_edist.symm
    have h1z : 1 ≤ G.dist c z := Nat.pos_of_ne_zero fun h0 ↦ hzc <|
      (edist_eq_zero_iff.mp (hcz_eq.trans (by rw [h0]; rfl))).symm
    obtain ⟨w, ⟨hw_cz, hcw⟩, _⟩ := (existsUnique_mem_pathSet_edist hG hcz_eq h1z).1
    have hcw_adj : G.Adj c w := edist_eq_one_iff_adj.mp hcw
    exact hval_ne ((first_step_unique_in_pathSet' hG e₁.2.1 hcw_adj hi₁
      ((pathSet_split_of_mem hG hz₁).2.1 ▸ Or.inl hw_cz)).trans
      (first_step_unique_in_pathSet' hG hcw_adj e₂.2.1
        ((pathSet_split_of_mem hG hz₂).2.1 ▸ Or.inl hw_cz) hi₂))
  have haddG := (edist_eq_add_and_pathSet_eq_union_of_inter_subset hG hc_u1_lt hc_u2_lt hinterG).1
  have haddH : H.edist (u' i₁) (u' i₂) = H.edist (u' i₁) c' + H.edist c' (u' i₂) := by
    rw [← (hfin i₁ i₂).1, haddG, hcd i₁, @SimpleGraph.edist_comm _ G c,
      @SimpleGraph.edist_comm _ H c', hcd i₂]
  have hc'_p : c' ∈ pathSet H (u' i₁) (u' i₂) :=
    (mem_pathSet_iff_edist_add_eq hH (hfin i₁ i₂).2).mpr haddH.symm
  have hinterH := (pathSet_split_of_mem hH hc'_p).2.2
  have hfe1 := (Classical.choose_spec (hstep e₁))
  have hfe2 := (Classical.choose_spec (hstep e₂))
  have heq_val : (f e₁).1 = (f e₂).1 := congrArg Subtype.val hfeq
  have hmem1 : (f e₁).1 ∈ pathSet H (u' i₁) c' := by
    rw [pathSet_comm]; exact hfe1.2.1
  have hmem2 : (f e₁).1 ∈ pathSet H c' (u' i₂) := heq_val ▸ hfe2.2.1
  have hfc : (f e₁).1 = c' := Set.mem_singleton_iff.mp (hinterH ▸ ⟨hmem1, hmem2⟩)
  exact H.ne_of_adj hfe1.1 hfc.symm

private lemma nonempty_avoidBranchSphere_of_adj_notMem {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {S : Set V} (hS : convClosure G S = S) {c w : V} (hc : c ∈ S)
    (hadj : G.Adj c w) (hw : w ∉ S) :
    ∀ m : ℕ, (m = 0 ∨ ∀ v : V, (G.neighborSet v).Finite ∧ 2 ≤ (G.neighborSet v).ncard) →
      (G.avoidBranchSphere c (m + 1) S).Nonempty
  | 0, _ => by
    refine ⟨w, (mem_avoidBranchSphere_iff_of_isAcyclic hG).mpr
      ⟨hadj.toWalk, hadj.isPath_toWalk, hadj.length_toWalk, fun v hv hvS ↦ ?_⟩⟩
    simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    exact hv.elim id (fun hvw ↦ False.elim (hw (hvw ▸ hvS)))
  | m + 1, hcond => by
    have hdeg2 : ∀ v : V, (G.neighborSet v).Finite ∧ 2 ≤ (G.neighborSet v).ncard :=
      hcond.resolve_left (by omega)
    have hex_prev : ∀ (k : ℕ), ∃ (b : V) (p : G.Walk c b),
        p.IsPath ∧ p.length = k + 1 ∧ ¬ p.Nil ∧ p.snd = w ∧ ∀ v ∈ p.support, v ∈ S → v = c := by
      intro k
      induction k with
      | zero =>
        refine ⟨w, hadj.toWalk, hadj.isPath_toWalk, hadj.length_toWalk,
          Walk.not_nil_cons, rfl, fun v hv hvS ↦ ?_⟩
        simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hv
        exact hv.elim id (fun hvw ↦ False.elim (hw (hvw ▸ hvS)))
      | succ k ih =>
        obtain ⟨b, p, hp, hlen, hnp, hsnd, hpS⟩ := ih
        obtain ⟨hfin, hcard⟩ := hdeg2 b
        have hpos : 0 < (G.neighborSet b \ {p.penultimate}).ncard := by
          by_cases hm : p.penultimate ∈ G.neighborSet b
          · have := Set.ncard_sdiff_singleton_add_one hm hfin; omega
          · rw [Set.sdiff_singleton_eq_self hm]; omega
        obtain ⟨b', hb'_mem, hb'_ne⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
        have hb'_adj : G.Adj b b' := hb'_mem
        have hp_cat : (p.concat hb'_adj).IsPath := by
          refine hp.concat (fun hmem ↦ ?_) hb'_adj
          obtain ⟨q, r, _, hr, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hmem
          have hr_ne : ¬ r.Nil := fun hnil ↦ by cases hnil; exact hb'_adj.ne rfl
          have hpen : p.penultimate = r.penultimate := by
            have hpen_app : ∀ {u x y : V} (q₀ : G.Walk u x) {r₀ : G.Walk x y},
                ¬ r₀.Nil → (q₀.append r₀).penultimate = r₀.penultimate := by
              intro u x y q₀ r₀ hr₀
              induction q₀ with
              | nil => rfl
              | cons _ q₀' ihq =>
                have hqne : ¬ (q₀'.append r₀).Nil := fun hnil ↦ by
                  cases q₀' with | nil => exact hr₀ hnil | cons _ _ => exact Walk.not_nil_cons hnil
                rw [Walk.cons_append, Walk.penultimate_cons_of_not_nil _ _ hqne, ihq hr₀]
            rw [hp_eq, hpen_app q hr_ne]
          exact hG (Walk.cons hb'_adj r) ((Walk.cons_isCycle_iff r hb'_adj).mpr
            ⟨hr, fun he ↦ Set.notMem_singleton_iff.mp hb'_ne
              ((hr.eq_penultimate_of_mem_edges he).trans hpen.symm)⟩)
        have hsnd_cat : (p.concat hb'_adj).snd = w := by
          cases p with | nil => exact absurd .nil hnp | cons _ _ => simpa [Walk.snd] using hsnd
        refine ⟨b', p.concat hb'_adj, hp_cat, by rw [Walk.length_concat, hlen],
          Walk.not_nil_iff_lt_length.mpr (by rw [Walk.length_concat]; omega), hsnd_cat,
          fun v hv hvS ↦ ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with hvp | hvb
        · exact hpS v hvp hvS
        · have hb'S : b' ∈ S := hvb ▸ hvS
          have hsub : pathSet G c b' ⊆ S := fun z hz ↦
            hS ▸ mem_convClosure_iff.mpr ⟨c, hc, b', hb'S, hz⟩
          have hw_mem : w ∈ pathSet G c b' := by
            refine mem_pathSet_iff.mpr ⟨p.concat hb'_adj, hp_cat, ?_⟩
            rw [← hsnd_cat]
            exact (p.concat hb'_adj).getVert_mem_support 1
          exact False.elim (hw (hsub hw_mem))
    obtain ⟨b, p, hp, hlen, _, _, hpS⟩ := hex_prev (m + 1)
    exact ⟨b, (mem_avoidBranchSphere_iff_of_isAcyclic hG).mpr ⟨p, hp, hlen, hpS⟩⟩

private lemma two_le_deg_of_mem_avoidBranchSphere_two_le {V : Type*} {G : SimpleGraph V}
    (hG : G.IsAcyclic) {r : ℕ}
    (hreg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = r)
    {c b : V} {ℓ : ℕ} {S : Set V} (hℓ : 2 ≤ ℓ) (hb : b ∈ G.avoidBranchSphere c ℓ S) : 2 ≤ r := by
  obtain ⟨p, hp, hlen, _⟩ := (mem_avoidBranchSphere_iff_of_isAcyclic hG).mp hb
  cases p with
  | nil => simp at hlen; omega
  | @cons _ w _ hcw q =>
    cases q with
    | nil => simp at hlen; omega
    | @cons _ z _ hwz q' =>
      have hc_ne_z : c ≠ z := by
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact fun hcz ↦ hnd.1 (Or.inr (hcz ▸ q'.start_mem_support))
      have hsub : {c, z} ⊆ G.neighborSet w := by
        rintro v (rfl | rfl)
        · exact hcw.symm
        · exact hwz
      have h2 : ({c, z} : Set V).ncard = 2 := Set.ncard_pair hc_ne_z
      have hle := Set.ncard_le_ncard hsub (hreg w).1
      rw [h2, (hreg w).2] at hle
      exact hle

private lemma qe_branch_witness {M N : Type*} [Nonempty M]
    (G : SimpleGraph M) (H : SimpleGraph N) (hG : G.IsAcyclic) (hH : H.IsAcyclic)
    (hGH : (∀ v : M, (G.neighborSet v).Infinite) ∨
      (Infinite M ∧ ∃ r : ℕ,
        (∀ v : M, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard = r) ∧
        (∀ w : N, (H.neighborSet w).Finite ∧ (H.neighborSet w).ncard = r)))
    {s : ℕ} {l : List (distLang.BoundedFormula (Fin s) 1)}
    (hl : ∀ δ ∈ l, δ.IsLiteral) {u : Fin s → M} {u' : Fin s → N}
    (hdiag : (∀ i j : Fin s, ∀ k ≤ 4 * distListMaxK l,
        G.edist (u i) (u j) = k ↔ H.edist (u' i) (u' j) = k) ∧
      (∀ i j : Fin s, u i = u j ↔ u' i = u' j) ∧
      (∀ i j : Fin s, ((4 * distListMaxK l : ℕ) : ℕ∞) < G.edist (u i) (u j) ↔
        ((4 * distListMaxK l : ℕ) : ℕ∞) < H.edist (u' i) (u' j)))
    {x' : N}
    (hx' : @BoundedFormula.Realize distLang N (distStructure H) (Fin s) 1
      (BoundedFormula.listInf l) u' ![x']) :
    ∃ x : M, @BoundedFormula.Realize distLang M (distStructure G) (Fin s) 1
      (BoundedFormula.listInf l) u ![x] := by
  classical
  let K₀ := distListMaxK l
  have hK₀ : K₀ = distListMaxK l := rfl
  have hmatch : ∃ x : M, ∀ i : Fin s, ∀ k ≤ K₀,
      G.edist x (u i) = k ↔ H.edist x' (u' i) = k := by
    by_cases hfar : ∀ i : Fin s, (K₀ : ℕ∞) < H.edist x' (u' i)
    · have hex_far : ∃ x : M, ∀ i : Fin s, (K₀ : ℕ∞) < G.edist x (u i) := by
        rcases hGH with hinf | ⟨hInfM, _, hregM, _⟩
        · by_cases hs : s = 0
          · subst hs
            exact ⟨Classical.arbitrary M, fun i ↦ Fin.elim0 i⟩
          · let i₀ : Fin s := ⟨0, Nat.pos_of_ne_zero hs⟩
            let S : Set M := convClosure G (Set.range u) ∩ {v : M | G.edist v (u i₀) < ⊤}
            have hS_fin : S.Finite :=
              (finite_convClosure hG (Set.finite_range u)).inter_of_left _
            obtain ⟨x, hx⟩ := nonempty_avoidBranchSphere_of_infinite_neighborSet hG hinf hS_fin
              (u i₀) (K₀ + 1)
            refine ⟨x, fun i ↦ ?_⟩
            by_cases hconn : G.edist (u i) (u i₀) < ⊤
            · have hS_path : ∀ a ∈ S,
                  ∃ q : G.Walk a (u i₀), q.IsPath ∧ ∀ v ∈ q.support, v ∈ S := by
                intro a ⟨ha_conv, ha_lt⟩
                obtain ⟨q, hq, _⟩ := existsUnique_isPath_of_edist_lt_top hG ha_lt
                refine ⟨q, hq, fun v hv ↦ ⟨?_, ?_⟩⟩
                · rw [← convClosure_idem hG (Set.range u)]
                  refine mem_convClosure_iff.mpr
                    ⟨a, ha_conv, u i₀, subset_convClosure G _ ⟨i₀, rfl⟩, ?_⟩
                  rw [pathSet_eq_support_of_isPath hG hq]; exact hv
                · obtain ⟨_, q₃, rfl⟩ := q.mem_support_iff_exists_append.mp hv
                  exact lt_of_le_of_lt q₃.edist_le (ENat.natCast_lt_top _)
              have hev := edist_eq_edist_add_of_mem_avoidBranchSphere_of_isAcyclic hG hS_path hx
                (u i) ⟨subset_convClosure G _ ⟨i, rfl⟩, hconn⟩
              rw [@SimpleGraph.edist_comm _ G x (u i), hev]
              exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self K₀) le_add_self
            · have hx_ui₀ : G.edist x (u i₀) = ((K₀ + 1 : ℕ) : ℕ∞) :=
                ((edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG (A := S)
                  ⟨subset_convClosure G _ ⟨i₀, rfl⟩, by simp⟩ (K₀ + 1)).mpr hx).1
              have hxi_top : G.edist x (u i) = ⊤ := by
                by_contra hne
                have hlt : G.edist (u i) (u i₀) < ⊤ :=
                  lt_of_le_of_lt
                    (by rw [@SimpleGraph.edist_comm _ G x (u i)]; exact G.edist_triangle)
                    (ENat.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne,
                      hx_ui₀ ▸ ENat.natCast_lt_top _⟩)
                exact hconn hlt
              rw [hxi_top]; exact ENat.natCast_lt_top K₀
        · let _ : G.LocallyFinite := fun v ↦ (hregM v).1.fintype
          have hfin_union : (⋃ i : Fin s, G.metricBall (u i) K₀).Finite :=
            Set.finite_iUnion fun i ↦ G.finite_metricBall (u i) K₀
          obtain ⟨x, _, hx_not⟩ := (Set.infinite_univ.sdiff hfin_union).nonempty
          refine ⟨x, fun i ↦ ?_⟩
          by_contra hle
          push Not at hle
          exact hx_not (Set.mem_iUnion.mpr ⟨i, G.mem_metricBall_iff.mpr
            (by rwa [@SimpleGraph.edist_comm _ G])⟩)
      obtain ⟨x, hx⟩ := hex_far
      refine ⟨x, fun i k hk ↦ ?_⟩
      exact iff_of_false
        (fun heq ↦ absurd (heq ▸ Nat.cast_le.mpr hk) (not_le_of_gt (hx i)))
        (fun heq ↦ absurd (heq ▸ Nat.cast_le.mpr hk) (not_le_of_gt (hfar i)))
    · push Not at hfar
      obtain ⟨i₀, hi₀⟩ := hfar
      let A₀ : Finset (Fin s) :=
        Finset.univ.filter fun j ↦ H.edist (u' i₀) (u' j) ≤ ((2 * K₀ : ℕ) : ℕ∞)
      have hi₀_mem : i₀ ∈ A₀ := by simp [A₀]
      let κ := ↥A₀
      let u₀ : κ → M := fun j ↦ u j.1
      let u₀' : κ → N := fun j ↦ u' j.1
      have hd'_le : ∀ j₁ j₂ : κ, H.edist (u₀' j₁) (u₀' j₂) ≤ ((4 * K₀ : ℕ) : ℕ∞) := by
        intro j₁ j₂
        have h1 : H.edist (u₀' j₁) (u' i₀) ≤ ((2 * K₀ : ℕ) : ℕ∞) := by
          rw [@SimpleGraph.edist_comm _ H]
          exact (Finset.mem_filter.mp j₁.2).2
        have h2 : H.edist (u' i₀) (u₀' j₂) ≤ ((2 * K₀ : ℕ) : ℕ∞) :=
          (Finset.mem_filter.mp j₂.2).2
        refine H.edist_triangle.trans ((add_le_add h1 h2).trans ?_)
        exact_mod_cast (by omega : 2 * K₀ + 2 * K₀ ≤ 4 * K₀)
      have hfin : ∀ j₁ j₂ : κ,
          G.edist (u₀ j₁) (u₀ j₂) = H.edist (u₀' j₁) (u₀' j₂) ∧
            H.edist (u₀' j₁) (u₀' j₂) < ⊤ := by
        intro j₁ j₂
        have hlt : H.edist (u₀' j₁) (u₀' j₂) < ⊤ :=
          lt_of_le_of_lt (hd'_le j₁ j₂) (ENat.natCast_lt_top _)
        let d := H.dist (u₀' j₁) (u₀' j₂)
        obtain ⟨w, _⟩ := exists_walk_of_edist_ne_top hlt.ne
        have heq_d : H.edist (u₀' j₁) (u₀' j₂) = d := w.reachable.coe_dist_eq_edist.symm
        have hd_le : d ≤ 4 * K₀ := Nat.cast_le.mp (heq_d ▸ hd'_le j₁ j₂)
        exact ⟨((hdiag.1 j₁.1 j₂.1 d hd_le).mpr heq_d).trans heq_d.symm, hlt⟩
      let A := convClosure G (Set.range u₀)
      let A' := convClosure H (Set.range u₀')
      have hx'A'_lt : H.edistToSet x' A' ≤ (K₀ : ℕ∞) :=
        (H.edistToSet_le_of_mem
          (subset_convClosure H (Set.range u₀') ⟨⟨i₀, hi₀_mem⟩, rfl⟩)).trans hi₀
      obtain ⟨c', ⟨hc', hc'_min⟩, _⟩ := existsUnique_edist_eq_edistToSet_of_convClosure_eq hH
        (convClosure_idem hH _) (lt_of_le_of_lt hx'A'_lt (ENat.natCast_lt_top K₀))
      have hx'c'_lt : H.edist x' c' < ⊤ :=
        hc'_min ▸ lt_of_le_of_lt hx'A'_lt (ENat.natCast_lt_top K₀)
      let ℓ := H.dist x' c'
      obtain ⟨wx', _⟩ := exists_walk_of_edist_ne_top hx'c'_lt.ne
      have hx'c' : H.edist x' c' = ℓ := wx'.reachable.coe_dist_eq_edist.symm
      obtain ⟨_, ⟨j₁, rfl⟩, _, ⟨j₂, rfl⟩, hc'_p⟩ := mem_convClosure_iff.mp hc'
      have hj₁₂_lt : H.edist (u₀' j₁) (u₀' j₂) < ⊤ := (hfin j₁ j₂).2
      let d₁₂ := H.dist (u₀' j₁) (u₀' j₂)
      obtain ⟨w₁₂, _⟩ := exists_walk_of_edist_ne_top hj₁₂_lt.ne
      have hd₁₂' : H.edist (u₀' j₁) (u₀' j₂) = d₁₂ := w₁₂.reachable.coe_dist_eq_edist.symm
      have hd₁₂ : G.edist (u₀ j₁) (u₀ j₂) = d₁₂ := (hfin j₁ j₂).1.trans hd₁₂'
      have hj₁c'_lt : H.edist (u₀' j₁) c' < ⊤ :=
        (ENat.add_lt_top.mp ((pathSet_split_of_mem hH hc'_p).1.symm ▸ hj₁₂_lt)).1
      let r₁ := H.dist (u₀' j₁) c'
      obtain ⟨wr₁, _⟩ := exists_walk_of_edist_ne_top hj₁c'_lt.ne
      have hr₁' : H.edist (u₀' j₁) c' = r₁ := wr₁.reachable.coe_dist_eq_edist.symm
      have hr₁_le : r₁ ≤ d₁₂ := Nat.cast_le.mp (by
        rw [← hr₁', ← hd₁₂', ← (pathSet_split_of_mem hH hc'_p).1]
        exact le_self_add)
      obtain ⟨c, ⟨hc_p, hc_r₁⟩, _⟩ := (existsUnique_mem_pathSet_edist hG hd₁₂ hr₁_le).1
      have hc : c ∈ A := mem_convClosure_iff.mpr ⟨u₀ j₁, ⟨j₁, rfl⟩, u₀ j₂, ⟨j₂, rfl⟩, hc_p⟩
      have hcd_eq : ∀ j : κ, G.edist (u₀ j) c = H.edist (u₀' j) c' := by
        intro j
        let d₁ := H.dist (u₀' j) (u₀' j₁)
        let d₂ := H.dist (u₀' j) (u₀' j₂)
        obtain ⟨w₁, _⟩ := exists_walk_of_edist_ne_top (hfin j j₁).2.ne
        obtain ⟨w₂, _⟩ := exists_walk_of_edist_ne_top (hfin j j₂).2.ne
        have hd₁' : H.edist (u₀' j) (u₀' j₁) = d₁ := w₁.reachable.coe_dist_eq_edist.symm
        have hd₂' : H.edist (u₀' j) (u₀' j₂) = d₂ := w₂.reachable.coe_dist_eq_edist.symm
        have hd₁ : G.edist (u₀ j) (u₀ j₁) = d₁ := (hfin j j₁).1.trans hd₁'
        have hd₂ : G.edist (u₀ j) (u₀ j₂) = d₂ := (hfin j j₂).1.trans hd₂'
        rw [edist_to_path_point_eq hG hd₁₂ hc_p hc_r₁ hd₁ hd₂,
          edist_to_path_point_eq hH hd₁₂' hc'_p hr₁' hd₁' hd₂']
      have hex_kappa : ∃ x : M, ∀ j : κ, G.edist x (u₀ j) = H.edist x' (u₀' j) := by
        rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
        · have hx'_eq : x' = c' := edist_eq_zero_iff.mp (hx'c'.trans (by rw [h0]; rfl))
          refine ⟨c, fun j ↦ ?_⟩
          rw [hx'_eq, @SimpleGraph.edist_comm _ G c, @SimpleGraph.edist_comm _ H c', hcd_eq j]
        · obtain ⟨m, hm_eq⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
          have hx'_sph : x' ∈ H.avoidBranchSphere c' ℓ A' :=
            (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hH hc' ℓ).mp
              ⟨hx'c', pathSet_inter_eq_singleton_of_edist_eq_edistToSet hH hc' hc'_min
                (hc'_min ▸ hx'c'_lt)⟩
          have hx_sph : (G.avoidBranchSphere c ℓ A).Nonempty := by
            rcases hGH with hinf | ⟨_, r, hregM, hregN⟩
            · exact nonempty_avoidBranchSphere_of_infinite_neighborSet hG hinf
                (finite_convClosure hG (Set.finite_range u₀)) c ℓ
            · obtain ⟨p', _, hplen', hp'A'⟩ :=
                (mem_avoidBranchSphere_iff_of_isAcyclic hH).mp hx'_sph
              have hnp' : ¬ p'.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
              have hadj' : H.Adj c' p'.snd := p'.adj_snd hnp'
              have hw'_not : p'.snd ∉ A' := fun hm ↦
                hadj'.ne (hp'A' p'.snd (p'.getVert_mem_support 1) hm).symm
              obtain ⟨inj, hinj⟩ :=
                exists_injective_convNeighbor_map hG hH u₀ u₀' hfin hc hc' hcd_eq
              have hfinN : (H.neighborSet c' ∩ A').Finite :=
                (hregN c').1.inter_of_left _
              have hfinM : (G.neighborSet c ∩ A).Finite :=
                (hregM c).1.inter_of_left _
              let _ : Finite ↥(G.neighborSet c ∩ A) := hfinM.to_subtype
              let _ : Finite ↥(H.neighborSet c' ∩ A') := hfinN.to_subtype
              have hcard_inj : (G.neighborSet c ∩ A).ncard ≤ (H.neighborSet c' ∩ A').ncard := by
                rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
                exact Nat.card_le_card_of_injective inj hinj
              have hlt_r : (H.neighborSet c' ∩ A').ncard < r := by
                have hsub : insert p'.snd (H.neighborSet c' ∩ A') ⊆ H.neighborSet c' := by
                  rintro z (rfl | hz)
                  · exact hadj'
                  · exact hz.1
                have hnot : p'.snd ∉ H.neighborSet c' ∩ A' := fun hm ↦ hw'_not hm.2
                have hnc := Set.ncard_le_ncard hsub (hregN c').1
                rw [Set.ncard_insert_of_notMem hnot hfinN, (hregN c').2] at hnc
                omega
              have hpos_diff : 0 < (G.neighborSet c \ A).ncard := by
                have hdisj : Disjoint (G.neighborSet c \ A) (G.neighborSet c ∩ A) :=
                  Set.disjoint_of_subset_right Set.inter_subset_right Set.disjoint_sdiff_left
                have hsum := Set.ncard_union_eq hdisj (hregM c).1.sdiff hfinM
                rw [Set.sdiff_union_inter, (hregM c).2] at hsum
                omega
              obtain ⟨w, hw_mem⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos_diff)
              rw [hm_eq]
              refine nonempty_avoidBranchSphere_of_adj_notMem hG (convClosure_idem hG _) hc
                hw_mem.1 hw_mem.2 m ?_
              by_cases hm0 : m = 0
              · exact Or.inl hm0
              · refine Or.inr fun v ↦ ⟨(hregM v).1, ?_⟩
                rw [(hregM v).2]
                exact two_le_deg_of_mem_avoidBranchSphere_two_le hH hregN (by omega) hx'_sph
          obtain ⟨x, hx_sph'⟩ := hx_sph
          obtain ⟨hxc, hinter⟩ :=
            (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hG hc ℓ).mpr hx_sph'
          obtain ⟨hx'c', hinter'⟩ :=
            (edist_and_pathSet_inter_iff_mem_avoidBranchSphere hH hc' ℓ).mpr hx'_sph
          refine ⟨x, fun j ↦ ?_⟩
          have haddG := edist_eq_add_of_pathSet_inter_eq_singleton hG (convClosure_idem hG _) hc
            (hxc ▸ ENat.natCast_lt_top ℓ) hinter (u₀ j) (subset_convClosure G _ ⟨j, rfl⟩)
          have haddH := edist_eq_add_of_pathSet_inter_eq_singleton hH (convClosure_idem hH _) hc'
            (hx'c' ▸ ENat.natCast_lt_top ℓ) hinter' (u₀' j) (subset_convClosure H _ ⟨j, rfl⟩)
          rw [haddG, haddH, hxc, hx'c', @SimpleGraph.edist_comm _ G c,
            @SimpleGraph.edist_comm _ H c', hcd_eq j]
      obtain ⟨x, hx_eq⟩ := hex_kappa
      refine ⟨x, fun i k hk ↦ ?_⟩
      by_cases hiA : i ∈ A₀
      · rw [hx_eq ⟨i, hiA⟩]
      · have hgt' : ((2 * K₀ : ℕ) : ℕ∞) < H.edist (u' i₀) (u' i) := by
          simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hiA
          exact hiA
        have hgt : ((2 * K₀ : ℕ) : ℕ∞) < G.edist (u i₀) (u i) := by
          rw [lt_edist_iff_forall_le_ne] at hgt' ⊢
          intro m hm heq
          exact hgt' m hm ((hdiag.1 i₀ i m (hm.trans (by omega))).mp heq)
        have hxi₀_le : G.edist x (u i₀) ≤ (K₀ : ℕ∞) := by
          rw [hx_eq ⟨i₀, hi₀_mem⟩]; exact hi₀
        have hfar_x : (K₀ : ℕ∞) < G.edist x (u i) := by
          by_contra hle
          push Not at hle
          have htri : G.edist (u i₀) (u i) ≤ ((2 * K₀ : ℕ) : ℕ∞) := by
            calc G.edist (u i₀) (u i) ≤ G.edist (u i₀) x + G.edist x (u i) := G.edist_triangle
              _ ≤ (K₀ : ℕ∞) + (K₀ : ℕ∞) := by
                  rw [@SimpleGraph.edist_comm _ G (u i₀) x]; exact add_le_add hxi₀_le hle
              _ = ((2 * K₀ : ℕ) : ℕ∞) := by push_cast; ring
          exact absurd htri (not_le_of_gt hgt)
        have hfar_x' : (K₀ : ℕ∞) < H.edist x' (u' i) := by
          by_contra hle
          push Not at hle
          have htri : H.edist (u' i₀) (u' i) ≤ ((2 * K₀ : ℕ) : ℕ∞) := by
            calc H.edist (u' i₀) (u' i) ≤ H.edist (u' i₀) x' + H.edist x' (u' i) :=
                  H.edist_triangle
              _ ≤ (K₀ : ℕ∞) + (K₀ : ℕ∞) := by
                  rw [@SimpleGraph.edist_comm _ H (u' i₀) x']; exact add_le_add hi₀ hle
              _ = ((2 * K₀ : ℕ) : ℕ∞) := by push_cast; ring
          exact absurd htri (not_le_of_gt hgt')
        exact iff_of_false
          (fun heq ↦ absurd (heq ▸ Nat.cast_le.mpr hk) (not_le_of_gt hfar_x))
          (fun heq ↦ absurd (heq ▸ Nat.cast_le.mpr hk) (not_le_of_gt hfar_x'))
  obtain ⟨x, hx_eq⟩ := hmatch
  let _ : distLang.Structure M := distStructure G
  let _ : distLang.Structure N := distStructure H
  refine ⟨x, (BoundedFormula.realize_listInf l _ _).mpr fun δ hδ ↦ ?_⟩
  exact (dist_literal_realize_iff_of_agree H G hl
    (fun i j k hk ↦ (hdiag.1 i j k (hk.trans (by omega))).symm)
    (fun i k hk ↦ (hx_eq i k hk).symm) hδ)
    ((BoundedFormula.realize_listInf l _ _).mp hx' δ hδ)

/-- **Proposition 3.3 for $\mathcal{T}_\infty$**: `T_infty_dist` admits
quantifier elimination in `distLang`. -/
theorem qe_T_infty_dist : T_infty_dist.HasQuantifierElimination := by
  refine hasQuantifierElimination_of_ex_listInf_fin_one fun s l hl ↦ ?_
  classical
  let K := 4 * distListMaxK l
  let good (δ : DistDiagram s K) : Prop :=
    ∃ (N : Type) (_ : distLang.Structure N), N ⊨ T_infty_dist ∧
      ∃ (u' : Fin s → N) (x' : N),
        (diagFormula δ).Realize u' default ∧ (BoundedFormula.listInf l).Realize u' ![x']
  let D : List (DistDiagram s K) := (Finset.univ.filter good).toList
  let ψ : distLang.BoundedFormula (Fin s) 0 := BoundedFormula.listSup (D.map diagFormula)
  have hψ_qf : ψ.IsQF := BoundedFormula.IsQF.listSup fun φ hφ ↦ by
    obtain ⟨δ, _, rfl⟩ := List.mem_map.mp hφ
    exact isQF_diagFormula δ
  refine ⟨ψ, hψ_qf, fun M v xs0 ↦ ?_⟩
  obtain rfl : xs0 = default := Subsingleton.elim _ _
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex]
  obtain ⟨hT, hG, hstr⟩ := ofDistGraph_models_T_infty (M : Type)
  have hinf : ∀ w : M, ((ofDistGraph (M : Type)).neighborSet w).Infinite :=
    ((model_T_infty_iff (ofDistGraph M)).mp hT).2
  constructor
  · rintro ⟨x, hx⟩
    have hSnoc : Fin.snoc (default : Fin 0 → M) x = ![x] := by
      ext i; rw [Fin.eq_zero i]; rfl
    rw [hSnoc] at hx
    let δ := diagramOf (ofDistGraph M) K v
    have hdiagM : (diagFormula δ).Realize v default := by
      rw [← hstr]
      exact realize_diagFormula_diagramOf (ofDistGraph M) K v
    have hgood : good δ := ⟨M, M.struc, inferInstance, v, x, hdiagM, hx⟩
    have hmem : δ ∈ D := by simp [D, hgood]
    exact (BoundedFormula.realize_listSup _ _ _).mpr
      ⟨diagFormula δ, List.mem_map.mpr ⟨δ, hmem, rfl⟩, hdiagM⟩
  · intro hψ
    obtain ⟨φ, hφ, hφ_real⟩ := (BoundedFormula.realize_listSup _ _ _).mp hψ
    obtain ⟨δ, hδ_mem, rfl⟩ := List.mem_map.mp hφ
    have hgood : good δ := by simpa [D] using hδ_mem
    obtain ⟨N, hNS, hNT, u', x', hdiagN, hx'⟩ := hgood
    obtain ⟨hTN, hH, hstrN⟩ := @ofDistGraph_models_T_infty N hNS hNT
    have hagree := @edist_agree_of_realize_diagFormula M N (ofDistGraph M) (ofDistGraph N)
      s K δ v u' (by rw [hstr]; exact hφ_real) (by rw [hstrN]; exact hdiagN)
    obtain ⟨x, hx⟩ := qe_branch_witness (ofDistGraph M) (ofDistGraph N) hG hH (Or.inl hinf)
      hl hagree (by rw [hstrN]; exact hx')
    have hSnoc : Fin.snoc (default : Fin 0 → M) x = ![x] := by
      ext i; rw [Fin.eq_zero i]; rfl
    refine ⟨x, ?_⟩
    rw [hSnoc, ← hstr]
    exact hx

/-- **Proposition 3.3 for $\mathcal{T}_r^{\mathrm{inf}}$**: for every
`r : ℕ`, `T_reg_inf_dist r` admits quantifier elimination in `distLang`. -/
theorem qe_T_reg_inf_dist (r : ℕ) : (T_reg_inf_dist r).HasQuantifierElimination := by
  refine hasQuantifierElimination_of_ex_listInf_fin_one fun s l hl ↦ ?_
  classical
  let K := 4 * distListMaxK l
  let good (δ : DistDiagram s K) : Prop :=
    ∃ (N : Type) (_ : distLang.Structure N), N ⊨ T_reg_inf_dist r ∧
      ∃ (u' : Fin s → N) (x' : N),
        (diagFormula δ).Realize u' default ∧ (BoundedFormula.listInf l).Realize u' ![x']
  let D : List (DistDiagram s K) := (Finset.univ.filter good).toList
  let ψ : distLang.BoundedFormula (Fin s) 0 := BoundedFormula.listSup (D.map diagFormula)
  have hψ_qf : ψ.IsQF := BoundedFormula.IsQF.listSup fun φ hφ ↦ by
    obtain ⟨δ, _, rfl⟩ := List.mem_map.mp hφ
    exact isQF_diagFormula δ
  refine ⟨ψ, hψ_qf, fun M v xs0 ↦ ?_⟩
  obtain rfl : xs0 = default := Subsingleton.elim _ _
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_ex]
  obtain ⟨hT, hG, hInfM, hstr⟩ := ofDistGraph_models_T_reg_inf (M : Type) (r := r)
  have hT_reg : @Theory.Model _ M (ofDistGraph M).structure (T_reg r) :=
    @Theory.Model.mono _ M (ofDistGraph M).structure _ _ hT
      (by rw [T_reg_inf_def]; exact Set.subset_union_left)
  have hdegM := ((model_T_reg_iff (ofDistGraph M) r).mp hT_reg).2
  constructor
  · rintro ⟨x, hx⟩
    have hSnoc : Fin.snoc (default : Fin 0 → M) x = ![x] := by
      ext i; rw [Fin.eq_zero i]; rfl
    rw [hSnoc] at hx
    let δ := diagramOf (ofDistGraph M) K v
    have hdiagM : (diagFormula δ).Realize v default := by
      rw [← hstr]
      exact realize_diagFormula_diagramOf (ofDistGraph M) K v
    have hgood : good δ := ⟨M, M.struc, inferInstance, v, x, hdiagM, hx⟩
    have hmem : δ ∈ D := by simp [D, hgood]
    exact (BoundedFormula.realize_listSup _ _ _).mpr
      ⟨diagFormula δ, List.mem_map.mpr ⟨δ, hmem, rfl⟩, hdiagM⟩
  · intro hψ
    obtain ⟨φ, hφ, hφ_real⟩ := (BoundedFormula.realize_listSup _ _ _).mp hψ
    obtain ⟨δ, hδ_mem, rfl⟩ := List.mem_map.mp hφ
    have hgood : good δ := by simpa [D] using hδ_mem
    obtain ⟨N, hNS, hNT, u', x', hdiagN, hx'⟩ := hgood
    obtain ⟨hTN, hH, _, hstrN⟩ := @ofDistGraph_models_T_reg_inf N r hNS hNT
    have hTN_reg : @Theory.Model _ N (ofDistGraph N).structure (T_reg r) :=
      @Theory.Model.mono _ N (ofDistGraph N).structure _ _ hTN
        (by rw [T_reg_inf_def]; exact Set.subset_union_left)
    have hdegN := ((model_T_reg_iff (ofDistGraph N) r).mp hTN_reg).2
    have hagree := @edist_agree_of_realize_diagFormula M N (ofDistGraph M) (ofDistGraph N)
      s K δ v u' (by rw [hstr]; exact hφ_real) (by rw [hstrN]; exact hdiagN)
    obtain ⟨x, hx⟩ := qe_branch_witness (ofDistGraph M) (ofDistGraph N) hG hH
      (Or.inr ⟨hInfM, r, hdegM, hdegN⟩) hl hagree (by rw [hstrN]; exact hx')
    have hSnoc : Fin.snoc (default : Fin 0 → M) x = ![x] := by
      ext i; rw [Fin.eq_zero i]; rfl
    refine ⟨x, ?_⟩
    rw [hSnoc, ← hstr]
    exact hx

/-- **Proposition 3.3 for $\mathcal{T}_r$ ($r \ge 2$)**: `T_reg_dist r`
admits quantifier elimination in `distLang` whenever `2 ≤ r`. -/
theorem qe_T_reg_dist {r : ℕ} (hr : 2 ≤ r) : (T_reg_dist r).HasQuantifierElimination := by
  refine (qe_T_reg_inf_dist r).of_models fun M ↦ ?_
  obtain ⟨hT, _, hstr⟩ := ofDistGraph_models_T_reg (M : Type) (r := r)
  have _ : Nonempty M := inferInstance
  have hinf := (infinite_of_model_T_reg (ofDistGraph M) hr hT).2
  rw [← hstr, distStructure_models_T_reg_inf_dist_iff]
  exact hinf

/-- Every model of `T_infty_dist` has structure-level quantifier elimination in `distLang`. -/
theorem structure_qe_of_model_T_infty_dist (V : Type*) [distLang.Structure V]
    [V ⊨ T_infty_dist] : Structure.HasQuantifierElimination distLang V :=
  qe_T_infty_dist.structure_of_model V

/-- Every model of `T_reg_inf_dist r` has structure-level quantifier elimination in `distLang`. -/
theorem structure_qe_of_model_T_reg_inf_dist (V : Type*) {r : ℕ} [distLang.Structure V]
    [V ⊨ T_reg_inf_dist r] : Structure.HasQuantifierElimination distLang V :=
  (qe_T_reg_inf_dist r).structure_of_model V

/-- For `2 ≤ r`, every model of `T_reg_dist r` has structure-level quantifier elimination in
`distLang`. -/
theorem structure_qe_of_model_T_reg_dist (V : Type*) {r : ℕ} (hr : 2 ≤ r) [distLang.Structure V]
    [V ⊨ T_reg_dist r] : Structure.HasQuantifierElimination distLang V :=
  (qe_T_reg_dist hr).structure_of_model V

/-- Every `Language.graph`-bounded formula is equivalent over nonempty models of `T_infty` to a
quantifier-free `distLang`-bounded formula. -/
theorem exists_isQF_distLang_of_graphBoundedFormula {α : Type*} {n : ℕ}
    (φ : Language.graph.BoundedFormula α n) :
    ∃ ψ : distLang.BoundedFormula α n, ψ.IsQF ∧
      ∀ (V : Type*) [Nonempty V] (G : SimpleGraph V),
        @Theory.Model _ V G.structure T_infty →
        ∀ (v : α → V) (xs : Fin n → V),
          @BoundedFormula.Realize _ V G.structure α n φ v xs ↔
            @BoundedFormula.Realize distLang V (distStructure G) α n ψ v xs := by
  obtain ⟨ψ, hψ, hiff⟩ := qe_T_infty_dist.exists_isQF (graphToDistLHom.onBoundedFormula φ)
  refine ⟨ψ, hψ, fun V _ G hG v xs ↦ ?_⟩
  let _ := G.structure; let _ := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  have _ : V ⊨ T_infty_dist := (distStructure_models_T_infty_dist_iff G).mpr hG
  have hreal := BoundedFormula.realize_iff.mp
    (Theory.ModelsBoundedFormula.realize_boundedFormula hiff V (v := v) (xs := xs))
  exact (graphToDistLHom.realize_onBoundedFormula φ).symm.trans hreal

/-- Every `Language.graph`-bounded formula is equivalent over models of `T_reg_inf r` to a
quantifier-free `distLang`-bounded formula. -/
theorem exists_isQF_distLang_of_graphBoundedFormula_T_reg_inf {r : ℕ} {α : Type*} {n : ℕ}
    (φ : Language.graph.BoundedFormula α n) :
    ∃ ψ : distLang.BoundedFormula α n, ψ.IsQF ∧
      ∀ (V : Type*) [Nonempty V] (G : SimpleGraph V),
        @Theory.Model _ V G.structure (T_reg_inf r) →
        ∀ (v : α → V) (xs : Fin n → V),
          @BoundedFormula.Realize _ V G.structure α n φ v xs ↔
            @BoundedFormula.Realize distLang V (distStructure G) α n ψ v xs := by
  obtain ⟨ψ, hψ, hiff⟩ := (qe_T_reg_inf_dist r).exists_isQF (graphToDistLHom.onBoundedFormula φ)
  refine ⟨ψ, hψ, fun V _ G hG v xs ↦ ?_⟩
  let _ := G.structure; let _ := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  have _ : V ⊨ T_reg_inf_dist r := (distStructure_models_T_reg_inf_dist_iff G r).mpr hG
  have hreal := BoundedFormula.realize_iff.mp
    (Theory.ModelsBoundedFormula.realize_boundedFormula hiff V (v := v) (xs := xs))
  exact (graphToDistLHom.realize_onBoundedFormula φ).symm.trans hreal

/-- For `2 ≤ r`, every `Language.graph`-bounded formula is equivalent over nonempty models of
`T_reg r` to a quantifier-free `distLang`-bounded formula. -/
theorem exists_isQF_distLang_of_graphBoundedFormula_T_reg {r : ℕ} (hr : 2 ≤ r) {α : Type*}
    {n : ℕ} (φ : Language.graph.BoundedFormula α n) :
    ∃ ψ : distLang.BoundedFormula α n, ψ.IsQF ∧
      ∀ (V : Type*) [Nonempty V] (G : SimpleGraph V),
        @Theory.Model _ V G.structure (T_reg r) →
        ∀ (v : α → V) (xs : Fin n → V),
          @BoundedFormula.Realize _ V G.structure α n φ v xs ↔
            @BoundedFormula.Realize distLang V (distStructure G) α n ψ v xs := by
  obtain ⟨ψ, hψ, hiff⟩ := (qe_T_reg_dist hr).exists_isQF (graphToDistLHom.onBoundedFormula φ)
  refine ⟨ψ, hψ, fun V _ G hG v xs ↦ ?_⟩
  let _ := G.structure; let _ := distStructure G
  have _ : graphToDistLHom.IsExpansionOn V := graphToDistLHom_isExpansionOn G
  have _ : V ⊨ T_reg_dist r := (distStructure_models_T_reg_dist_iff G r).mpr hG
  have hreal := BoundedFormula.realize_iff.mp
    (Theory.ModelsBoundedFormula.realize_boundedFormula hiff V (v := v) (xs := xs))
  exact (graphToDistLHom.realize_onBoundedFormula φ).symm.trans hreal

end Papers.arxiv_2309_00991

