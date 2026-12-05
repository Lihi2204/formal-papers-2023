module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskiǐ, "Semiring
   identities in the semigroup $B_0$", arXiv:2305.17466v1, https://arxiv.org/abs/2305.17466v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.EquationalBasis
public import Papers.arxiv_2305_17466.BrandtB0

/-!
# $\Sigma$-Derivability, Deduction Rules, and Letterwise Squaring

This module formalizes the syntactic equational calculus $\mathbf{p} \approx_{\Sigma} \mathbf{q}$
and semilattice order $\mathbf{p} \le_{\Sigma} \mathbf{q}$ over `aiAxioms ∪ Σ` from Section 2 of
Vyacheslav Yu. Shaprynskiǐ, *Semiring identities in the semigroup $B_0$* (`arXiv:2305.17466`).

We establish:
- syntactic equivalence $\mathbf{p} \approx_{\Sigma} \mathbf{q}$ (`SigmaEq`) and order
  $\mathbf{p} \le_{\Sigma} \mathbf{q}$ (`SigmaLe`, abbreviating
  $\mathbf{p} + \mathbf{q} \approx_{\Sigma} \mathbf{p}$), together with the deduction rules
  (141) (`sigmaLe_add_of_sigmaLe`), (146) (`sigmaLe_deletingSquaresRight`,
  `sigmaLe_deletingSquaresLeft`), rook-monoid absorption (`sigmaLe_rookMonoid`), and the
  context-list crossing lemma (`sigmaLe_crossing_list`);
- bridge between `SigmaLe p w.toTerm` and `AddIdempSemiring.wordAbsorbCl` (`sigmaLe_toTerm_iff`),
  together with variable containment `vars_subset_of_sigmaLe`;
- letterwise squaring $\mathbf{w}^{(2)}$ (`wordSq`, `sqList`), square-idempotence
  $\mathbf{w}^{(2)} \approx_{\Sigma} (\mathbf{w}^{(2)})^2$ (`sigmaEq_wordSq_self_sq`), and
  prefix/suffix/infix square-deletion bounds (`sigmaLe_sqList_prefix`, `sigmaLe_sqList_suffix`,
  `sigmaLe_sqList_infix`).

## Main declarations

- `baseAxioms`, `SigmaEq`, `SigmaLe`, `sigmaLe_toTerm_iff`, `vars_subset_of_sigmaLe`,
  `sigmaLe_add_of_sigmaLe`, `sigmaLe_deletingSquaresRight`, `sigmaLe_deletingSquaresLeft`,
  `sigmaLe_rookMonoid`, `sigmaLe_crossing_list`.
- `sqList`, `wordSq`, `sigmaEq_wordSq_self_sq`, `sigmaLe_sqList_prefix`, `sigmaLe_sqList_suffix`,
  `sigmaLe_sqList_infix`.

## Source correspondence

- Source: `main.tex` (`arXiv:2305.17466`).
- Section 2 deduction principles (lines 130–148): `sigmaLe_trans`, `sigmaLe_add_mono`,
  `sigmaLe_mul_right`, `sigmaLe_mul_left`, `sigmaLe_add_of_sigmaLe`,
  `sigmaLe_deletingSquaresRight`, `sigmaLe_deletingSquaresLeft`.
- Letterwise squaring $\mathbf{w}^{(2)}$ (lines 187–195): `sqList`, `wordSq`,
  `sigmaEq_wordSq_self_sq`.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

namespace Papers.arxiv_2305_17466

-- Syntactic calculus `p ≈_Σ q` and `p ≤_Σ q`

/-- The equational basis `aiAxioms ∪ sigmaFinEquations` defining $\Sigma$-derivability within
the variety of all additively idempotent semirings. -/
def baseAxioms : Set addIdempSemiring.FinEquation :=
  (aiAxioms : Set addIdempSemiring.FinEquation) ∪ sigmaFinEquations

/-- Definitional characterization of `baseAxioms`. -/
theorem baseAxioms_def :
    baseAxioms = (aiAxioms : Set addIdempSemiring.FinEquation) ∪ sigmaFinEquations := rfl

/-- Syntactic equivalence $\mathbf{p} \approx_{\Sigma} \mathbf{q}$ modulo `aiAxioms ∪ Σ`. -/
def SigmaEq {α : Type u} (p q : addIdempSemiring.Term α) : Prop :=
  Derives baseAxioms p q

/-- Syntactic semilattice order $\mathbf{p} \le_{\Sigma} \mathbf{q}$, abbreviating
$\mathbf{p} + \mathbf{q} \approx_{\Sigma} \mathbf{p}$. -/
def SigmaLe {α : Type u} (p q : addIdempSemiring.Term α) : Prop :=
  Derives baseAxioms (addTerm p q) p

section Calculus

variable {α : Type u}

/-- Reflexivity of `SigmaEq`. -/
@[refl] theorem sigmaEq_refl (p : addIdempSemiring.Term α) : SigmaEq p p :=
  Derives.refl p

/-- Symmetry of `SigmaEq`. -/
@[symm] theorem sigmaEq_symm {p q : addIdempSemiring.Term α} (h : SigmaEq p q) : SigmaEq q p :=
  Derives.symm h

/-- Transitivity of `SigmaEq`. -/
@[trans] theorem sigmaEq_trans {p q r : addIdempSemiring.Term α}
    (hpq : SigmaEq p q) (hqr : SigmaEq q r) : SigmaEq p r :=
  Derives.trans hpq hqr

/-- `SigmaEq` is preserved by `addTerm`. -/
theorem sigmaEq_add {p₁ q₁ p₂ q₂ : addIdempSemiring.Term α}
    (h₁ : SigmaEq p₁ q₁) (h₂ : SigmaEq p₂ q₂) : SigmaEq (addTerm p₁ p₂) (addTerm q₁ q₂) :=
  derives_addTerm h₁ h₂

/-- `SigmaEq` is preserved by `mulTerm`. -/
theorem sigmaEq_mul {p₁ q₁ p₂ q₂ : addIdempSemiring.Term α}
    (h₁ : SigmaEq p₁ q₁) (h₂ : SigmaEq p₂ q₂) : SigmaEq (mulTerm p₁ p₂) (mulTerm q₁ q₂) :=
  derives_mulTerm h₁ h₂

/-- Every equation in `baseAxioms` holds under `SigmaEq` after arbitrary term substitution. -/
theorem sigmaEq_of_mem_baseAxioms {e : addIdempSemiring.FinEquation} (he : e ∈ baseAxioms)
    (σ : Fin e.1 → addIdempSemiring.Term α) :
    SigmaEq (e.2.1.subst σ) (e.2.2.subst σ) :=
  Derives.of_mem he σ

/-- Any two terms with identical `wordSupport` are `SigmaEq`. -/
theorem sigmaEq_of_wordSupport_eq [DecidableEq α] {p q : addIdempSemiring.Term α}
    (h : p.wordSupport = q.wordSupport) : SigmaEq p q :=
  (derives_aiAxioms_of_wordSupport_eq h).mono Set.subset_union_left

/-- Associativity of multiplication in `SigmaEq`. -/
theorem sigmaEq_mul_assoc (p q r : addIdempSemiring.Term α) :
    SigmaEq (mulTerm (mulTerm p q) r) (mulTerm p (mulTerm q r)) := by
  classical
  refine sigmaEq_of_wordSupport_eq ?_
  simp [Term.wordSupport_mulTerm, mulFinset_assoc]

/-- Left distributivity in `SigmaEq`. -/
theorem sigmaEq_left_distrib (p q r : addIdempSemiring.Term α) :
    SigmaEq (mulTerm p (addTerm q r)) (addTerm (mulTerm p q) (mulTerm p r)) := by
  classical
  refine sigmaEq_of_wordSupport_eq ?_
  simp [Term.wordSupport_mulTerm, Term.wordSupport_addTerm, mulFinset_union_right]

/-- Right distributivity in `SigmaEq`. -/
theorem sigmaEq_right_distrib (p q r : addIdempSemiring.Term α) :
    SigmaEq (mulTerm (addTerm p q) r) (addTerm (mulTerm p r) (mulTerm q r)) := by
  classical
  refine sigmaEq_of_wordSupport_eq ?_
  simp [Term.wordSupport_mulTerm, Term.wordSupport_addTerm, mulFinset_union_left]

/-- `(u * v).toTerm ≈_Σ mulTerm u.toTerm v.toTerm` for all nonempty words `u, v`. -/
theorem sigmaEq_toTerm_mul (u v : FreeSemigroup α) :
    SigmaEq (u * v).toTerm (mulTerm u.toTerm v.toTerm) :=
  derives_aiAxioms_toTerm_mul.mono Set.subset_union_left

/-- Reflexivity of `SigmaLe`. -/
@[refl] theorem sigmaLe_refl (p : addIdempSemiring.Term α) : SigmaLe p p := by
  classical exact sigmaEq_of_wordSupport_eq (by simp)

/-- `SigmaLe` is invariant under `SigmaEq` on both sides. -/
theorem sigmaLe_congr {p₁ p₂ q₁ q₂ : addIdempSemiring.Term α}
    (hp : SigmaEq p₁ p₂) (hq : SigmaEq q₁ q₂) (h : SigmaLe p₁ q₁) : SigmaLe p₂ q₂ :=
  sigmaEq_trans (sigmaEq_add hp.symm hq.symm) (sigmaEq_trans h hp)

/-- `SigmaLe` follows from `SigmaEq`. -/
theorem sigmaLe_of_sigmaEq {p q : addIdempSemiring.Term α} (h : SigmaEq p q) : SigmaLe p q :=
  sigmaLe_congr (sigmaEq_refl p) h (sigmaLe_refl p)

/-- Antisymmetry of `SigmaLe` up to `SigmaEq`. -/
theorem sigmaEq_of_sigmaLe_of_sigmaLe {p q : addIdempSemiring.Term α}
    (hpq : SigmaLe p q) (hqp : SigmaLe q p) : SigmaEq p q := by
  have hcomm : SigmaEq (addTerm p q) (addTerm q p) := by
    classical exact sigmaEq_of_wordSupport_eq (by simp [Finset.union_comm])
  exact sigmaEq_trans hpq.symm (sigmaEq_trans hcomm hqp)

/-- Transitivity of `SigmaLe`: $\mathbf{p} \le_{\Sigma} \mathbf{q}$ and
$\mathbf{q} \le_{\Sigma} \mathbf{r}$ imply $\mathbf{p} \le_{\Sigma} \mathbf{r}$. -/
@[trans] theorem sigmaLe_trans {p q r : addIdempSemiring.Term α}
    (hpq : SigmaLe p q) (hqr : SigmaLe q r) : SigmaLe p r := by
  have h1 : SigmaEq (addTerm p r) (addTerm (addTerm p q) r) :=
    sigmaEq_add hpq.symm (sigmaEq_refl r)
  have h2 : SigmaEq (addTerm (addTerm p q) r) (addTerm p (addTerm q r)) := by
    classical exact sigmaEq_of_wordSupport_eq (by simp [Finset.union_assoc])
  have h3 : SigmaEq (addTerm p (addTerm q r)) (addTerm p q) :=
    sigmaEq_add (sigmaEq_refl p) hqr
  exact sigmaEq_trans h1 (sigmaEq_trans h2 (sigmaEq_trans h3 hpq))

/-- Left summand lies below `p + q` in `SigmaLe` (`p + q ≤_Σ p`). -/
theorem sigmaLe_add_left (p q : addIdempSemiring.Term α) : SigmaLe (addTerm p q) p := by
  classical exact sigmaEq_of_wordSupport_eq (by ext; simp)

/-- Right summand lies below `p + q` in `SigmaLe` (`p + q ≤_Σ q`). -/
theorem sigmaLe_add_right (p q : addIdempSemiring.Term α) : SigmaLe (addTerm p q) q := by
  classical exact sigmaEq_of_wordSupport_eq (by ext; simp)

/-- Principle (141) `\label{adding inequalities}`: $\mathbf{p} \le_{\Sigma} \mathbf{q}$ and
$\mathbf{p} \le_{\Sigma} \mathbf{r}$ imply $\mathbf{p} \le_{\Sigma} \mathbf{q} + \mathbf{r}$. -/
theorem sigmaLe_add_of_sigmaLe {p q r : addIdempSemiring.Term α}
    (hpq : SigmaLe p q) (hpr : SigmaLe p r) : SigmaLe p (addTerm q r) := by
  have hassoc : SigmaEq (addTerm p (addTerm q r)) (addTerm (addTerm p q) r) := by
    classical exact sigmaEq_of_wordSupport_eq (by simp [Finset.union_assoc])
  exact sigmaEq_trans hassoc (sigmaEq_trans (sigmaEq_add hpq (sigmaEq_refl r)) hpr)

/-- Addition preserves `SigmaLe`. -/
theorem sigmaLe_add_mono {p q r : addIdempSemiring.Term α} (h : SigmaLe p q) :
    SigmaLe (addTerm p r) (addTerm q r) :=
  sigmaLe_add_of_sigmaLe
    (sigmaLe_trans (sigmaLe_add_left p r) h)
    (sigmaLe_add_right p r)

/-- Right multiplication preserves `SigmaLe`. -/
theorem sigmaLe_mul_right {p q : addIdempSemiring.Term α} (h : SigmaLe p q)
    (r : addIdempSemiring.Term α) : SigmaLe (mulTerm p r) (mulTerm q r) :=
  sigmaEq_trans (sigmaEq_right_distrib p q r).symm (sigmaEq_mul h (sigmaEq_refl r))

/-- Left multiplication preserves `SigmaLe`. -/
theorem sigmaLe_mul_left (r : addIdempSemiring.Term α) {p q : addIdempSemiring.Term α}
    (h : SigmaLe p q) : SigmaLe (mulTerm r p) (mulTerm r q) :=
  sigmaEq_trans (sigmaEq_left_distrib r p q).symm (sigmaEq_mul (sigmaEq_refl r) h)

/-- Bridge between `SigmaLe p w.toTerm` and `AddIdempSemiring.wordAbsorbCl`. -/
theorem sigmaLe_toTerm_iff [DecidableEq α] (p : addIdempSemiring.Term α) (w : FreeSemigroup α) :
    SigmaLe p w.toTerm ↔
      w ∈ wordAbsorbCl sigmaFinEquations (p.wordSupport : Set (FreeSemigroup α)) := by
  have hcomm : SigmaEq (addTerm p w.toTerm) (addTerm w.toTerm p) :=
    sigmaEq_of_wordSupport_eq (by simp [Finset.union_comm])
  have h1 : SigmaLe p w.toTerm ↔ Derives baseAxioms (addTerm w.toTerm p) p :=
    ⟨fun h ↦ sigmaEq_trans hcomm.symm h, fun h ↦ sigmaEq_trans hcomm h⟩
  rw [h1, baseAxioms_def, derives_iff_forall_modelsFinEquations.{0, 0, u, u},
    ← satisfiesEquation_absorb_iff sigmaFinEquations w p]
  constructor
  · intro hAll S instS hS
    let B : CategoryTheory.Bundled.{u} addIdempSemiring.Structure :=
      CategoryTheory.Bundled.of (c := addIdempSemiring.Structure) S
    let _ : AddIdempSemiring B := instS
    have hmod : B ∈
        modelsFinEquations ((aiAxioms : Set addIdempSemiring.FinEquation) ∪ sigmaFinEquations) := by
      rw [mem_modelsFinEquations_iff]
      intro e he
      rcases he with hai | hsig
      · exact satisfies_aiAxioms e (Finset.mem_coe.mp hai)
      · exact hS e (Finset.mem_coe.mp hsig)
    exact hAll B hmod
  · intro hAll A hA
    rw [mem_modelsFinEquations_iff] at hA
    have hai : ∀ e ∈ aiAxioms, SatisfiesEquation A e.2.1 e.2.2 :=
      fun e he ↦ hA e (Or.inl (Finset.mem_coe.mpr he))
    let instA : AddIdempSemiring A := addIdempSemiringOfModels A hai
    have hcomp : @CompatibleAddIdempSemiring A instA.toAdd instA.toMul A.str :=
      compatible_addIdempSemiringOfModels A hai
    have hsig : ∀ e ∈ sigmaFinEquations, @SatisfiesEquation _ A (@toStructure A instA) _
        e.2.1 e.2.2 := fun e he ↦
      (@satisfiesEquation_iff_of_compatible (Fin e.1) A instA.toAdd instA.toMul
        A.str (@toStructure A instA) hcomp (@instCompatibleToStructure A instA) e.2.1 e.2.2).mp
        (hA e (Or.inr (Finset.mem_coe.mpr he)))
    exact (@satisfiesEquation_iff_of_compatible α A instA.toAdd instA.toMul
      (@toStructure A instA) A.str (@instCompatibleToStructure A instA) hcomp _ _).mp
      (@hAll A instA hsig)

/-- Every word in `p.wordSupport` lies above `p` in `SigmaLe`. -/
theorem sigmaLe_of_mem_wordSupport [DecidableEq α] {p : addIdempSemiring.Term α}
    {w : FreeSemigroup α} (hw : w ∈ p.wordSupport) : SigmaLe p w.toTerm :=
  (sigmaLe_toTerm_iff p w).mpr (WordAbsorbCl.base hw)

/-- `SigmaLe p q` holds iff `SigmaLe p w.toTerm` holds for every word `w ∈ q.wordSupport`. -/
theorem sigmaLe_iff_forall_mem_wordSupport [DecidableEq α] (p q : addIdempSemiring.Term α) :
    SigmaLe p q ↔ ∀ w ∈ q.wordSupport, SigmaLe p w.toTerm := by
  have hne : q.wordSupport.toList ≠ [] := by
    intro h
    rcases q.wordSupport_nonempty with ⟨w, hw⟩
    have hm := Finset.mem_toList.mpr hw
    rw [h] at hm
    simp at hm
  obtain ⟨a, s, hl⟩ : ∃ a s, q.wordSupport.toList = a :: s := by
    rcases hl : q.wordSupport.toList with _ | ⟨a, s⟩
    · exact (hne hl).elim
    · exact ⟨a, s, rfl⟩
  have hq : SigmaEq q (q.wordSupport.toList.tail.foldl
      (fun acc w ↦ addTerm acc w.toTerm) (q.wordSupport.toList.head hne).toTerm) := by
    refine sigmaEq_of_wordSupport_eq ?_
    have hfold : ∀ (l : List (FreeSemigroup α)) (t : addIdempSemiring.Term α),
        (l.foldl (fun acc w ↦ addTerm acc w.toTerm) t).wordSupport =
          t.wordSupport ∪ l.toFinset := by
      intro l; induction l with
      | nil => intro t; simp
      | cons b t' ih =>
        intro t; rw [List.foldl_cons, ih, Term.wordSupport_addTerm, Term.wordSupport_toTerm,
          List.toFinset_cons, Finset.insert_eq, Finset.union_assoc]
    rw [hfold]
    ext w
    simp only [hl, List.head_cons, List.tail_cons, Term.wordSupport_toTerm, Finset.mem_union,
      Finset.mem_singleton, List.mem_toFinset]
    rw [← Finset.mem_toList, hl, List.mem_cons]
  constructor
  · intro hpq w hw
    exact sigmaLe_trans hpq (sigmaLe_of_mem_wordSupport hw)
  · intro hall
    refine sigmaLe_congr (sigmaEq_refl p) hq.symm ?_
    have hmem_all : ∀ w ∈ q.wordSupport.toList, SigmaLe p w.toTerm :=
      fun w hw ↦ hall w (Finset.mem_toList.mp hw)
    rw [hl] at hmem_all
    simp only [hl, List.head_cons, List.tail_cons]
    have hfold_le : ∀ (t : addIdempSemiring.Term α) (l' : List (FreeSemigroup α)),
        SigmaLe p t → (∀ w ∈ l', SigmaLe p w.toTerm) →
        SigmaLe p (l'.foldl (fun acc w ↦ addTerm acc w.toTerm) t) := by
      intro t l'; induction l' generalizing t with
      | nil => intro ht _; exact ht
      | cons b s' ih =>
        intro ht hs'
        rw [List.foldl_cons]
        exact ih _ (sigmaLe_add_of_sigmaLe ht (hs' b List.mem_cons_self))
          fun w hw ↦ hs' w (List.mem_cons_of_mem b hw)
    exact hfold_le a.toTerm s (hmem_all a List.mem_cons_self)
      fun w hw ↦ hmem_all w (List.mem_cons_of_mem a hw)

/-- If `SigmaLe p w.toTerm`, then every letter of `w` occurs in `p`. -/
theorem vars_subset_of_sigmaLe [DecidableEq α] {p : addIdempSemiring.Term α}
    {w : FreeSemigroup α} (hw : SigmaLe p w.toTerm) : w.vars ⊆ p.varFinset := by
  have hsound : SatisfiesEquation BrandtB0 (addTerm p w.toTerm) p :=
    Derives.sound (M := BrandtB0) (fun e he ↦ satisfies_sigmaFinEquations_brandtB0 e he) hw
  let v : α → BrandtB0 := fun a ↦ if a ∈ p.varFinset then .e11 else .zero
  have hp : p.realize v = .e11 := by
    rw [realize_eq_finsetSum_wordSupport]
    have hall : ∀ u ∈ p.wordSupport, FreeSemigroup.lift v u = .e11 := by
      intro u hu
      rw [BrandtB0.lift_eq_listProd, BrandtB0.listProd_eq_e11_iff]
      intro c hc
      rcases List.mem_map.mp hc with ⟨a, ha, rfl⟩
      have hav : a ∈ p.varFinset := by
        rw [Term.varFinset_eq_biUnion_vars]
        exact Finset.mem_biUnion.mpr ⟨u, hu, FreeSemigroup.mem_vars.mpr ha⟩
      simp [v, hav]
    exact natLE_antisymm
      ((finsetSum_natLE_iff _ _).mpr fun u hu ↦ by rw [hall u hu])
      (by rcases p.wordSupport_nonempty with ⟨u, hu⟩
          rw [← hall u hu]; exact natLE_finsetSum _ _ hu)
  have hev := hsound v
  rw [realize_addTerm, FreeSemigroup.realize_toTerm, hp] at hev
  have hw11 : FreeSemigroup.lift v w = .e11 := by
    generalize hz : FreeSemigroup.lift v w = z at hev
    cases z <;> simp_all
  rw [BrandtB0.lift_eq_listProd, BrandtB0.listProd_eq_e11_iff] at hw11
  intro a ha
  have hmem := hw11 (v a) (List.mem_map.mpr ⟨a, FreeSemigroup.mem_vars.mp ha, rfl⟩)
  by_contra hnot
  simp [v, hnot] at hmem

/-! ### Instantiated $\Sigma$-Identities -/

/-- Instantiated periodicity (1): $t^2 \approx_{\Sigma} t^3$. -/
theorem sigmaEq_periodicity (t : addIdempSemiring.Term α) :
    SigmaEq (powSuccTerm t 1) (powSuccTerm t 2) := by
  have hmem : periodicityEq ∈ baseAxioms :=
    Or.inr (Finset.mem_coe.mpr (by simp [sigmaFinEquations_def]))
  simpa [periodicityEq_def] using sigmaEq_of_mem_baseAxioms hmem (fun _ ↦ t)

/-- Instantiated $t^2 \approx_{\Sigma} t^4$. -/
theorem sigmaEq_sq_eq_pow4 (t : addIdempSemiring.Term α) :
    SigmaEq (powSuccTerm t 1) (powSuccTerm t 3) := by
  refine sigmaEq_trans (sigmaEq_periodicity t) ?_
  simpa using sigmaEq_mul (sigmaEq_periodicity t) (sigmaEq_refl t)

/-- Instantiated semigroup identity (2a): $t_1^2 t_2^2 \approx_{\Sigma} t_2^2 t_1^2$. -/
theorem sigmaEq_semigroup₁ (t₁ t₂ : addIdempSemiring.Term α) :
    SigmaEq (mulTerm (powSuccTerm t₁ 1) (powSuccTerm t₂ 1))
      (mulTerm (powSuccTerm t₂ 1) (powSuccTerm t₁ 1)) := by
  have hmem : semigroupEq₁ ∈ baseAxioms :=
    Or.inr (Finset.mem_coe.mpr (by simp [sigmaFinEquations_def]))
  simpa [semigroupEq₁_def] using sigmaEq_of_mem_baseAxioms hmem ![t₁, t₂]

/-- Instantiated semigroup identity (2b): $t_2^2 t_1^2 \approx_{\Sigma} t_1 t_2 t_1$. -/
theorem sigmaEq_semigroup₂ (t₁ t₂ : addIdempSemiring.Term α) :
    SigmaEq (mulTerm (powSuccTerm t₂ 1) (powSuccTerm t₁ 1))
      (mulTerm (mulTerm t₁ t₂) t₁) := by
  have hmem : semigroupEq₂ ∈ baseAxioms :=
    Or.inr (Finset.mem_coe.mpr (by simp [sigmaFinEquations_def]))
  simpa [semigroupEq₂_def] using sigmaEq_of_mem_baseAxioms hmem ![t₁, t₂]

/-- Instantiated square-summand identity (3): $t_1 + t_2^2 \approx_{\Sigma} t_1^2 t_2^2$. -/
theorem sigmaEq_squareSummand (t₁ t₂ : addIdempSemiring.Term α) :
    SigmaEq (addTerm t₁ (powSuccTerm t₂ 1))
      (mulTerm (powSuccTerm t₁ 1) (powSuccTerm t₂ 1)) := by
  have hmem : squareSummandEq ∈ baseAxioms :=
    Or.inr (Finset.mem_coe.mpr (by simp [sigmaFinEquations_def]))
  simpa [squareSummandEq_def] using sigmaEq_of_mem_baseAxioms hmem ![t₁, t₂]

/-- Instantiated squaring identity (4a): $t_1 t_2 + t_1 \approx_{\Sigma} t_1 t_2^2$. -/
theorem sigmaEq_squaringLeft (t₁ t₂ : addIdempSemiring.Term α) :
    SigmaEq (addTerm (mulTerm t₁ t₂) t₁) (mulTerm t₁ (powSuccTerm t₂ 1)) := by
  have hmem : squaringEqLeft ∈ baseAxioms :=
    Or.inr (Finset.mem_coe.mpr (by simp [sigmaFinEquations_def]))
  simpa [squaringEqLeft_def] using sigmaEq_of_mem_baseAxioms hmem ![t₁, t₂]

/-- Instantiated squaring identity (4b): $t_2 t_1 + t_1 \approx_{\Sigma} t_2^2 t_1$. -/
theorem sigmaEq_squaringRight (t₁ t₂ : addIdempSemiring.Term α) :
    SigmaEq (addTerm (mulTerm t₂ t₁) t₁) (mulTerm (powSuccTerm t₂ 1) t₁) := by
  have hmem : squaringEqRight ∈ baseAxioms :=
    Or.inr (Finset.mem_coe.mpr (by simp [sigmaFinEquations_def]))
  simpa [squaringEqRight_def] using sigmaEq_of_mem_baseAxioms hmem ![t₁, t₂]

/-- Derived principle (146a) `\label{deleting squares}`: $t_1 t_2^2 \le_{\Sigma} t_1$. -/
theorem sigmaLe_deletingSquaresRight (t₁ t₂ : addIdempSemiring.Term α) :
    SigmaLe (mulTerm t₁ (powSuccTerm t₂ 1)) t₁ := by
  have h1 : SigmaEq (addTerm (mulTerm t₁ (powSuccTerm t₂ 1)) t₁)
      (addTerm (addTerm (mulTerm t₁ t₂) t₁) t₁) :=
    sigmaEq_add (sigmaEq_squaringLeft t₁ t₂).symm (sigmaEq_refl t₁)
  have h2 : SigmaEq (addTerm (addTerm (mulTerm t₁ t₂) t₁) t₁)
      (addTerm (mulTerm t₁ t₂) t₁) := by
    classical exact sigmaEq_of_wordSupport_eq (by ext; simp)
  exact sigmaEq_trans h1 (sigmaEq_trans h2 (sigmaEq_squaringLeft t₁ t₂))

/-- Derived principle (146b) `\label{deleting squares}`: $t_2^2 t_1 \le_{\Sigma} t_1$. -/
theorem sigmaLe_deletingSquaresLeft (t₁ t₂ : addIdempSemiring.Term α) :
    SigmaLe (mulTerm (powSuccTerm t₂ 1) t₁) t₁ := by
  have h1 : SigmaEq (addTerm (mulTerm (powSuccTerm t₂ 1) t₁) t₁)
      (addTerm (addTerm (mulTerm t₂ t₁) t₁) t₁) :=
    sigmaEq_add (sigmaEq_squaringRight t₁ t₂).symm (sigmaEq_refl t₁)
  have h2 : SigmaEq (addTerm (addTerm (mulTerm t₂ t₁) t₁) t₁)
      (addTerm (mulTerm t₂ t₁) t₁) := by
    classical exact sigmaEq_of_wordSupport_eq (by ext; simp)
  exact sigmaEq_trans h1 (sigmaEq_trans h2 (sigmaEq_squaringRight t₁ t₂))

/-- Instantiated rook-monoid identity (5): $x y + z y + z t \le_{\Sigma} x t$. -/
theorem sigmaLe_rookMonoid (x y z t : addIdempSemiring.Term α) :
    SigmaLe (addTerm (addTerm (mulTerm x y) (mulTerm z y)) (mulTerm z t))
      (mulTerm x t) := by
  have hmem : rookMonoidEq ∈ baseAxioms :=
    Or.inr (Finset.mem_coe.mpr (by simp [sigmaFinEquations_def]))
  simpa [SigmaLe, SigmaEq, rookMonoidEq_def] using sigmaEq_of_mem_baseAxioms hmem ![x, y, z, t]

private def optLeftWord (l : List α) (y : FreeSemigroup α) : addIdempSemiring.Term α :=
  match l with
  | [] => y.toTerm
  | a :: t => mulTerm (⟨a, t⟩ : FreeSemigroup α).toTerm y.toTerm

private lemma sigmaEq_optLeftWord (l : List α) (y : FreeSemigroup α) :
    SigmaEq (optLeftWord l y) (FreeSemigroup.prependList l y).toTerm := by
  cases l with
  | nil => exact sigmaEq_refl _
  | cons a t => exact (sigmaEq_toTerm_mul ⟨a, t⟩ y).symm

private def optRightWord (t : addIdempSemiring.Term α) (r : List α) : addIdempSemiring.Term α :=
  match r with
  | [] => t
  | a :: s => mulTerm t (⟨a, s⟩ : FreeSemigroup α).toTerm

private lemma sigmaEq_optRightWord (w : FreeSemigroup α) (r : List α) :
    SigmaEq (optRightWord w.toTerm r) (FreeSemigroup.appendList w r).toTerm := by
  cases r with
  | nil =>
    have heq : FreeSemigroup.appendList w [] = w := FreeSemigroup.toList_injective (by simp)
    rw [heq]
    exact sigmaEq_refl _
  | cons a s => exact (sigmaEq_toTerm_mul w ⟨a, s⟩).symm

/-- Unified list-context version of Identity (6) `\label{crossing}`:
for any possibly empty lists `l₁, r₁, l₂, r₂ : List α` and any nonempty word `y : FreeSemigroup α`,
`(wrapList l₁ y r₁).toTerm + (wrapList l₂ y r₂).toTerm ≤_Σ (wrapList l₁ y r₂).toTerm`. -/
theorem sigmaLe_crossing_list (l₁ : List α) (y : FreeSemigroup α) (r₁ l₂ r₂ : List α) :
    SigmaLe
      (addTerm (FreeSemigroup.wrapList l₁ y r₁).toTerm (FreeSemigroup.wrapList l₂ y r₂).toTerm)
      (FreeSemigroup.wrapList l₁ y r₂).toTerm := by
  let b : Bool × Bool × Bool × Bool :=
    (l₁.isEmpty.not, r₁.isEmpty.not, l₂.isEmpty.not, r₂.isEmpty.not)
  let x₁ : addIdempSemiring.Term α := match l₁ with
    | [] => y.toTerm | a :: t => (⟨a, t⟩ : FreeSemigroup α).toTerm
  let z₁ : addIdempSemiring.Term α := match r₁ with
    | [] => y.toTerm | a :: t => (⟨a, t⟩ : FreeSemigroup α).toTerm
  let x₂ : addIdempSemiring.Term α := match l₂ with
    | [] => y.toTerm | a :: t => (⟨a, t⟩ : FreeSemigroup α).toTerm
  let z₂ : addIdempSemiring.Term α := match r₂ with
    | [] => y.toTerm | a :: t => (⟨a, t⟩ : FreeSemigroup α).toTerm
  have hmem : crossingFinEquation b ∈ baseAxioms :=
    Or.inr (Finset.mem_coe.mpr (by
      simp only [sigmaFinEquations_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨b, rfl⟩))
  have hraw := sigmaEq_of_mem_baseAxioms hmem ![x₁, y.toTerm, z₁, x₂, z₂]
  have h1 :
      SigmaEq (optRightWord (optLeftWord l₁ y) r₁) (FreeSemigroup.wrapList l₁ y r₁).toTerm := by
    cases r₁ with
    | nil =>
      have heq : FreeSemigroup.wrapList l₁ y [] = FreeSemigroup.prependList l₁ y :=
        FreeSemigroup.toList_injective (by simp)
      rw [heq]
      exact sigmaEq_optLeftWord l₁ y
    | cons a s =>
      exact sigmaEq_trans (sigmaEq_mul (sigmaEq_optLeftWord l₁ y) (sigmaEq_refl _))
        (sigmaEq_optRightWord _ (a :: s))
  have h2 :
      SigmaEq (optRightWord (optLeftWord l₂ y) r₂) (FreeSemigroup.wrapList l₂ y r₂).toTerm := by
    cases r₂ with
    | nil =>
      have heq : FreeSemigroup.wrapList l₂ y [] = FreeSemigroup.prependList l₂ y :=
        FreeSemigroup.toList_injective (by simp)
      rw [heq]
      exact sigmaEq_optLeftWord l₂ y
    | cons a s =>
      exact sigmaEq_trans (sigmaEq_mul (sigmaEq_optLeftWord l₂ y) (sigmaEq_refl _))
        (sigmaEq_optRightWord _ (a :: s))
  have h3 :
      SigmaEq (optRightWord (optLeftWord l₁ y) r₂) (FreeSemigroup.wrapList l₁ y r₂).toTerm := by
    cases r₂ with
    | nil =>
      have heq : FreeSemigroup.wrapList l₁ y [] = FreeSemigroup.prependList l₁ y :=
        FreeSemigroup.toList_injective (by simp)
      rw [heq]
      exact sigmaEq_optLeftWord l₁ y
    | cons a s =>
      exact sigmaEq_trans (sigmaEq_mul (sigmaEq_optLeftWord l₁ y) (sigmaEq_refl _))
        (sigmaEq_optRightWord _ (a :: s))
  suffices hraw' : SigmaLe
      (addTerm (optRightWord (optLeftWord l₁ y) r₁) (optRightWord (optLeftWord l₂ y) r₂))
      (optRightWord (optLeftWord l₁ y) r₂) from
    sigmaLe_congr (sigmaEq_add h1 h2) h3 hraw'
  cases l₁ <;> cases r₁ <;> cases l₂ <;> cases r₂ <;>
    simpa [SigmaLe, SigmaEq, crossingFinEquation_def, b, optLeftMul_def, optRightMul_def,
      optLeftWord, optRightWord, x₁, z₁, x₂, z₂] using hraw

/-! ### Letterwise Squaring $\mathbf{w}^{(2)}$ and Square-Deletion Bounds -/

/-- Letterwise squaring of a list of letters: `[x₁, ..., xₙ] ↦ [x₁, x₁, ..., xₙ, xₙ]`. -/
def sqList (l : List α) : List α :=
  l.flatMap fun x ↦ [x, x]

@[simp] theorem sqList_nil : sqList ([] : List α) = [] := rfl
@[simp] theorem sqList_cons (x : α) (l : List α) : sqList (x :: l) = x :: x :: sqList l := rfl
@[simp] theorem sqList_append (l₁ l₂ : List α) :
    sqList (l₁ ++ l₂) = sqList l₁ ++ sqList l₂ := List.flatMap_append
@[simp] theorem mem_sqList {x : α} {l : List α} : x ∈ sqList l ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- Letterwise squaring $\mathbf{w}^{(2)}$ of a nonempty word `w : FreeSemigroup α`. -/
def wordSq (w : FreeSemigroup α) : FreeSemigroup α :=
  FreeSemigroup.ofList (sqList w.toList) (by simp [FreeSemigroup.toList_def])

@[simp] theorem toList_wordSq (w : FreeSemigroup α) : (wordSq w).toList = sqList w.toList :=
  FreeSemigroup.toList_ofList _ _

@[simp] theorem wordSq_of (a : α) :
    wordSq (FreeSemigroup.of a) = FreeSemigroup.of a * FreeSemigroup.of a :=
  FreeSemigroup.toList_injective rfl

theorem wordSq_mul (u v : FreeSemigroup α) :
    wordSq (u * v) = wordSq u * wordSq v :=
  FreeSemigroup.toList_injective (by simp)

/-- For any nonempty word `w`, $\mathbf{w}^{(2)} \approx_{\Sigma} (\mathbf{w}^{(2)})^2$. -/
theorem sigmaEq_wordSq_self_sq (w : FreeSemigroup α) :
    SigmaEq (wordSq w).toTerm (powSuccTerm (wordSq w).toTerm 1) := by
  rcases w with ⟨a, t⟩
  induction t generalizing a with
  | nil =>
    have hof : (wordSq ⟨a, []⟩).toTerm = powSuccTerm (.var a) 1 := rfl
    rw [hof]
    have h4 := sigmaEq_sq_eq_pow4 (.var a : addIdempSemiring.Term α)
    have h4' : SigmaEq (powSuccTerm (.var a) 3) (powSuccTerm (powSuccTerm (.var a) 1) 1) := by
      classical exact sigmaEq_of_wordSupport_eq (by
        simp [Term.wordSupport_mulTerm, mulFinset_assoc])
    exact sigmaEq_trans h4 h4'
  | cons b s ih =>
    have hw_split : (⟨a, b :: s⟩ : FreeSemigroup α) = FreeSemigroup.of a * ⟨b, s⟩ :=
      FreeSemigroup.toList_injective rfl
    rw [hw_split, wordSq_mul]
    let su := (wordSq (FreeSemigroup.of a)).toTerm
    let sv := (wordSq ⟨b, s⟩).toTerm
    have ihu : SigmaEq su (powSuccTerm su 1) := by
      have hof : su = powSuccTerm (.var a) 1 := rfl
      rw [hof]
      have h4 := sigmaEq_sq_eq_pow4 (.var a : addIdempSemiring.Term α)
      have h4' : SigmaEq (powSuccTerm (.var a) 3) (powSuccTerm (powSuccTerm (.var a) 1) 1) := by
        classical exact sigmaEq_of_wordSupport_eq (by
          simp [Term.wordSupport_mulTerm, mulFinset_assoc])
      exact sigmaEq_trans h4 h4'
    have ihv : SigmaEq sv (powSuccTerm sv 1) := ih b
    have hmul : SigmaEq (wordSq (FreeSemigroup.of a) * wordSq ⟨b, s⟩).toTerm (mulTerm su sv) :=
      sigmaEq_toTerm_mul _ _
    have h1 : SigmaEq (mulTerm su sv) (mulTerm (powSuccTerm su 1) (powSuccTerm sv 1)) :=
      sigmaEq_mul ihu ihv
    have h2 : SigmaEq (mulTerm (powSuccTerm su 1) (powSuccTerm sv 1))
        (mulTerm (powSuccTerm su 3) (powSuccTerm sv 3)) :=
      sigmaEq_mul (sigmaEq_sq_eq_pow4 su) (sigmaEq_sq_eq_pow4 sv)
    have h3 : SigmaEq (mulTerm (powSuccTerm su 3) (powSuccTerm sv 3))
        (mulTerm (mulTerm (powSuccTerm su 1) (mulTerm (powSuccTerm su 1) (powSuccTerm sv 1)))
          (powSuccTerm sv 1)) := by
      classical exact sigmaEq_of_wordSupport_eq (by
        simp [Term.wordSupport_mulTerm, mulFinset_assoc])
    have h4 : SigmaEq
        (mulTerm (mulTerm (powSuccTerm su 1) (mulTerm (powSuccTerm su 1) (powSuccTerm sv 1)))
          (powSuccTerm sv 1))
        (mulTerm (mulTerm (powSuccTerm su 1) (mulTerm (powSuccTerm sv 1) (powSuccTerm su 1)))
          (powSuccTerm sv 1)) :=
      sigmaEq_mul (sigmaEq_mul (sigmaEq_refl _) (sigmaEq_semigroup₁ su sv)) (sigmaEq_refl _)
    have h5 : SigmaEq
        (mulTerm (mulTerm (powSuccTerm su 1) (mulTerm (powSuccTerm sv 1) (powSuccTerm su 1)))
          (powSuccTerm sv 1))
        (powSuccTerm (mulTerm (powSuccTerm su 1) (powSuccTerm sv 1)) 1) := by
      classical exact sigmaEq_of_wordSupport_eq (by
        simp [Term.wordSupport_mulTerm, mulFinset_assoc])
    have h6 : SigmaEq (powSuccTerm (mulTerm (powSuccTerm su 1) (powSuccTerm sv 1)) 1)
        (powSuccTerm (wordSq (FreeSemigroup.of a) * wordSq ⟨b, s⟩).toTerm 1) :=
      sigmaEq_mul (sigmaEq_trans hmul h1).symm (sigmaEq_trans hmul h1).symm
    exact sigmaEq_trans hmul (sigmaEq_trans h1
      (sigmaEq_trans h2 (sigmaEq_trans h3 (sigmaEq_trans h4 (sigmaEq_trans h5 h6)))))

/-- Deleting squared prefix: `(sqList l ++ r).toTerm ≤_Σ r.toTerm` when `r ≠ []`. -/
theorem sigmaLe_sqList_prefix (l r : List α) (hr : r ≠ []) :
    SigmaLe (FreeSemigroup.ofList (sqList l ++ r) (List.append_ne_nil_of_right_ne_nil _ hr)).toTerm
      (FreeSemigroup.ofList r hr).toTerm := by
  cases l with
  | nil =>
    have heq : FreeSemigroup.ofList (sqList [] ++ r) (List.append_ne_nil_of_right_ne_nil _ hr) =
        FreeSemigroup.ofList r hr := FreeSemigroup.toList_injective rfl
    rw [heq]
  | cons a t =>
    let wsq := wordSq ⟨a, t⟩
    let wr := FreeSemigroup.ofList r hr
    have heq : FreeSemigroup.ofList (sqList (a :: t) ++ r)
        (List.append_ne_nil_of_right_ne_nil _ hr) = wsq * wr := by
      refine FreeSemigroup.toList_injective ?_
      rw [FreeSemigroup.toList_ofList, FreeSemigroup.toList_mul, toList_wordSq,
        FreeSemigroup.toList_ofList]
      rfl
    rw [heq]
    have h1 : SigmaEq (wsq * wr).toTerm (mulTerm (powSuccTerm wsq.toTerm 1) wr.toTerm) :=
      sigmaEq_trans (sigmaEq_toTerm_mul wsq wr)
        (sigmaEq_mul (sigmaEq_wordSq_self_sq ⟨a, t⟩) (sigmaEq_refl wr.toTerm))
    exact sigmaLe_congr h1.symm (sigmaEq_refl _) (sigmaLe_deletingSquaresLeft wr.toTerm wsq.toTerm)

/-- Deleting squared suffix: `(l ++ sqList r).toTerm ≤_Σ l.toTerm` when `l ≠ []`. -/
theorem sigmaLe_sqList_suffix (l r : List α) (hl : l ≠ []) :
    SigmaLe (FreeSemigroup.ofList (l ++ sqList r) (List.append_ne_nil_of_left_ne_nil hl _)).toTerm
      (FreeSemigroup.ofList l hl).toTerm := by
  cases r with
  | nil =>
    have heq : FreeSemigroup.ofList (l ++ sqList [] : List α)
        (List.append_ne_nil_of_left_ne_nil hl _) = FreeSemigroup.ofList l hl :=
      FreeSemigroup.toList_injective (by simp)
    rw [heq]
  | cons a t =>
    let wl := FreeSemigroup.ofList l hl
    let wsq := wordSq ⟨a, t⟩
    have heq : FreeSemigroup.ofList (l ++ sqList (a :: t))
        (List.append_ne_nil_of_left_ne_nil hl _) = wl * wsq := by
      refine FreeSemigroup.toList_injective ?_
      rw [FreeSemigroup.toList_ofList, FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList,
        toList_wordSq]
      rfl
    rw [heq]
    have h1 : SigmaEq (wl * wsq).toTerm (mulTerm wl.toTerm (powSuccTerm wsq.toTerm 1)) :=
      sigmaEq_trans (sigmaEq_toTerm_mul wl wsq)
        (sigmaEq_mul (sigmaEq_refl wl.toTerm) (sigmaEq_wordSq_self_sq ⟨a, t⟩))
    exact sigmaLe_congr h1.symm (sigmaEq_refl _) (sigmaLe_deletingSquaresRight wl.toTerm wsq.toTerm)

/-- Deleting squared middle factor: `(l ++ sqList m ++ r).toTerm ≤_Σ (l ++ r).toTerm` when
`l ≠ []` and `r ≠ []`. -/
theorem sigmaLe_sqList_infix (l m r : List α) (hl : l ≠ []) (hr : r ≠ []) :
    SigmaLe (FreeSemigroup.ofList (l ++ sqList m ++ r) (by simp [hl])).toTerm
      (FreeSemigroup.ofList (l ++ r) (List.append_ne_nil_of_left_ne_nil hl r)).toTerm := by
  cases m with
  | nil =>
    have heq : FreeSemigroup.ofList (l ++ sqList [] ++ r) (by simp [hl]) =
        FreeSemigroup.ofList (l ++ r) (List.append_ne_nil_of_left_ne_nil hl r) :=
      FreeSemigroup.toList_injective (by simp)
    rw [heq]
  | cons a t =>
    let wl := FreeSemigroup.ofList l hl
    let wsq := wordSq ⟨a, t⟩
    let wr := FreeSemigroup.ofList r hr
    have heq_l : FreeSemigroup.ofList (l ++ sqList (a :: t))
        (List.append_ne_nil_of_left_ne_nil hl _) = wl * wsq := by
      refine FreeSemigroup.toList_injective ?_
      rw [FreeSemigroup.toList_ofList, FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList,
        toList_wordSq]
      rfl
    have heq1 : FreeSemigroup.ofList (l ++ sqList (a :: t) ++ r) (by simp [hl]) =
        (wl * wsq) * wr := by
      refine FreeSemigroup.toList_injective ?_
      rw [FreeSemigroup.toList_ofList, FreeSemigroup.toList_mul, FreeSemigroup.toList_mul,
        FreeSemigroup.toList_ofList, toList_wordSq, FreeSemigroup.toList_ofList]
      rfl
    have heq2 : FreeSemigroup.ofList (l ++ r) (List.append_ne_nil_of_left_ne_nil hl r) =
        wl * wr := by
      refine FreeSemigroup.toList_injective ?_
      rw [FreeSemigroup.toList_ofList, FreeSemigroup.toList_mul, FreeSemigroup.toList_ofList,
        FreeSemigroup.toList_ofList]
    rw [heq1, heq2]
    have hstep : SigmaLe (mulTerm (wl * wsq).toTerm wr.toTerm) (mulTerm wl.toTerm wr.toTerm) :=
      heq_l ▸ sigmaLe_mul_right (sigmaLe_sqList_suffix l (a :: t) hl) wr.toTerm
    exact sigmaLe_congr (sigmaEq_toTerm_mul (wl * wsq) wr).symm
      (sigmaEq_toTerm_mul wl wr).symm hstep

end Calculus

end Papers.arxiv_2305_17466
