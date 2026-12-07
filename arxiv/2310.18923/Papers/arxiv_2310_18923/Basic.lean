module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédérique Bassino, Cyril Nicaud, Pascal
   Weil, "Random Generation of Subgroups of the Modular Group with a Fixed Isomorphism Type",
   arXiv:2310.18923, https://arxiv.org/abs/2310.18923v2, DOI: https://doi.org/10.37236/12559.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import PaperLib.NumberTheory.Modular.FreeProduct

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.NumberTheory.Modular.Relations

/-!
# Basic Definitions for Subgroups of the Modular Group

Core algebraic and graph-theoretic definitions for Bassino, Nicaud, and Weil, *Random Generation
of Subgroups of the Modular Group with a Fixed Isomorphism Type* (`arXiv:2310.18923`).

## Main declarations

- `genA`, `genB`: the order-2 and order-3 generators $a = S$ and $b = TS$ of `PSL(2, ℤ)`.
- `Letter`, `evalWord`, `invWord`, `IsGeodesic`, `geodesicEquiv`: geodesic representatives in
  `PSL(2, ℤ)`.
- `CombType`, `IsomType`, `ModelGroup`, `HasIsomType`, `HasIsomType.unique`: combinatorial and
  isomorphism types of finitely generated subgroups of `PSL(2, ℤ)`.
- `PSLGraph`, `PSLGraph.IsReduced`, `PSLGraph.IsCyclicallyReduced`, `PSLGraph.Iso`,
  `PSLGraph.RootedIso`, `PSLGraph.combType`: edge-labeled Stallings-type graphs.
-/

namespace Papers.arxiv_2310_18923

public section

open scoped MatrixGroups

/-! ### Generators and Geodesic Normal Forms of `PSL(2, ℤ)` -/

/-- The order-2 generator $a = S$ of `PSL(2, ℤ)`. -/
def genA : PSL(2, ℤ) :=
  (ModularGroup.S : PSL(2, ℤ))

/-- The order-3 generator $b = TS$ of `PSL(2, ℤ)`. -/
def genB : PSL(2, ℤ) :=
  (ModularGroup.T : PSL(2, ℤ)) * (ModularGroup.S : PSL(2, ℤ))

theorem genA_def : genA = (ModularGroup.S : PSL(2, ℤ)) := by rfl

theorem genB_def : genB = (ModularGroup.T : PSL(2, ℤ)) * (ModularGroup.S : PSL(2, ℤ)) := by rfl

@[simp]
theorem genA_sq : genA ^ 2 = 1 :=
  TauCeti.ModularGroup.coe_S_sq

@[simp]
theorem genA_mul_self : genA * genA = 1 := by
  rw [← sq, genA_sq]

@[simp]
theorem genA_inv : genA⁻¹ = genA :=
  TauCeti.ModularGroup.coe_S_inv

@[simp]
theorem genB_cube : genB ^ 3 = 1 :=
  TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three

@[simp]
theorem genB_inv : genB⁻¹ = genB ^ 2 :=
  TauCeti.ModularGroup.coe_T_mul_coe_S_inv

@[simp]
theorem genB_sq_inv : (genB ^ 2)⁻¹ = genB :=
  TauCeti.ModularGroup.coe_T_mul_coe_S_sq_inv

theorem genA_ne_one : genA ≠ 1 := by
  intro h
  have ho := TauCeti.ModularGroup.orderOf_coe_S
  rw [show (ModularGroup.S : PSL(2, ℤ)) = genA from rfl, h, orderOf_one] at ho
  omega

theorem genB_ne_one : genB ≠ 1 := by
  intro h
  have h1 : ModularGroup.psl2zCoprodEquiv.symm genB =
      Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3)) :=
    ModularGroup.psl2zCoprodEquiv_symm_coe_T_mul_coe_S
  rw [h, map_one] at h1
  have h2 := congr_arg Monoid.Coprod.snd h1.symm
  simp only [Monoid.Coprod.snd_apply_inr, map_one] at h2
  exact absurd (congr_arg Multiplicative.toAdd h2) (by decide)

theorem genB_sq_ne_one : genB ^ 2 ≠ 1 := by
  intro h
  have h1 : genB = 1 := by rw [← genB_sq_inv, h, inv_one]
  exact genB_ne_one h1

theorem genB_ne_genB_inv : genB ≠ genB⁻¹ := by
  intro h
  have h1 : genB ^ 2 = 1 := by
    calc genB ^ 2 = genB * genB := sq genB
      _ = genB * genB⁻¹ := by rw [← h]
      _ = 1 := mul_inv_cancel genB
  exact genB_sq_ne_one h1

/-- Letters of the alphabet $\{a, b, b^{-1}\}$ for geodesic representatives in `PSL(2, ℤ)`. -/
inductive Letter : Type
  | a
  | b
  | bInv
  deriving DecidableEq, Repr

/-- Inversion on the alphabet $\{a, b, b^{-1}\}$. -/
def Letter.inv : Letter → Letter
  | .a => .a
  | .b => .bInv
  | .bInv => .b

@[simp] theorem Letter.inv_a : Letter.a.inv = .a := by rfl
@[simp] theorem Letter.inv_b : Letter.b.inv = .bInv := by rfl
@[simp] theorem Letter.inv_bInv : Letter.bInv.inv = .b := by rfl

@[simp]
theorem Letter.inv_inv (l : Letter) : l.inv.inv = l := by
  cases l <;> rfl

/-- Whether a letter is $a$ (as opposed to $b$ or $b^{-1}$). -/
def Letter.isA : Letter → Bool
  | .a => true
  | .b => false
  | .bInv => false

@[simp] theorem Letter.isA_a : Letter.a.isA = true := by rfl
@[simp] theorem Letter.isA_b : Letter.b.isA = false := by rfl
@[simp] theorem Letter.isA_bInv : Letter.bInv.isA = false := by rfl

@[simp]
theorem Letter.isA_inv (l : Letter) : l.inv.isA = l.isA := by
  cases l <;> rfl

/-- Evaluation of a letter in `PSL(2, ℤ)`. -/
def evalLetter : Letter → PSL(2, ℤ)
  | .a => genA
  | .b => genB
  | .bInv => genB⁻¹

@[simp] theorem evalLetter_a : evalLetter .a = genA := by rfl
@[simp] theorem evalLetter_b : evalLetter .b = genB := by rfl
@[simp] theorem evalLetter_bInv : evalLetter .bInv = genB⁻¹ := by rfl

@[simp]
theorem evalLetter_inv (l : Letter) : evalLetter l.inv = (evalLetter l)⁻¹ := by
  cases l <;> simp

/-- Evaluation of a word over $\{a, b, b^{-1}\}$ in `PSL(2, ℤ)`. -/
def evalWord (w : List Letter) : PSL(2, ℤ) :=
  (w.map evalLetter).prod

@[simp] theorem evalWord_nil : evalWord [] = 1 := by rfl
@[simp] theorem evalWord_cons (l : Letter) (w : List Letter) :
    evalWord (l :: w) = evalLetter l * evalWord w := by rfl

@[simp]
theorem evalWord_append (w₁ w₂ : List Letter) :
    evalWord (w₁ ++ w₂) = evalWord w₁ * evalWord w₂ := by
  simp [evalWord]

/-- Inverse of a word over $\{a, b, b^{-1}\}$. -/
def invWord (w : List Letter) : List Letter :=
  (w.map Letter.inv).reverse

@[simp] theorem invWord_nil : invWord [] = [] := by rfl
@[simp] theorem invWord_cons (l : Letter) (w : List Letter) :
    invWord (l :: w) = invWord w ++ [l.inv] := by
  simp [invWord]

@[simp]
theorem invWord_append (w₁ w₂ : List Letter) :
    invWord (w₁ ++ w₂) = invWord w₂ ++ invWord w₁ := by
  simp [invWord]

@[simp]
theorem invWord_invWord (w : List Letter) : invWord (invWord w) = w := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [ih]

@[simp]
theorem evalWord_invWord (w : List Letter) : evalWord (invWord w) = (evalWord w)⁻¹ := by
  induction w with
  | nil => simp
  | cons l w ih => simp [ih, mul_inv_rev]

/-- A word over $\{a, b, b^{-1}\}$ is geodesic iff it alternates $a$ and $\{b, b^{-1}\}$. -/
def IsGeodesic (w : List Letter) : Prop :=
  w.IsChain (fun x y ↦ x.isA ≠ y.isA)

theorem isGeodesic_def (w : List Letter) :
    IsGeodesic w ↔ w.IsChain (fun x y ↦ x.isA ≠ y.isA) := Iff.rfl

@[simp] theorem isGeodesic_nil : IsGeodesic [] := List.isChain_nil
@[simp] theorem isGeodesic_singleton (l : Letter) : IsGeodesic [l] := List.isChain_singleton l

theorem isGeodesic_cons_cons {x y : Letter} {w : List Letter} :
    IsGeodesic (x :: y :: w) ↔ x.isA ≠ y.isA ∧ IsGeodesic (y :: w) :=
  List.isChain_cons_cons

theorem IsGeodesic.invWord {w : List Letter} (hw : IsGeodesic w) : IsGeodesic (invWord w) := by
  induction w with
  | nil => exact isGeodesic_nil
  | cons l w ih =>
    cases w with
    | nil => simp
    | cons m t =>
      rw [isGeodesic_cons_cons] at hw
      have ht := ih hw.2
      rw [invWord_cons] at ht
      rw [invWord_cons, invWord_cons, List.append_assoc]
      refine List.IsChain.append (List.isChain_append.mp ht).1 ?_ ?_
      · simp only [List.singleton_append, List.isChain_cons_cons]
        exact ⟨by simpa using hw.1.symm, List.isChain_singleton _⟩
      · intro x hx y hy
        simp only [List.singleton_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        exact (List.isChain_append.mp ht).2.2 x hx m.inv rfl

private abbrev ModularFactor (b : Bool) : Type :=
  Bool.rec (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) b

private instance instDecidableEqModularFactor : ∀ b : Bool, DecidableEq (ModularFactor b)
  | false => inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))
  | true => inferInstanceAs (DecidableEq (Multiplicative (ZMod 3)))

private def letterToSigma : Letter → Σ b : Bool, ModularFactor b
  | .a => ⟨false, Multiplicative.ofAdd (1 : ZMod 2)⟩
  | .b => ⟨true, Multiplicative.ofAdd (1 : ZMod 3)⟩
  | .bInv => ⟨true, Multiplicative.ofAdd (2 : ZMod 3)⟩

private def sigmaToLetter : (s : Σ b : Bool, ModularFactor b) → s.2 ≠ 1 → Letter
  | ⟨false, _⟩, _ => .a
  | ⟨true, x⟩, _ => if Multiplicative.toAdd x = 1 then .b else .bInv

private lemma letterToSigma_ne_one (l : Letter) : (letterToSigma l).2 ≠ 1 := by
  cases l with
  | a => exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1)
  | b => exact (by decide : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1)
  | bInv => exact (by decide : Multiplicative.ofAdd (2 : ZMod 3) ≠ 1)

private lemma letterToSigma_fst (l : Letter) : (letterToSigma l).1 = !l.isA := by
  cases l <;> rfl

private lemma sigmaToLetter_letterToSigma (l : Letter) :
    sigmaToLetter (letterToSigma l) (letterToSigma_ne_one l) = l := by
  cases l <;> rfl

private lemma letterToSigma_sigmaToLetter (s : Σ b : Bool, ModularFactor b) (hs : s.2 ≠ 1) :
    letterToSigma (sigmaToLetter s hs) = s := by
  rcases s with ⟨b, x⟩
  cases b with
  | false =>
    change (⟨false, Multiplicative.ofAdd (1 : ZMod 2)⟩ : Σ b : Bool, ModularFactor b) = ⟨false, x⟩
    congr 1
    have hx : Multiplicative.toAdd x ≠ (0 : ZMod 2) :=
      fun h ↦ hs (by simpa using congr_arg Multiplicative.ofAdd h)
    have h1 : Multiplicative.toAdd x = 1 := by
      have hv : (Multiplicative.toAdd x).val < 2 := ZMod.val_lt _
      interval_cases hval : (Multiplicative.toAdd x).val
      · exfalso
        exact hx (by rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hval]; rfl)
      · rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hval]; rfl
    simpa using congr_arg Multiplicative.ofAdd h1.symm
  | true =>
    dsimp [sigmaToLetter]
    by_cases h1 : Multiplicative.toAdd x = 1
    · simp only [h1, ↓reduceIte]
      change (⟨true, Multiplicative.ofAdd (1 : ZMod 3)⟩ : Σ b : Bool, ModularFactor b) = ⟨true, x⟩
      congr 1
      simpa using congr_arg Multiplicative.ofAdd h1.symm
    · simp only [h1, ↓reduceIte]
      change (⟨true, Multiplicative.ofAdd (2 : ZMod 3)⟩ : Σ b : Bool, ModularFactor b) = ⟨true, x⟩
      congr 1
      have hx : Multiplicative.toAdd x ≠ (0 : ZMod 3) :=
        fun h ↦ hs (by simpa using congr_arg Multiplicative.ofAdd h)
      have h2 : Multiplicative.toAdd x = 2 := by
        have hv : (Multiplicative.toAdd x).val < 3 := ZMod.val_lt _
        interval_cases hval : (Multiplicative.toAdd x).val
        · exfalso
          exact hx (by rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hval]; rfl)
        · exfalso
          exact h1 (by rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hval]; rfl)
        · rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x), hval]; rfl
      simpa using congr_arg Multiplicative.ofAdd h2.symm

private lemma sigmaToLetter_isA (s : Σ b : Bool, ModularFactor b) (hs : s.2 ≠ 1) :
    (sigmaToLetter s hs).isA = !s.1 := by
  rcases s with ⟨b, x⟩
  cases b with
  | false => rfl
  | true =>
    dsimp [sigmaToLetter]
    split_ifs <;> rfl

private noncomputable def psl2zToCoprodI : PSL(2, ℤ) ≃* Monoid.CoprodI ModularFactor :=
  ModularGroup.psl2zCoprodEquiv.symm.trans
    (Monoid.coprodBoolEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))).symm

private lemma psl2zToCoprodI_symm_of (l : Letter) :
    psl2zToCoprodI.symm (Monoid.CoprodI.of (letterToSigma l).2) = evalLetter l := by
  cases l with
  | a =>
    change ModularGroup.psl2zCoprodEquiv
      (Monoid.coprodBoolEquiv _ _
        (Monoid.CoprodI.of (M := ModularFactor) (i := false) (Multiplicative.ofAdd (1 : ZMod 2)))) =
      genA
    rw [Monoid.coprodBoolEquiv_apply_of_false, ModularGroup.psl2zCoprodEquiv_inl]
    have hv : ZMod.val (1 : ZMod 2) = 1 := by decide
    simp [genA_def, hv]
  | b =>
    change ModularGroup.psl2zCoprodEquiv
      (Monoid.coprodBoolEquiv _ _
        (Monoid.CoprodI.of (M := ModularFactor) (i := true) (Multiplicative.ofAdd (1 : ZMod 3)))) =
      genB
    rw [Monoid.coprodBoolEquiv_apply_of_true, ModularGroup.psl2zCoprodEquiv_inr]
    have hv : ZMod.val (1 : ZMod 3) = 1 := by decide
    simp [genB_def, hv]
  | bInv =>
    change ModularGroup.psl2zCoprodEquiv
      (Monoid.coprodBoolEquiv _ _
        (Monoid.CoprodI.of (M := ModularFactor) (i := true) (Multiplicative.ofAdd (2 : ZMod 3)))) =
      genB⁻¹
    rw [Monoid.coprodBoolEquiv_apply_of_true, ModularGroup.psl2zCoprodEquiv_inr]
    have hv : ZMod.val (2 : ZMod 3) = 2 := by decide
    rw [toAdd_ofAdd, hv, ← genB_def, genB_inv]

private lemma wordToGeod_isChain :
    ∀ (L : List (Σ b : Bool, ModularFactor b))
      (hne : ∀ s ∈ L, s.2 ≠ 1),
      L.IsChain (fun l l' ↦ l.1 ≠ l'.1) →
      (L.pmap sigmaToLetter hne).IsChain (fun x y ↦ x.isA ≠ y.isA)
  | [], _, _ => List.isChain_nil
  | [_], _, _ => List.isChain_singleton _
  | x :: y :: t, hne, hc => by
    rw [List.isChain_cons_cons] at hc
    rw [List.pmap, List.pmap, List.isChain_cons_cons]
    refine ⟨?_, wordToGeod_isChain (y :: t) (fun s hs ↦ hne s (List.mem_cons_of_mem x hs)) hc.2⟩
    rw [sigmaToLetter_isA, sigmaToLetter_isA]
    exact fun h ↦ hc.1 (by simpa using h)

private def wordToGeod (w : Monoid.CoprodI.Word ModularFactor) :
    { l : List Letter // IsGeodesic l } :=
  ⟨w.toList.pmap sigmaToLetter (fun s hs ↦ w.ne_one s hs),
    wordToGeod_isChain w.toList w.ne_one w.chain_ne⟩

private def geodToWord (w : { l : List Letter // IsGeodesic l }) :
    Monoid.CoprodI.Word ModularFactor :=
  ⟨w.1.map letterToSigma,
    fun s hs ↦ by
      rcases List.mem_map.mp hs with ⟨l, _, rfl⟩
      exact letterToSigma_ne_one l,
    by
      have hc : w.1.IsChain (fun x y ↦ x.isA ≠ y.isA) := w.2
      generalize w.1 = L at hc
      induction L with
      | nil => exact List.isChain_nil
      | cons x t ih =>
        cases t with
        | nil => exact List.isChain_singleton _
        | cons y t' =>
          rw [List.isChain_cons_cons] at hc
          rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
          refine ⟨?_, ih hc.2⟩
          rw [letterToSigma_fst, letterToSigma_fst]
          exact fun h ↦ hc.1 (by simpa using h)⟩

private lemma map_pmap_sigmaToLetter :
    ∀ (L : List (Σ b : Bool, ModularFactor b)) (hne : ∀ s ∈ L, s.2 ≠ 1),
      (L.pmap sigmaToLetter hne).map letterToSigma = L
  | [], _ => rfl
  | s :: t, hne => by
    rw [List.pmap, List.map_cons, letterToSigma_sigmaToLetter,
      map_pmap_sigmaToLetter t (fun x hx ↦ hne x (List.mem_cons_of_mem s hx))]

private lemma pmap_map_letterToSigma (L : List Letter)
    (hne : ∀ s ∈ L.map letterToSigma, s.2 ≠ 1) :
    (L.map letterToSigma).pmap sigmaToLetter hne = L := by
  induction L with
  | nil => rfl
  | cons l t ih =>
    simp only [List.map_cons, List.pmap, sigmaToLetter_letterToSigma, ih]

private def wordEquivGeod :
    Monoid.CoprodI.Word ModularFactor ≃ { l : List Letter // IsGeodesic l } where
  toFun := wordToGeod
  invFun := geodToWord
  left_inv w := by
    cases w with
    | mk L hne hc =>
      apply Monoid.CoprodI.Word.ext
      exact map_pmap_sigmaToLetter L hne
  right_inv w := by
    cases w with
    | mk L hL =>
      apply Subtype.ext
      exact pmap_map_letterToSigma L _

/-- Bijection between `PSL(2, ℤ)` and its geodesic representatives over $\{a, b, b^{-1}\}$. -/
noncomputable def geodesicEquiv : PSL(2, ℤ) ≃ { w : List Letter // IsGeodesic w } :=
  psl2zToCoprodI.toEquiv.trans (Monoid.CoprodI.Word.equiv.trans wordEquivGeod)

@[simp]
theorem evalWord_geodesicEquiv (g : PSL(2, ℤ)) : evalWord (geodesicEquiv g).1 = g := by
  have hprod : ∀ w : { l : List Letter // IsGeodesic l },
      psl2zToCoprodI.symm (geodToWord w).prod = evalWord w.1 := by
    rintro ⟨L, hL⟩
    change psl2zToCoprodI.symm
      (((L.map letterToSigma).map (fun s ↦ Monoid.CoprodI.of s.2)).prod) =
      (L.map evalLetter).prod
    rw [List.map_map, map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left (fun l _ ↦ psl2zToCoprodI_symm_of l)
  have h1 := hprod (geodesicEquiv g)
  have h2 : geodToWord (geodesicEquiv g) = Monoid.CoprodI.Word.equiv (psl2zToCoprodI g) := by
    dsimp [geodesicEquiv]
    exact wordEquivGeod.left_inv _
  rw [h2] at h1
  have h3 : (Monoid.CoprodI.Word.equiv (psl2zToCoprodI g)).prod = psl2zToCoprodI g :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply (psl2zToCoprodI g)
  rw [h3, MulEquiv.symm_apply_apply] at h1
  exact h1.symm

@[simp]
theorem geodesicEquiv_evalWord (w : List Letter) (hw : IsGeodesic w) :
    geodesicEquiv (evalWord w) = ⟨w, hw⟩ := by
  apply geodesicEquiv.symm.injective
  have h1 := evalWord_geodesicEquiv (geodesicEquiv.symm ⟨w, hw⟩)
  rw [Equiv.apply_symm_apply] at h1
  rw [← h1]
  simp

theorem evalWord_inj_of_isGeodesic {w₁ w₂ : List Letter}
    (h₁ : IsGeodesic w₁) (h₂ : IsGeodesic w₂) (heq : evalWord w₁ = evalWord w₂) :
    w₁ = w₂ := by
  have := congr_arg (fun g ↦ (geodesicEquiv g).1) heq
  simpa [geodesicEquiv_evalWord w₁ h₁, geodesicEquiv_evalWord w₂ h₂] using this

/-! ### Combinatorial Types and Isomorphism Types -/

/-- Combinatorial type $(n, k_2, k_3, \ell_2, \ell_3)$ of a `PSL(2, ℤ)`-reduced graph. -/
@[ext]
structure CombType where
  /-- Number of vertices $n$. -/
  n : ℕ
  /-- Number of isolated $a$-edges $k_2$. -/
  k₂ : ℕ
  /-- Number of isolated $b$-edges $k_3$. -/
  k₃ : ℕ
  /-- Number of $a$-loops $\ell_2$. -/
  l₂ : ℕ
  /-- Number of $b$-loops $\ell_3$. -/
  l₃ : ℕ
  deriving DecidableEq, Repr

/-- Isomorphism type $(\ell_2, \ell_3, r)$ of a finitely generated subgroup of `PSL(2, ℤ)`. -/
@[ext]
structure IsomType where
  /-- Number of $\mathbb{Z}_2$ free factors $\ell_2$. -/
  l₂ : ℕ
  /-- Number of $\mathbb{Z}_3$ free factors $\ell_3$. -/
  l₃ : ℕ
  /-- Rank $r$ of the free group factor. -/
  r : ℕ
  deriving DecidableEq, Repr

/-- Indexed family of free factors for `ModelGroup σ`. -/
@[expose] def ModelFactor (σ : IsomType) : Fin σ.l₂ ⊕ Fin σ.l₃ ⊕ Unit → Type
  | .inl _ => Multiplicative (ZMod 2)
  | .inr (.inl _) => Multiplicative (ZMod 3)
  | .inr (.inr _) => FreeGroup (Fin σ.r)

instance instGroupModelFactor (σ : IsomType) :
    ∀ i, Group (ModelFactor σ i)
  | .inl _ => inferInstanceAs (Group (Multiplicative (ZMod 2)))
  | .inr (.inl _) => inferInstanceAs (Group (Multiplicative (ZMod 3)))
  | .inr (.inr _) => inferInstanceAs (Group (FreeGroup (Fin σ.r)))

/-- Canonical free product $(\ast^{\ell_2}\mathbb{Z}_2) \ast (\ast^{\ell_3}\mathbb{Z}_3) \ast F_r$
associated with an isomorphism type $\sigma = (\ell_2, \ell_3, r)$. -/
abbrev ModelGroup (σ : IsomType) : Type :=
  Monoid.CoprodI (ModelFactor σ)

/-- A subgroup $H \le \mathrm{PSL}_2(\mathbb{Z})$ has isomorphism type $\sigma = (\ell_2,\ell_3,r)$
if $H \cong (\ast^{\ell_2}\mathbb{Z}_2) \ast (\ast^{\ell_3}\mathbb{Z}_3) \ast F_r$. -/
def HasIsomType (H : Subgroup PSL(2, ℤ)) (σ : IsomType) : Prop :=
  Nonempty (H ≃* ModelGroup σ)

theorem hasIsomType_def (H : Subgroup PSL(2, ℤ)) (σ : IsomType) :
    HasIsomType H σ ↔ Nonempty (H ≃* ModelGroup σ) := Iff.rfl

private lemma card_hom_zmod_zmod (m p : ℕ) [NeZero m] [NeZero p] :
    Nat.card (Multiplicative (ZMod m) →* Multiplicative (ZMod p)) = Nat.gcd m p := by
  have e : (Multiplicative (ZMod m) →* Multiplicative (ZMod p)) ≃
      { x : ZMod p // m • x = 0 } :=
    { toFun := fun f ↦ ⟨Multiplicative.toAdd (f (Multiplicative.ofAdd (1 : ZMod m))), by
        have h1 : (Multiplicative.ofAdd (1 : ZMod m)) ^ m = 1 := by
          rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self]; rfl
        have h2 : f (Multiplicative.ofAdd (1 : ZMod m)) ^ m = 1 := by
          rw [← map_pow, h1, map_one]
        have h3 := congr_arg Multiplicative.toAdd h2
        rw [toAdd_pow, toAdd_one] at h3
        exact h3⟩
      invFun := fun x ↦
        ModularGroup.cyclicZModHom m (Multiplicative.ofAdd x.1) (by
          rw [← ofAdd_nsmul, x.2]; rfl)
      left_inv := fun f ↦ by
        apply MonoidHom.ext
        intro k
        dsimp only
        rw [ModularGroup.cyclicZModHom_apply]
        simp only [ofAdd_toAdd]
        rw [← map_pow]
        congr 1
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        rfl
      right_inv := fun x ↦ by
        apply Subtype.ext
        dsimp only
        rw [ModularGroup.cyclicZModHom_apply]
        simp only [toAdd_pow, toAdd_ofAdd]
        by_cases hm : m = 1
        · subst hm
          have hx : x.1 = 0 := by simpa using x.2
          simp [hx]
        · have : Fact (1 < m) := ⟨by have := NeZero.ne m; omega⟩
          simp [ZMod.val_one] }
  rw [Nat.card_congr e]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let g := Nat.gcd m p
  have hdiv : g ∣ p := Nat.gcd_dvd_right m p
  let q := p / g
  have hq : q * g = p := Nat.div_mul_cancel hdiv
  have hq_pos : 0 < q := by
    by_contra h
    push Not at h
    have hq0 : q = 0 := Nat.le_zero.mp h
    rw [hq0, zero_mul] at hq
    omega
  have e2 : { x : ZMod p // m • x = 0 } ≃ Fin g :=
    { toFun := fun x ↦ ⟨x.1.val / q, by
        have hxlt : x.1.val < q * g := hq.symm ▸ ZMod.val_lt x.1
        exact Nat.div_lt_of_lt_mul hxlt⟩
      invFun := fun i ↦ ⟨((i.1 * q : ℕ) : ZMod p), by
        rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
        have hdm : g ∣ m := Nat.gcd_dvd_left m p
        rcases hdm with ⟨k, hk⟩
        refine ⟨k * i.1, ?_⟩
        calc m * (i.1 * q) = (g * k) * (i.1 * q) := by rw [hk]
          _ = (q * g) * (k * i.1) := by ring
          _ = p * (k * i.1) := by rw [hq]⟩
      left_inv := fun x ↦ by
        ext
        dsimp only
        have hx : p ∣ m * x.1.val := by
          have h1 := x.2
          rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x.1, ← Nat.cast_mul,
            ZMod.natCast_eq_zero_iff] at h1
          exact h1
        have hqdvd : q ∣ x.1.val := by
          have hcop : Nat.Coprime (m / g) q := by
            simpa [g, q] using Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right m hp)
          have h1 : q * g ∣ (m / g) * g * x.1.val := by
            rw [hq, Nat.div_mul_cancel (Nat.gcd_dvd_left m p)]
            exact hx
          have h2 : q ∣ (m / g) * x.1.val := by
            have hgpos : 0 < g := Nat.gcd_pos_of_pos_right m hp
            rw [mul_assoc, mul_comm g, ← mul_assoc] at h1
            exact (Nat.mul_dvd_mul_iff_right hgpos).mp (by simpa [mul_assoc] using h1)
          exact hcop.symm.dvd_of_dvd_mul_left h2
        rw [Nat.div_mul_cancel hqdvd, ZMod.natCast_zmod_val]
      right_inv := fun i ↦ by
        ext
        dsimp only
        have hlt : i.1 * q < p := by
          calc i.1 * q < g * q := Nat.mul_lt_mul_of_pos_right i.2 hq_pos
            _ = p := by rw [mul_comm, hq]
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hq_pos] }
  rw [Nat.card_congr e2, Nat.card_fin]

private lemma card_hom_modelGroup_zmod (σ : IsomType) (p : ℕ) [NeZero p] :
    Nat.card (ModelGroup σ →* Multiplicative (ZMod p)) =
      (Nat.gcd 2 p) ^ σ.l₂ * (Nat.gcd 3 p) ^ σ.l₃ * p ^ σ.r := by
  have e1 : (ModelGroup σ →* Multiplicative (ZMod p)) ≃
      ∀ i, ModelFactor σ i →* Multiplicative (ZMod p) :=
    Monoid.CoprodI.lift.symm
  rw [Nat.card_congr e1]
  have e2 : (∀ i, ModelFactor σ i →* Multiplicative (ZMod p)) ≃
      (Fin σ.l₂ → (Multiplicative (ZMod 2) →* Multiplicative (ZMod p))) ×
      (Fin σ.l₃ → (Multiplicative (ZMod 3) →* Multiplicative (ZMod p))) ×
      (FreeGroup (Fin σ.r) →* Multiplicative (ZMod p)) :=
    { toFun := fun f ↦ (fun i ↦ f (.inl i), fun j ↦ f (.inr (.inl j)), f (.inr (.inr ())))
      invFun := fun ⟨f₂, f₃, fr⟩ i ↦ match i with
        | .inl i => f₂ i
        | .inr (.inl j) => f₃ j
        | .inr (.inr ()) => fr
      left_inv := fun f ↦ by
        funext i
        rcases i with i | j | ⟨⟩ <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr e2, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, card_hom_zmod_zmod 2 p, card_hom_zmod_zmod 3 p]
  have e3 : (FreeGroup (Fin σ.r) →* Multiplicative (ZMod p)) ≃
      (Fin σ.r → Multiplicative (ZMod p)) := FreeGroup.lift.symm
  rw [Nat.card_congr e3, Nat.card_fun, Nat.card_fin]
  have hp : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hp, mul_assoc]

/-- The isomorphism type of a subgroup of `PSL(2, ℤ)` is uniquely determined. -/
theorem HasIsomType.unique {H : Subgroup PSL(2, ℤ)} {σ₁ σ₂ : IsomType}
    (h₁ : HasIsomType H σ₁) (h₂ : HasIsomType H σ₂) : σ₁ = σ₂ := by
  rcases h₁ with ⟨e₁⟩
  rcases h₂ with ⟨e₂⟩
  have e : ModelGroup σ₁ ≃* ModelGroup σ₂ := e₁.symm.trans e₂
  have hcard : ∀ (p : ℕ) [NeZero p],
      (Nat.gcd 2 p) ^ σ₁.l₂ * (Nat.gcd 3 p) ^ σ₁.l₃ * p ^ σ₁.r =
      (Nat.gcd 2 p) ^ σ₂.l₂ * (Nat.gcd 3 p) ^ σ₂.l₃ * p ^ σ₂.r := by
    intro p _
    rw [← card_hom_modelGroup_zmod σ₁ p, ← card_hom_modelGroup_zmod σ₂ p]
    exact Nat.card_congr
      { toFun := fun f ↦ f.comp e.symm.toMonoidHom
        invFun := fun g ↦ g.comp e.toMonoidHom
        left_inv := fun f ↦ by ext x; simp
        right_inv := fun g ↦ by ext x; simp }
  have h5 := hcard 5
  have h2 := hcard 2
  have h3 := hcard 3
  simp only [show Nat.gcd 2 5 = 1 by decide, show Nat.gcd 3 5 = 1 by decide,
    one_pow, one_mul] at h5
  have hr : σ₁.r = σ₂.r := Nat.pow_right_injective (by norm_num) h5
  simp only [show Nat.gcd 2 2 = 2 by decide, show Nat.gcd 3 2 = 1 by decide,
    one_pow, mul_one, hr, ← pow_add] at h2
  have hl2 : σ₁.l₂ = σ₂.l₂ := by
    have := Nat.pow_right_injective (by norm_num) h2
    omega
  simp only [show Nat.gcd 2 3 = 1 by decide, show Nat.gcd 3 3 = 3 by decide,
    one_pow, one_mul, hr, ← pow_add] at h3
  have hl3 : σ₁.l₃ = σ₂.l₃ := by
    have := Nat.pow_right_injective (by norm_num) h3
    omega
  ext <;> assumption

/-! ### Edge-Labeled Graphs for Subgroups of `PSL(2, ℤ)` -/

/-- An edge-labeled graph whose $a$-edges form a partial involution and whose $b$-edges form a
partial injective map closed under completing 2-edge $b$-paths into $b$-triangles. -/
@[ext]
structure PSLGraph (V : Type*) where
  /-- Partial involution of $a$-edges. -/
  aEdge : V → Option V
  /-- Partial injective map of directed $b$-edges. -/
  bEdge : V → Option V
  /-- $a$-edges are undirected (symmetric). -/
  aEdge_symm : ∀ {u v}, aEdge u = some v → aEdge v = some u
  /-- $b$-edges are injective. -/
  bEdge_inj : ∀ {u₁ u₂ v}, bEdge u₁ = some v → bEdge u₂ = some v → u₁ = u₂
  /-- Two consecutive $b$-edges close to a $b$-triangle. -/
  bEdge_tri : ∀ {u v w}, bEdge u = some v → bEdge v = some w → bEdge w = some u

namespace PSLGraph

variable {V V₁ V₂ : Type*}

/-- Undirected adjacency in a `PSLGraph` (ignoring edge labels and orientations). -/
def Adj (Γ : PSLGraph V) (u v : V) : Prop :=
  Γ.aEdge u = some v ∨ Γ.bEdge u = some v ∨ Γ.bEdge v = some u

theorem adj_def (Γ : PSLGraph V) (u v : V) :
    Γ.Adj u v ↔ Γ.aEdge u = some v ∨ Γ.bEdge u = some v ∨ Γ.bEdge v = some u := Iff.rfl

theorem Adj.symm {Γ : PSLGraph V} {u v : V} (h : Γ.Adj u v) : Γ.Adj v u := by
  rcases h with h | h | h
  · exact Or.inl (Γ.aEdge_symm h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

/-- Connectivity of a `PSLGraph` (nonempty and path-connected). -/
def IsConnected (Γ : PSLGraph V) : Prop :=
  Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen Γ.Adj u v

theorem isConnected_iff (Γ : PSLGraph V) :
    Γ.IsConnected ↔ Nonempty V ∧ ∀ u v : V, Relation.ReflTransGen Γ.Adj u v := Iff.rfl

/-- Vertex $v$ is incident to an $a$-edge. -/
def HasA (Γ : PSLGraph V) (v : V) : Prop :=
  (Γ.aEdge v).isSome

theorem hasA_iff (Γ : PSLGraph V) (v : V) : Γ.HasA v ↔ (Γ.aEdge v).isSome := Iff.rfl

/-- Vertex $v$ is incident to a $b$-edge (incoming or outgoing). -/
def HasB (Γ : PSLGraph V) (v : V) : Prop :=
  (Γ.bEdge v).isSome ∨ ∃ u : V, Γ.bEdge u = some v

theorem hasB_iff (Γ : PSLGraph V) (v : V) :
    Γ.HasB v ↔ (Γ.bEdge v).isSome ∨ ∃ u : V, Γ.bEdge u = some v := Iff.rfl

/-- Vertex $v$ carries an $a$-loop. -/
def IsALoop (Γ : PSLGraph V) (v : V) : Prop :=
  Γ.aEdge v = some v

theorem isALoop_iff (Γ : PSLGraph V) (v : V) : Γ.IsALoop v ↔ Γ.aEdge v = some v := Iff.rfl

/-- Vertices $u, v$ are joined by an isolated $a$-edge. -/
def IsIsolatedA (Γ : PSLGraph V) (u v : V) : Prop :=
  u ≠ v ∧ Γ.aEdge u = some v

theorem isIsolatedA_iff (Γ : PSLGraph V) (u v : V) :
    Γ.IsIsolatedA u v ↔ u ≠ v ∧ Γ.aEdge u = some v := Iff.rfl

/-- Vertex $v$ carries a $b$-loop. -/
def IsBLoop (Γ : PSLGraph V) (v : V) : Prop :=
  Γ.bEdge v = some v

theorem isBLoop_iff (Γ : PSLGraph V) (v : V) : Γ.IsBLoop v ↔ Γ.bEdge v = some v := Iff.rfl

/-- Directed edge $u \xrightarrow{b} v$ is an isolated $b$-edge. -/
def IsIsolatedB (Γ : PSLGraph V) (u v : V) : Prop :=
  u ≠ v ∧ Γ.bEdge u = some v ∧ Γ.bEdge v = none

theorem isIsolatedB_iff (Γ : PSLGraph V) (u v : V) :
    Γ.IsIsolatedB u v ↔ u ≠ v ∧ Γ.bEdge u = some v ∧ Γ.bEdge v = none := Iff.rfl

/-- Vertex $v$ lies on a $b$-triangle. -/
def IsOnBTriangle (Γ : PSLGraph V) (v : V) : Prop :=
  ∃ w w', v ≠ w ∧ w ≠ w' ∧ w' ≠ v ∧
    Γ.bEdge v = some w ∧ Γ.bEdge w = some w' ∧ Γ.bEdge w' = some v

theorem isOnBTriangle_iff (Γ : PSLGraph V) (v : V) :
    Γ.IsOnBTriangle v ↔ ∃ w w', v ≠ w ∧ w ≠ w' ∧ w' ≠ v ∧
      Γ.bEdge v = some w ∧ Γ.bEdge w = some w' ∧ Γ.bEdge w' = some v := Iff.rfl

/-- Every `bEdge u = some v` is a $b$-loop, an isolated $b$-edge, or part of a $b$-triangle. -/
theorem bEdge_trichotomy (Γ : PSLGraph V) {u v : V} (h : Γ.bEdge u = some v) :
    (u = v ∧ Γ.IsBLoop u) ∨ Γ.IsIsolatedB u v ∨
      (∃ w, u ≠ v ∧ v ≠ w ∧ w ≠ u ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = some u) := by
  by_cases huv : u = v
  · subst huv
    exact Or.inl ⟨rfl, h⟩
  · cases hbv : Γ.bEdge v with
    | none => exact Or.inr (Or.inl ⟨huv, h, hbv⟩)
    | some w =>
      have hwu : Γ.bEdge w = some u := Γ.bEdge_tri h hbv
      have hvw : v ≠ w := by
        intro hEq
        subst hEq
        exact huv (Γ.bEdge_inj h hbv)
      have hwu_ne : w ≠ u := by
        intro hEq
        rw [hEq] at hbv hwu
        exact huv (Option.some.inj (h.symm.trans hwu)).symm
      exact Or.inr (Or.inr ⟨w, huv, hvw, hwu_ne, rfl, hwu⟩)

/-- A `PSLGraph` is `PSL(2, ℤ)`-reduced with respect to `root` iff it is connected and every
non-root vertex is incident to both an $a$-edge and a $b$-edge. -/
def IsReduced (Γ : PSLGraph V) (root : V) : Prop :=
  Γ.IsConnected ∧ ∀ v : V, v ≠ root → Γ.HasA v ∧ Γ.HasB v

theorem isReduced_iff (Γ : PSLGraph V) (root : V) :
    Γ.IsReduced root ↔ Γ.IsConnected ∧ ∀ v : V, v ≠ root → Γ.HasA v ∧ Γ.HasB v := Iff.rfl

/-- A `PSLGraph` is `PSL(2, ℤ)`-cyclically reduced iff it is connected and every vertex is
incident to both an $a$-edge and a $b$-edge. -/
def IsCyclicallyReduced (Γ : PSLGraph V) : Prop :=
  Γ.IsConnected ∧ ∀ v : V, Γ.HasA v ∧ Γ.HasB v

theorem isCyclicallyReduced_iff (Γ : PSLGraph V) :
    Γ.IsCyclicallyReduced ↔ Γ.IsConnected ∧ ∀ v : V, Γ.HasA v ∧ Γ.HasB v := Iff.rfl

theorem IsCyclicallyReduced.isReduced {Γ : PSLGraph V} (h : Γ.IsCyclicallyReduced) (root : V) :
    Γ.IsReduced root :=
  ⟨h.1, fun v _ ↦ h.2 v⟩

/-- Follow a single letter $l \in \{a, b, b^{-1}\}$ from vertex $v$ in a `PSLGraph`. -/
noncomputable def step (Γ : PSLGraph V) (v : V) : Letter → Option V
  | .a => Γ.aEdge v
  | .b => Γ.bEdge v
  | .bInv => by
    classical
    exact if h : ∃ u, Γ.bEdge u = some v then some h.choose else none

theorem step_a (Γ : PSLGraph V) (v : V) : Γ.step v .a = Γ.aEdge v := by rfl
theorem step_b (Γ : PSLGraph V) (v : V) : Γ.step v .b = Γ.bEdge v := by rfl

theorem step_bInv_eq_some_iff (Γ : PSLGraph V) (v u : V) :
    Γ.step v .bInv = some u ↔ Γ.bEdge u = some v := by
  classical
  dsimp [step]
  split_ifs with h
  · constructor
    · intro hu
      have hEq : h.choose = u := Option.some.inj hu
      rw [← hEq]
      exact h.choose_spec
    · intro hu
      congr 1
      exact Γ.bEdge_inj h.choose_spec hu
  · constructor
    · intro hu; exact absurd hu (by simp)
    · intro hu; exact absurd ⟨u, hu⟩ h

theorem step_eq_some_inv (Γ : PSLGraph V) {u v : V} {l : Letter}
    (h : Γ.step u l = some v) : Γ.step v l.inv = some u := by
  cases l with
  | a => exact Γ.aEdge_symm h
  | b => exact (Γ.step_bInv_eq_some_iff v u).mpr h
  | bInv => exact (Γ.step_bInv_eq_some_iff u v).mp h

/-- Follow a word over $\{a, b, b^{-1}\}$ from vertex $v$ in a `PSLGraph`. -/
noncomputable def walk (Γ : PSLGraph V) (v : V) : List Letter → Option V
  | [] => some v
  | l :: w => (Γ.step v l).bind (fun u ↦ Γ.walk u w)

@[simp] theorem walk_nil (Γ : PSLGraph V) (v : V) : Γ.walk v [] = some v := by rfl

theorem walk_cons (Γ : PSLGraph V) (v : V) (l : Letter) (w : List Letter) :
    Γ.walk v (l :: w) = (Γ.step v l).bind (fun u ↦ Γ.walk u w) := by rfl

theorem walk_append (Γ : PSLGraph V) (v : V) (w₁ w₂ : List Letter) :
    Γ.walk v (w₁ ++ w₂) = (Γ.walk v w₁).bind (fun u ↦ Γ.walk u w₂) := by
  induction w₁ generalizing v with
  | nil => simp [walk]
  | cons l t ih =>
    simp only [List.cons_append, walk_cons]
    cases Γ.step v l with
    | none => rfl
    | some u => exact ih u

theorem walk_invWord (Γ : PSLGraph V) {u v : V} {w : List Letter}
    (h : Γ.walk u w = some v) : Γ.walk v (invWord w) = some u := by
  induction w generalizing u v with
  | nil =>
    simp only [walk_nil, Option.some.injEq] at h
    subst h
    simp
  | cons l t ih =>
    rw [walk_cons] at h
    cases hsl : Γ.step u l with
    | none => rw [hsl] at h; simp at h
    | some x =>
      rw [hsl, Option.bind_some] at h
      rw [invWord_cons, walk_append, ih h, Option.bind_some, walk_cons,
        Γ.step_eq_some_inv hsl, Option.bind_some, walk_nil]

/-- Unrooted isomorphism of `PSLGraph`s. -/
structure Iso (Γ₁ : PSLGraph V₁) (Γ₂ : PSLGraph V₂) where
  /-- Bijection on vertex sets. -/
  toEquiv : V₁ ≃ V₂
  /-- Compatibility with $a$-edges. -/
  map_aEdge : ∀ v, Γ₂.aEdge (toEquiv v) = (Γ₁.aEdge v).map toEquiv
  /-- Compatibility with $b$-edges. -/
  map_bEdge : ∀ v, Γ₂.bEdge (toEquiv v) = (Γ₁.bEdge v).map toEquiv

/-- Rooted isomorphism of `PSLGraph`s. -/
structure RootedIso (Γ₁ : PSLGraph V₁) (r₁ : V₁) (Γ₂ : PSLGraph V₂) (r₂ : V₂)
    extends Iso Γ₁ Γ₂ where
  /-- Preserves the base vertex. -/
  map_root : toEquiv r₁ = r₂

/-- Combinatorial type $(n, k_2, k_3, \ell_2, \ell_3)$ of a finite `PSLGraph`. -/
noncomputable def combType [Fintype V] (Γ : PSLGraph V) : CombType := by
  classical
  exact
    { n := Fintype.card V
      k₂ := (Finset.univ.filter fun v ↦ ∃ w, w ≠ v ∧ Γ.aEdge v = some w).card / 2
      k₃ := (Finset.univ.filter fun v ↦ ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none).card
      l₂ := (Finset.univ.filter fun v ↦ Γ.aEdge v = some v).card
      l₃ := (Finset.univ.filter fun v ↦ Γ.bEdge v = some v).card }

theorem combType_n [Fintype V] (Γ : PSLGraph V) : Γ.combType.n = Fintype.card V := by rfl

theorem combType_k₂ [Fintype V] (Γ : PSLGraph V) [DecidablePred fun v : V ↦
    ∃ w, w ≠ v ∧ Γ.aEdge v = some w] :
    Γ.combType.k₂ = (Finset.univ.filter fun v ↦ ∃ w, w ≠ v ∧ Γ.aEdge v = some w).card / 2 := by
  classical
  dsimp only [combType]
  congr 2; apply Finset.filter_congr_decidable

theorem combType_k₃ [Fintype V] (Γ : PSLGraph V) [DecidablePred fun v : V ↦
    ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none] :
    Γ.combType.k₃ =
      (Finset.univ.filter fun v ↦ ∃ w, w ≠ v ∧ Γ.bEdge v = some w ∧ Γ.bEdge w = none).card := by
  classical
  dsimp only [combType]
  congr 1; apply Finset.filter_congr_decidable

theorem combType_l₂ [Fintype V] (Γ : PSLGraph V) [DecidablePred fun v : V ↦ Γ.aEdge v = some v] :
    Γ.combType.l₂ = (Finset.univ.filter fun v ↦ Γ.aEdge v = some v).card := by
  classical
  dsimp only [combType]
  congr 1; apply Finset.filter_congr_decidable

theorem combType_l₃ [Fintype V] (Γ : PSLGraph V) [DecidablePred fun v : V ↦ Γ.bEdge v = some v] :
    Γ.combType.l₃ = (Finset.univ.filter fun v ↦ Γ.bEdge v = some v).card := by
  classical
  dsimp only [combType]
  congr 1; apply Finset.filter_congr_decidable

theorem Iso.combType_eq [Fintype V₁] [Fintype V₂] {Γ₁ : PSLGraph V₁} {Γ₂ : PSLGraph V₂}
    (φ : Γ₁.Iso Γ₂) : Γ₁.combType = Γ₂.combType := by
  classical
  have hcard : ∀ (p : V₁ → Prop) (q : V₂ → Prop) [DecidablePred p] [DecidablePred q],
      (∀ v, p v ↔ q (φ.toEquiv v)) →
      (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
    intro p q _ _ hpq
    refine Finset.card_bij (fun v _ ↦ φ.toEquiv v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact (hpq v).mp hv
    · intro u _ v _ h; exact φ.toEquiv.injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨φ.toEquiv.symm w, ?_, φ.toEquiv.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hpq, φ.toEquiv.apply_symm_apply]
      exact hw
  ext
  · exact Fintype.card_congr φ.toEquiv
  · dsimp [combType]
    congr 1
    refine hcard _ _ (fun v ↦ ?_)
    rw [φ.map_aEdge]
    constructor
    · rintro ⟨w, hne, hw⟩
      exact ⟨φ.toEquiv w, fun h ↦ hne (φ.toEquiv.injective h), by simp [hw]⟩
    · rintro ⟨w, hne, hw⟩
      cases ha : Γ₁.aEdge v with
      | none => rw [ha] at hw; simp at hw
      | some u =>
        rw [ha] at hw
        simp only [Option.map_some, Option.some.injEq] at hw
        exact ⟨u, fun h ↦ hne (by rw [← hw, h]), rfl⟩
  · dsimp [combType]
    refine hcard _ _ (fun v ↦ ?_)
    rw [φ.map_bEdge]
    constructor
    · rintro ⟨w, hne, hbv, hbw⟩
      refine ⟨φ.toEquiv w, fun h ↦ hne (φ.toEquiv.injective h), by simp [hbv], ?_⟩
      rw [φ.map_bEdge, hbw]; rfl
    · rintro ⟨w, hne, hbv, hbw⟩
      cases hb : Γ₁.bEdge v with
      | none => rw [hb] at hbv; simp at hbv
      | some u =>
        rw [hb] at hbv
        simp only [Option.map_some, Option.some.injEq] at hbv
        subst hbv
        rw [φ.map_bEdge] at hbw
        cases hbu : Γ₁.bEdge u with
        | none => exact ⟨u, fun h ↦ hne (congr_arg φ.toEquiv h), rfl, hbu⟩
        | some z => rw [hbu] at hbw; simp at hbw
  · dsimp [combType]
    refine hcard _ _ (fun v ↦ ?_)
    rw [φ.map_aEdge]
    cases ha : Γ₁.aEdge v with
    | none => simp
    | some u => simp [φ.toEquiv.injective.eq_iff]
  · dsimp [combType]
    refine hcard _ _ (fun v ↦ ?_)
    rw [φ.map_bEdge]
    cases hb : Γ₁.bEdge v with
    | none => simp
    | some u => simp [φ.toEquiv.injective.eq_iff]

end PSLGraph

end

end Papers.arxiv_2310_18923
