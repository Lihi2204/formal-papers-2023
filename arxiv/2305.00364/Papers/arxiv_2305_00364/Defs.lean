module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "$\phi$-$(k,n)$-absorbing
   and $\phi$-$(k,n)$-absorbing primary hyperideals in a krasner $(m,n)$-hyperring",
   arXiv:2305.00364v1, https://arxiv.org/abs/2305.00364. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.KrasnerMNConstructions
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for $\phi$-$(k, n)$-Absorbing and $\phi$-$(k, n)$-Absorbing Primary Hyperideals

This module formalizes the core definitions from Mahdi Anbarloei,
"$\phi$-$(k,n)$-absorbing and $\phi$-$(k,n)$-absorbing primary hyperideals in a Krasner
$(m,n)$-hyperring" (`arXiv:2305.00364v1`), stated over canonical `Hyperstructure` carriers for
commutative Krasner $(m, n)$-hyperrings with scalar identity `1`.

## Main declarations

- `Papers.arxiv_2305_00364.HyperidealFn`, `evalSet`, `emptyFn`, `botFn`, `IsReductionFn`,
  `phiRadical`, `projIdeal`, `piFn`, `quotientFn`, `IsPhiHom`: hyperideal-valued maps
  $\phi : \mathcal{HI}(R) \to \mathcal{HI}(R) \cup \{\varnothing\}$, reduction functions,
  product and quotient induced maps, and $\phi_1$-$\phi_2$-homomorphisms.
- `Papers.arxiv_2305_00364.firstSub`, `IsAbsorbing`, `IsAbsorbingPrimary`,
  `IsPhiAbsorbing`, `IsPhiAbsorbingPrimary`, `IsStronglyPhiAbsorbingPrimary`,
  `IsWeaklyAbsorbingPrimary`: absorbing, $\phi$-absorbing, and weakly absorbing (primary)
  hyperideals.
- `Papers.arxiv_2305_00364.IsZeroPrimary`, `IsPhiPrimary`, `IsZeroPrimary22`,
  `IsPhiPrimary22`: $(k, n)$-zero primary and $\phi$-$(k, n)$-primary tuples.

## Source correspondence

- `main.tex` (`arXiv:2305.00364v1`):
  - Section 2, Definition (L150--156): `IsAbsorbing`, `IsAbsorbingPrimary`,
    `isAbsorbing_one_iff_isPrime`.
  - Section 3, Definition (L163--165): `HyperidealFn`, `IsPhiAbsorbing`.
  - Section 3, L246 & L264: `IsReductionFn`, `IsPhiHom`, `quotientFn`.
  - Section 4, Definition (L272--274): `IsPhiAbsorbingPrimary`.
  - Section 4, L317--318: `IsStronglyPhiAbsorbingPrimary`, `IsLiteralStronglyPhiAbsorbingPrimary`,
    `IsWeaklyAbsorbingPrimary`.
  - Section 4, L405--407 & L465: `IsZeroPrimary22`, `IsPhiPrimary22`, `IsZeroPrimary`,
    `IsPhiPrimary`.

## Formalization Notes

None in the definitions below; see `README.md#formalization-notes` for the vacuity note on the
literal set-difference condition in `IsLiteralStronglyPhiAbsorbingPrimary` (L317).
-/

public section

namespace Papers.arxiv_2305_00364

open Hyperstructure

/-! ### Section 1: Hyperideal-Valued Functions on $\mathcal{HI}(R)$ -/

/-- A map $\phi : \mathcal{HI}(R) \to \mathcal{HI}(R) \cup \{\varnothing\}$ on the hyperideals
of a commutative Krasner $(m, n)$-hyperring `R`, with `none` representing $\varnothing$. -/
abbrev HyperidealFn (m n : ℕ) (R : Type*) [CommKrasnerMNHyperring m n R] : Type _ :=
  Hyperideal m n R → Option (Hyperideal m n R)

/-- The constantly empty function $\phi_\varnothing(I) = \varnothing$. -/
def emptyFn (m n : ℕ) (R : Type*) [CommKrasnerMNHyperring m n R] : HyperidealFn m n R :=
  fun _ ↦ none

/-- The constantly zero function $\phi_0(I) = \{0\}$. -/
def botFn (m n : ℕ) (R : Type*) [CommKrasnerMNHyperring m n R] : HyperidealFn m n R :=
  fun _ ↦ some ⊥

section HyperidealFnAPI
variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

/-- The underlying subset of `R` determined by `φ I` (`∅` when `φ I = none`). -/
def evalSet (φ : HyperidealFn m n R) (I : Hyperideal m n R) : Set R :=
  match φ I with
  | none => ∅
  | some J => (J : Set R)

lemma evalSet_def (φ : HyperidealFn m n R) (I : Hyperideal m n R) :
    evalSet φ I = match φ I with | none => ∅ | some J => (J : Set R) := by rfl

@[simp]
lemma evalSet_eq_empty_of_none {φ : HyperidealFn m n R} {I : Hyperideal m n R}
    (h : φ I = none) : evalSet φ I = ∅ := by
  rw [evalSet_def, h]

@[simp]
lemma evalSet_eq_coe_of_some {φ : HyperidealFn m n R} {I J : Hyperideal m n R}
    (h : φ I = some J) : evalSet φ I = (J : Set R) := by
  rw [evalSet_def, h]

lemma mem_evalSet_iff {φ : HyperidealFn m n R} {I : Hyperideal m n R} {x : R} :
    x ∈ evalSet φ I ↔ ∃ J : Hyperideal m n R, φ I = some J ∧ x ∈ J := by
  rw [evalSet_def]
  cases h : φ I with
  | none => simp
  | some J => simp

@[simp]
lemma emptyFn_apply (I : Hyperideal m n R) : emptyFn m n R I = none := by rfl

lemma evalSet_emptyFn (I : Hyperideal m n R) : evalSet (emptyFn m n R) I = ∅ :=
  evalSet_eq_empty_of_none (emptyFn_apply I)

@[simp]
lemma botFn_apply (I : Hyperideal m n R) : botFn m n R I = some ⊥ := by rfl

lemma evalSet_botFn (I : Hyperideal m n R) : evalSet (botFn m n R) I = {0} := by
  simp [botFn]

/-- Pointwise radical of `φ Q`: sends `none` to `none` and `some J` to `some J.radical`. -/
def phiRadical (φ : HyperidealFn m n R) (Q : Hyperideal m n R) : Option (Hyperideal m n R) :=
  (φ Q).map Hyperideal.radical

lemma phiRadical_def (φ : HyperidealFn m n R) (Q : Hyperideal m n R) :
    phiRadical φ Q = (φ Q).map Hyperideal.radical := by rfl

@[simp]
lemma phiRadical_none {φ : HyperidealFn m n R} {Q : Hyperideal m n R} (h : φ Q = none) :
    phiRadical φ Q = none := by
  simp [phiRadical_def, h]

@[simp]
lemma phiRadical_some {φ : HyperidealFn m n R} {Q J : Hyperideal m n R} (h : φ Q = some J) :
    phiRadical φ Q = some J.radical := by
  simp [phiRadical_def, h]

/-- A reduction function $\phi$ satisfies $\phi(P) \subseteq P$ and
$P \subseteq Q \implies \phi(P) \subseteq \phi(Q)$ for all hyperideals `P, Q`. -/
def IsReductionFn (φ : HyperidealFn m n R) : Prop :=
  (∀ P : Hyperideal m n R, evalSet φ P ⊆ (P : Set R)) ∧
    (∀ P Q : Hyperideal m n R, P ≤ Q → evalSet φ P ⊆ evalSet φ Q)

lemma isReductionFn_def (φ : HyperidealFn m n R) :
    IsReductionFn φ =
      ((∀ P : Hyperideal m n R, evalSet φ P ⊆ (P : Set R)) ∧
        (∀ P Q : Hyperideal m n R, P ≤ Q → evalSet φ P ⊆ evalSet φ Q)) := by rfl

lemma isReductionFn_iff {φ : HyperidealFn m n R} :
    IsReductionFn φ ↔
      (∀ P : Hyperideal m n R, evalSet φ P ⊆ (P : Set R)) ∧
        (∀ P Q : Hyperideal m n R, P ≤ Q → evalSet φ P ⊆ evalSet φ Q) := by rfl

/-- The empty function `emptyFn` is a reduction function. -/
theorem isReductionFn_emptyFn : IsReductionFn (emptyFn m n R) := by
  refine ⟨fun P ↦ ?_, fun P Q _ ↦ ?_⟩ <;> simp

/-- The zero function `botFn` is a reduction function. -/
theorem isReductionFn_botFn : IsReductionFn (botFn m n R) := by
  refine ⟨fun P x hx ↦ ?_, fun P Q _ ↦ by simp⟩
  simp only [evalSet_botFn, Set.mem_singleton_iff] at hx
  exact hx ▸ P.zero_mem

/-- The quotient reduction function $\phi_q$ on $R / P$ defined by
$\phi_q(J) = \phi(\pi^{-1}(J)) / P$ (so $\phi_q(I / P) = \phi(I) / P$ for $P \le I$). -/
noncomputable def quotientFn (P : Hyperideal m n R) (φ : HyperidealFn m n R) :
    HyperidealFn m n (QuotientHyperring P) :=
  fun J ↦ (φ ((QuotientHyperring.mkHom P).comap J)).map (QuotientHyperring.mapIdeal P)

lemma quotientFn_def (P : Hyperideal m n R) (φ : HyperidealFn m n R)
    (J : Hyperideal m n (QuotientHyperring P)) :
    quotientFn P φ J =
      (φ ((QuotientHyperring.mkHom P).comap J)).map (QuotientHyperring.mapIdeal P) := by rfl

@[simp]
lemma quotientFn_mapIdeal {P I : Hyperideal m n R} (hPI : P ≤ I) (φ : HyperidealFn m n R) :
    quotientFn P φ (QuotientHyperring.mapIdeal P I) =
      (φ I).map (QuotientHyperring.mapIdeal P) := by
  rw [quotientFn_def, QuotientHyperring.comap_mapIdeal_of_le hPI]

end HyperidealFnAPI

/-! ### Section 2: Homomorphism Compatibility and Direct Product Functions -/

section HomAndPi
variable {m n : ℕ}

/-- A homomorphism $h : R_1 \to R_2$ is a $\phi_1$-$\phi_2$-homomorphism if
$\phi_1(h^{-1}(I_2)) = h^{-1}(\phi_2(I_2))$ for every hyperideal `I₂` of `R₂`. -/
def IsPhiHom {R₁ R₂ : Type*} [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
    (h : KrasnerMNHom m n R₁ R₂) (φ₁ : HyperidealFn m n R₁) (φ₂ : HyperidealFn m n R₂) : Prop :=
  ∀ I₂ : Hyperideal m n R₂, φ₁ (h.comap I₂) = (φ₂ I₂).map h.comap

lemma isPhiHom_def {R₁ R₂ : Type*} [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
    (h : KrasnerMNHom m n R₁ R₂) (φ₁ : HyperidealFn m n R₁) (φ₂ : HyperidealFn m n R₂) :
    IsPhiHom h φ₁ φ₂ = ∀ I₂ : Hyperideal m n R₂, φ₁ (h.comap I₂) = (φ₂ I₂).map h.comap := by rfl

lemma isPhiHom_iff {R₁ R₂ : Type*} [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
    {h : KrasnerMNHom m n R₁ R₂} {φ₁ : HyperidealFn m n R₁} {φ₂ : HyperidealFn m n R₂} :
    IsPhiHom h φ₁ φ₂ ↔ ∀ I₂ : Hyperideal m n R₂, φ₁ (h.comap I₂) = (φ₂ I₂).map h.comap := by rfl

lemma IsPhiHom.evalSet_comap {R₁ R₂ : Type*} [CommKrasnerMNHyperring m n R₁]
    [CommKrasnerMNHyperring m n R₂] {h : KrasnerMNHom m n R₁ R₂}
    {φ₁ : HyperidealFn m n R₁} {φ₂ : HyperidealFn m n R₂} (hh : IsPhiHom h φ₁ φ₂)
    (I₂ : Hyperideal m n R₂) :
    evalSet φ₁ (h.comap I₂) = h ⁻¹' evalSet φ₂ I₂ := by
  ext x
  rw [evalSet_def, hh I₂, Set.mem_preimage, evalSet_def]
  cases h₂ : φ₂ I₂ with
  | none => simp
  | some J => simp

/-- Coordinate projection of a hyperideal in a direct product of Krasner $(m, n)$-hyperrings. -/
def projIdeal {ι : Type*} [Nonempty ι] {R : ι → Type*}
    [∀ i, CommKrasnerMNHyperring m n (R i)] (i : ι) (J : Hyperideal m n (∀ j, R j)) :
    Hyperideal m n (R i) where
  carrier := {a | ∃ x ∈ J, x i = a}
  zero_mem' := ⟨0, J.zero_mem, rfl⟩
  neg_mem' := by
    rintro a ⟨x, hx, rfl⟩
    exact ⟨-x, J.neg_mem hx, rfl⟩
  hadd_mem' := by
    classical
    intro a ha z hz
    choose x hxJ hxi using ha
    have hex : ∀ j : ι, ∃ w : R j, w ∈ CanonicalMAryHypergroup.hadd (fun k ↦ x k j) :=
      fun j ↦ CanonicalMAryHypergroup.hadd_nonempty _
    choose w hw using hex
    let y : ∀ j, R j := fun j ↦ if h : j = i then h ▸ z else w j
    refine ⟨y, J.hadd_mem hxJ ?_, by simp [y]⟩
    rw [Pi.mem_hadd]
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [y, ↓reduceDIte]
      convert hz using 2
      funext k; exact hxi k
    · simp only [y, hji, ↓reduceDIte]
      exact hw j
  hmul_mem' := by
    classical
    intro a k₀ hk₀
    rcases hk₀ with ⟨x, hxJ, hxi⟩
    let b : Fin n → ∀ j, R j := fun k j ↦
      if h : j = i then
        if k = k₀ then h ▸ x i else h ▸ a k
      else if k = k₀ then x j else 0
    have hbk : b k₀ = x := by
      funext j; by_cases hji : j = i
      · subst hji; simp [b]
      · simp [b, hji]
    refine ⟨KrasnerMNHyperring.hmul m b, J.hmul_mem k₀ (hbk ▸ hxJ), ?_⟩
    rw [Pi.hmul_apply]
    congr 1; funext k
    simp only [b, ↓reduceDIte]
    split_ifs with hk
    · subst hk; exact hxi
    · rfl

@[simp]
lemma mem_projIdeal {ι : Type*} [Nonempty ι] {R : ι → Type*}
    [∀ i, CommKrasnerMNHyperring m n (R i)] {i : ι} {J : Hyperideal m n (∀ j, R j)} {a : R i} :
    a ∈ projIdeal i J ↔ ∃ x ∈ J, x i = a := by rfl

@[simp]
lemma projIdeal_piHyperideal {ι : Type*} [Nonempty ι] {R : ι → Type*}
    [∀ i, CommKrasnerMNHyperring m n (R i)] (Q : ∀ j, Hyperideal m n (R j)) (i : ι) :
    projIdeal i (piHyperideal Q) = Q i := by
  classical
  ext a
  simp only [mem_projIdeal]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (mem_piHyperideal.mp hx) i
  · intro ha
    refine ⟨fun j ↦ if h : j = i then h ▸ a else 0, ?_, by simp⟩
    rw [mem_piHyperideal]
    intro j
    by_cases hji : j = i
    · subst hji; simpa using ha
    · simp [hji, (Q j).zero_mem]

/-- Product of coordinate hyperideal functions $\phi = \prod_i \phi_i$ on $\prod_i R_i$: returns
`some (piHyperideal ...)` when every coordinate is `some`, and `none` otherwise. -/
noncomputable def piFn {ι : Type*} [Nonempty ι] {R : ι → Type*}
    [∀ i, CommKrasnerMNHyperring m n (R i)] (φ : ∀ i, HyperidealFn m n (R i)) :
    HyperidealFn m n (∀ i, R i) := by
  classical
  exact fun J ↦
    if h : ∀ i, (φ i (projIdeal i J)).isSome then
      some (piHyperideal fun i ↦ (φ i (projIdeal i J)).get (h i))
    else
      none

lemma mem_evalSet_piFn_piHyperideal {ι : Type*} [Nonempty ι] {R : ι → Type*}
    [∀ i, CommKrasnerMNHyperring m n (R i)] (φ : ∀ i, HyperidealFn m n (R i))
    (Q : ∀ i, Hyperideal m n (R i)) (x : ∀ i, R i) :
    x ∈ evalSet (piFn φ) (piHyperideal Q) ↔ ∀ i, x i ∈ evalSet (φ i) (Q i) := by
  classical
  by_cases h : ∀ i, (φ i (Q i)).isSome
  · have hpi : piFn φ (piHyperideal Q) =
        some (piHyperideal fun i ↦ (φ i (Q i)).get (h i)) := by
      simp only [piFn, projIdeal_piHyperideal]
      split_ifs
      rfl
    rw [evalSet_eq_coe_of_some hpi, SetLike.mem_coe, mem_piHyperideal]
    constructor
    · intro hx i
      obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.mp (h i)
      rw [evalSet_eq_coe_of_some hJ]
      have hxi := hx i
      simpa [hJ] using hxi
    · intro hx i
      obtain ⟨J, hJ⟩ := Option.isSome_iff_exists.mp (h i)
      have hxi := hx i
      rw [evalSet_eq_coe_of_some hJ] at hxi
      simpa [hJ] using hxi
  · have hpi : piFn φ (piHyperideal Q) = none := by
      simp only [piFn, projIdeal_piHyperideal]
      split_ifs
      rfl
    rw [evalSet_eq_empty_of_none hpi]
    simp only [Set.mem_empty_iff_false, false_iff]
    push Not at h
    rcases h with ⟨i, hi⟩
    cases hφ : φ i (Q i) with
    | none =>
      intro hx
      have hxi := hx i
      rw [evalSet_eq_empty_of_none hφ] at hxi
      exact hxi
    | some J =>
      simp [hφ] at hi

end HomAndPi

/-! ### Section 3: Distinguished Initial Subset and $(k, n)$-Absorbing (Primary) Predicates -/

section AbsorbingDefs
variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

/-- The distinguished initial subset `{0, 1, ..., (k - 1) * (n - 1)}` of cardinality
`(k - 1) * (n - 1) + 1` inside `Fin (k * (n - 1) + 1)`. -/
def firstSub (k n : ℕ) : Finset (Fin (k * (n - 1) + 1)) :=
  Finset.univ.filter fun i ↦ i.1 < (k - 1) * (n - 1) + 1

lemma firstSub_def (k n : ℕ) :
    firstSub k n = Finset.univ.filter fun i : Fin (k * (n - 1) + 1) ↦
      i.1 < (k - 1) * (n - 1) + 1 := by rfl

@[simp]
lemma mem_firstSub {k n : ℕ} {i : Fin (k * (n - 1) + 1)} :
    i ∈ firstSub k n ↔ i.1 < (k - 1) * (n - 1) + 1 := by
  simp [firstSub_def]

/-- The distinguished initial subset has cardinality `(k - 1) * (n - 1) + 1`. -/
@[simp]
theorem card_firstSub (k n : ℕ) :
    (firstSub k n).card = (k - 1) * (n - 1) + 1 := by
  have hle : (k - 1) * (n - 1) + 1 ≤ k * (n - 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) (Nat.sub_le k 1)) 1
  have himg : (Finset.univ : Finset (Fin ((k - 1) * (n - 1) + 1))).image
      (fun j : Fin ((k - 1) * (n - 1) + 1) ↦ (⟨j.1, by omega⟩ : Fin (k * (n - 1) + 1))) =
      firstSub k n := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_firstSub, Fin.ext_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
  rw [← himg, Finset.card_image_of_injective]
  · simp
  · intro a b h; exact Fin.ext (by simpa [Fin.ext_iff] using h)

/-- The finite product over `firstSub k n` equals `gIter (k - 1)` on the first
`(k - 1) * (n - 1) + 1` entries of `r`. -/
theorem finsetProd_firstSub_eq_gIter (k : ℕ) (r : Fin (k * (n - 1) + 1) → R) :
    CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r =
      gIter (m := m) (n := n) (k - 1)
        (fun i : Fin ((k - 1) * (n - 1) + 1) ↦
          r ⟨i.1, by
            have := Nat.mul_le_mul_right (n - 1) (Nat.sub_le k 1); omega⟩) := by
  rw [CommKrasnerMNHyperring.gIter_eq_finsetProd]
  have hle : (k - 1) * (n - 1) + 1 ≤ k * (n - 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right (n - 1) (Nat.sub_le k 1)) 1
  let f : Fin ((k - 1) * (n - 1) + 1) → Fin (k * (n - 1) + 1) := fun j ↦ ⟨j.1, by omega⟩
  have himg : Finset.univ.image f = firstSub k n := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_firstSub, f, Fin.ext_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin ((k - 1) * (n - 1) + 1))) :=
    fun _ _ _ _ h ↦ by simpa [f, Fin.ext_iff] using h
  rw [← himg, CommKrasnerMNHyperring.finsetProd_image hinj]

/-- Any subset `S` of cardinality `(k - 1) * (n - 1) + 1` has `finsetProd S r` equal to
`gIter (k - 1)` evaluated on the ordered restriction `r ∘ S.orderEmbOfFin hS`. -/
theorem finsetProd_eq_gIter_orderEmb {k : ℕ} (r : Fin (k * (n - 1) + 1) → R)
    {S : Finset (Fin (k * (n - 1) + 1))} (hS : S.card = (k - 1) * (n - 1) + 1) :
    CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r =
      gIter (m := m) (n := n) (k - 1) (r ∘ S.orderEmbOfFin hS) := by
  rw [CommKrasnerMNHyperring.gIter_eq_finsetProd]
  have himg : Finset.univ.image (S.orderEmbOfFin hS) = S := by
    ext i; simp
  have hinj : Set.InjOn (S.orderEmbOfFin hS)
      (Finset.univ : Finset (Fin ((k - 1) * (n - 1) + 1))) :=
    fun _ _ _ _ h ↦ (S.orderEmbOfFin hS).injective h
  calc
    CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r
      = CommKrasnerMNHyperring.finsetProd (m := m) (n := n)
          (Finset.univ.image (S.orderEmbOfFin hS)) r := by rw [himg]
    _ = CommKrasnerMNHyperring.finsetProd (m := m) (n := n) Finset.univ
          (r ∘ S.orderEmbOfFin hS) := by
          rw [CommKrasnerMNHyperring.finsetProd_image hinj]; rfl

/-- A proper hyperideal `Q` is `φ-(k, n)`-absorbing if whenever `gIter k r ∈ Q \ φ(Q)`, some
`(k - 1) * (n - 1) + 1` entries of `r` have `g`-product in `Q`. -/
def IsPhiAbsorbing (φ : HyperidealFn m n R) (k : ℕ) (Q : Hyperideal m n R) : Prop :=
  Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
    gIter (m := m) (n := n) k r ∈ Q → gIter (m := m) (n := n) k r ∉ evalSet φ Q →
      ∃ S : Finset (Fin (k * (n - 1) + 1)),
        S.card = (k - 1) * (n - 1) + 1 ∧
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q

lemma isPhiAbsorbing_def (φ : HyperidealFn m n R) (k : ℕ) (Q : Hyperideal m n R) :
    IsPhiAbsorbing φ k Q =
      (Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
        gIter (m := m) (n := n) k r ∈ Q → gIter (m := m) (n := n) k r ∉ evalSet φ Q →
          ∃ S : Finset (Fin (k * (n - 1) + 1)),
            S.card = (k - 1) * (n - 1) + 1 ∧
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q) := by rfl

lemma isPhiAbsorbing_iff {φ : HyperidealFn m n R} {k : ℕ} {Q : Hyperideal m n R} :
    IsPhiAbsorbing φ k Q ↔
      Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
        gIter (m := m) (n := n) k r ∈ Q → gIter (m := m) (n := n) k r ∉ evalSet φ Q →
          ∃ S : Finset (Fin (k * (n - 1) + 1)),
            S.card = (k - 1) * (n - 1) + 1 ∧
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q := by rfl

/-- A proper hyperideal `Q` is `(k, n)`-absorbing if whenever `gIter k r ∈ Q`, some
`(k - 1) * (n - 1) + 1` entries of `r` have `g`-product in `Q`. -/
def IsAbsorbing (k : ℕ) (Q : Hyperideal m n R) : Prop :=
  Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
    gIter (m := m) (n := n) k r ∈ Q →
      ∃ S : Finset (Fin (k * (n - 1) + 1)),
        S.card = (k - 1) * (n - 1) + 1 ∧
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q

lemma isAbsorbing_def (k : ℕ) (Q : Hyperideal m n R) :
    IsAbsorbing k Q =
      (Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
        gIter (m := m) (n := n) k r ∈ Q →
          ∃ S : Finset (Fin (k * (n - 1) + 1)),
            S.card = (k - 1) * (n - 1) + 1 ∧
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q) := by rfl

lemma isAbsorbing_iff {k : ℕ} {Q : Hyperideal m n R} :
    IsAbsorbing k Q ↔
      Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
        gIter (m := m) (n := n) k r ∈ Q →
          ∃ S : Finset (Fin (k * (n - 1) + 1)),
            S.card = (k - 1) * (n - 1) + 1 ∧
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q := by rfl

@[simp]
lemma isPhiAbsorbing_emptyFn_iff {k : ℕ} {Q : Hyperideal m n R} :
    IsPhiAbsorbing (emptyFn m n R) k Q ↔ IsAbsorbing k Q := by
  simp [isPhiAbsorbing_iff, isAbsorbing_iff]

/-- Every `(k, n)`-absorbing hyperideal is `φ-(k, n)`-absorbing for any `φ`. -/
theorem IsAbsorbing.isPhiAbsorbing {k : ℕ} {Q : Hyperideal m n R} (hQ : IsAbsorbing k Q)
    (φ : HyperidealFn m n R) : IsPhiAbsorbing φ k Q :=
  ⟨hQ.1, fun r hr _ ↦ hQ.2 r hr⟩

/-- A hyperideal is `(1, n)`-absorbing if and only if it is an `n`-ary prime hyperideal. -/
theorem isAbsorbing_one_iff_isPrime {Q : Hyperideal m n R} :
    IsAbsorbing 1 Q ↔ Q.IsPrime := by
  have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  rw [isAbsorbing_iff, Hyperideal.isPrime_iff_hmul]
  constructor
  · rintro ⟨hproper, h⟩
    refine ⟨hproper, fun a ha ↦ ?_⟩
    let r : Fin (1 * (n - 1) + 1) → R := fun i ↦ a ⟨i.1, by omega⟩
    have hr : gIter (m := m) (n := n) 1 r ∈ Q := by
      rw [CommKrasnerMNHyperring.gIter_one_eq_hmul]
      exact ha
    rcases h r hr with ⟨S, hScard, hSmem⟩
    have h1 : S.card = 1 := by simpa using hScard
    rcases Finset.card_eq_one.mp h1 with ⟨i, rfl⟩
    rw [CommKrasnerMNHyperring.finsetProd_singleton] at hSmem
    exact ⟨⟨i.1, by omega⟩, hSmem⟩
  · rintro ⟨hproper, h⟩
    refine ⟨hproper, fun r hr ↦ ?_⟩
    rw [CommKrasnerMNHyperring.gIter_one_eq_hmul] at hr
    rcases h _ hr with ⟨i, hi⟩
    refine ⟨{⟨i.1, by omega⟩}, by simp, ?_⟩
    rw [CommKrasnerMNHyperring.finsetProd_singleton]
    exact hi

/-- A proper hyperideal `Q` is `φ-(k, n)`-absorbing primary if whenever `gIter k r ∈ Q \ φ(Q)`,
either the distinguished first `(k - 1) * (n - 1) + 1` product lies in `Q` or some other
`(k - 1) * (n - 1) + 1` subproduct lies in `Q.radical`. -/
def IsPhiAbsorbingPrimary (φ : HyperidealFn m n R) (k : ℕ) (Q : Hyperideal m n R) : Prop :=
  Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
    gIter (m := m) (n := n) k r ∈ Q → gIter (m := m) (n := n) k r ∉ evalSet φ Q →
      CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q ∨
        ∃ S : Finset (Fin (k * (n - 1) + 1)),
          S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical

lemma isPhiAbsorbingPrimary_def (φ : HyperidealFn m n R) (k : ℕ) (Q : Hyperideal m n R) :
    IsPhiAbsorbingPrimary φ k Q =
      (Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
        gIter (m := m) (n := n) k r ∈ Q → gIter (m := m) (n := n) k r ∉ evalSet φ Q →
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q ∨
            ∃ S : Finset (Fin (k * (n - 1) + 1)),
              S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
              CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical) := by rfl

lemma isPhiAbsorbingPrimary_iff {φ : HyperidealFn m n R} {k : ℕ} {Q : Hyperideal m n R} :
    IsPhiAbsorbingPrimary φ k Q ↔
      Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
        gIter (m := m) (n := n) k r ∈ Q → gIter (m := m) (n := n) k r ∉ evalSet φ Q →
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q ∨
            ∃ S : Finset (Fin (k * (n - 1) + 1)),
              S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
              CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical := by rfl

/-- A proper hyperideal `Q` is `(k, n)`-absorbing primary if whenever `gIter k r ∈ Q`, either
the first `(k - 1) * (n - 1) + 1` product lies in `Q` or another `(k - 1) * (n - 1) + 1`
subproduct lies in `Q.radical`. -/
def IsAbsorbingPrimary (k : ℕ) (Q : Hyperideal m n R) : Prop :=
  Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
    gIter (m := m) (n := n) k r ∈ Q →
      CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q ∨
        ∃ S : Finset (Fin (k * (n - 1) + 1)),
          S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical

lemma isAbsorbingPrimary_def (k : ℕ) (Q : Hyperideal m n R) :
    IsAbsorbingPrimary k Q =
      (Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
        gIter (m := m) (n := n) k r ∈ Q →
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q ∨
            ∃ S : Finset (Fin (k * (n - 1) + 1)),
              S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
              CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical) := by rfl

lemma isAbsorbingPrimary_iff {k : ℕ} {Q : Hyperideal m n R} :
    IsAbsorbingPrimary k Q ↔
      Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
        gIter (m := m) (n := n) k r ∈ Q →
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q ∨
            ∃ S : Finset (Fin (k * (n - 1) + 1)),
              S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
              CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical := by rfl

@[simp]
lemma isPhiAbsorbingPrimary_emptyFn_iff {k : ℕ} {Q : Hyperideal m n R} :
    IsPhiAbsorbingPrimary (emptyFn m n R) k Q ↔ IsAbsorbingPrimary k Q := by
  simp [isPhiAbsorbingPrimary_iff, isAbsorbingPrimary_iff]

/-- Every `(k, n)`-absorbing primary hyperideal is `φ-(k, n)`-absorbing primary for any `φ`. -/
theorem IsAbsorbingPrimary.isPhiAbsorbingPrimary {k : ℕ} {Q : Hyperideal m n R}
    (hQ : IsAbsorbingPrimary k Q) (φ : HyperidealFn m n R) : IsPhiAbsorbingPrimary φ k Q :=
  ⟨hQ.1, fun r hr _ ↦ hQ.2 r hr⟩

/-- A proper hyperideal `Q` is weakly `(k, n)`-absorbing primary if whenever `0 ≠ gIter k r ∈ Q`,
either the first `(k - 1) * (n - 1) + 1` product lies in `Q` or another `(k - 1) * (n - 1) + 1`
subproduct lies in `Q.radical`. -/
def IsWeaklyAbsorbingPrimary (k : ℕ) (Q : Hyperideal m n R) : Prop :=
  Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
    gIter (m := m) (n := n) k r ≠ 0 → gIter (m := m) (n := n) k r ∈ Q →
      CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q ∨
        ∃ S : Finset (Fin (k * (n - 1) + 1)),
          S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical

lemma isWeaklyAbsorbingPrimary_def (k : ℕ) (Q : Hyperideal m n R) :
    IsWeaklyAbsorbingPrimary k Q =
      (Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
        gIter (m := m) (n := n) k r ≠ 0 → gIter (m := m) (n := n) k r ∈ Q →
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q ∨
            ∃ S : Finset (Fin (k * (n - 1) + 1)),
              S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
              CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical) := by rfl

lemma isWeaklyAbsorbingPrimary_iff {k : ℕ} {Q : Hyperideal m n R} :
    IsWeaklyAbsorbingPrimary k Q ↔
      Q ≠ ⊤ ∧ ∀ r : Fin (k * (n - 1) + 1) → R,
        gIter (m := m) (n := n) k r ≠ 0 → gIter (m := m) (n := n) k r ∈ Q →
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q ∨
            ∃ S : Finset (Fin (k * (n - 1) + 1)),
              S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
              CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical := by rfl

/-- Weakly `(k, n)`-absorbing primary coincides with `botFn-(k, n)`-absorbing primary. -/
theorem isWeaklyAbsorbingPrimary_iff_botFn {k : ℕ} {Q : Hyperideal m n R} :
    IsWeaklyAbsorbingPrimary k Q ↔ IsPhiAbsorbingPrimary (botFn m n R) k Q := by
  simp only [isWeaklyAbsorbingPrimary_iff, isPhiAbsorbingPrimary_iff, evalSet_botFn,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun r hr hne ↦ h2 r hne hr⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun r hne hr ↦ h2 r hr hne⟩

/-- Strongly `φ-(k, n)`-absorbing primary hyperideal (standard non-vacuous setwise condition:
$g(Q_1^{kn-k+1}) \subseteq Q$ and $g(Q_1^{kn-k+1}) \not\subseteq \phi(Q)$). -/
def IsStronglyPhiAbsorbingPrimary (φ : HyperidealFn m n R) (k : ℕ)
    (Q : Hyperideal m n R) : Prop :=
  Q ≠ ⊤ ∧ ∀ J : Fin (k * (n - 1) + 1) → Hyperideal m n R,
    gIterSet (m := m) (n := n) k (fun i ↦ (J i : Set R)) ⊆ (Q : Set R) →
    ¬ gIterSet (m := m) (n := n) k (fun i ↦ (J i : Set R)) ⊆ evalSet φ Q →
      (∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q) ∨
      ∃ S : Finset (Fin (k * (n - 1) + 1)),
        S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
        ∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical

lemma isStronglyPhiAbsorbingPrimary_def (φ : HyperidealFn m n R) (k : ℕ)
    (Q : Hyperideal m n R) :
    IsStronglyPhiAbsorbingPrimary φ k Q =
      (Q ≠ ⊤ ∧ ∀ J : Fin (k * (n - 1) + 1) → Hyperideal m n R,
        gIterSet (m := m) (n := n) k (fun i ↦ (J i : Set R)) ⊆ (Q : Set R) →
        ¬ gIterSet (m := m) (n := n) k (fun i ↦ (J i : Set R)) ⊆ evalSet φ Q →
          (∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q) ∨
          ∃ S : Finset (Fin (k * (n - 1) + 1)),
            S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
            ∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
              CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical) := by rfl

lemma isStronglyPhiAbsorbingPrimary_iff {φ : HyperidealFn m n R} {k : ℕ}
    {Q : Hyperideal m n R} :
    IsStronglyPhiAbsorbingPrimary φ k Q ↔
      Q ≠ ⊤ ∧ ∀ J : Fin (k * (n - 1) + 1) → Hyperideal m n R,
        gIterSet (m := m) (n := n) k (fun i ↦ (J i : Set R)) ⊆ (Q : Set R) →
        ¬ gIterSet (m := m) (n := n) k (fun i ↦ (J i : Set R)) ⊆ evalSet φ Q →
          (∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q) ∨
          ∃ S : Finset (Fin (k * (n - 1) + 1)),
            S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
            ∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
              CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical := by rfl

/-- Literal set-difference form $g(Q_1^{kn-k+1}) \subseteq Q \setminus \phi(Q)$ appearing in the
source text (L317); vacuously satisfied whenever `φ Q` is a hyperideal (since `0 ∈ φ Q`). -/
def IsLiteralStronglyPhiAbsorbingPrimary (φ : HyperidealFn m n R) (k : ℕ)
    (Q : Hyperideal m n R) : Prop :=
  Q ≠ ⊤ ∧ ∀ J : Fin (k * (n - 1) + 1) → Hyperideal m n R,
    gIterSet (m := m) (n := n) k (fun i ↦ (J i : Set R)) ⊆ (Q : Set R) \ evalSet φ Q →
      (∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q) ∨
      ∃ S : Finset (Fin (k * (n - 1) + 1)),
        S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
        ∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
          CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical

lemma isLiteralStronglyPhiAbsorbingPrimary_def (φ : HyperidealFn m n R) (k : ℕ)
    (Q : Hyperideal m n R) :
    IsLiteralStronglyPhiAbsorbingPrimary φ k Q =
      (Q ≠ ⊤ ∧ ∀ J : Fin (k * (n - 1) + 1) → Hyperideal m n R,
        gIterSet (m := m) (n := n) k (fun i ↦ (J i : Set R)) ⊆ (Q : Set R) \ evalSet φ Q →
          (∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q) ∨
          ∃ S : Finset (Fin (k * (n - 1) + 1)),
            S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
            ∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
              CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical) := by rfl

lemma isLiteralStronglyPhiAbsorbingPrimary_iff {φ : HyperidealFn m n R} {k : ℕ}
    {Q : Hyperideal m n R} :
    IsLiteralStronglyPhiAbsorbingPrimary φ k Q ↔
      Q ≠ ⊤ ∧ ∀ J : Fin (k * (n - 1) + 1) → Hyperideal m n R,
        gIterSet (m := m) (n := n) k (fun i ↦ (J i : Set R)) ⊆ (Q : Set R) \ evalSet φ Q →
          (∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∈ Q) ∨
          ∃ S : Finset (Fin (k * (n - 1) + 1)),
            S.card = (k - 1) * (n - 1) + 1 ∧ S ≠ firstSub k n ∧
            ∀ r : Fin (k * (n - 1) + 1) → R, (∀ i, r i ∈ J i) →
              CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∈ Q.radical := by rfl

/-! ### Section 4: `(k, n)`-Zero Primary and `φ-(k, n)` Primary Tuples -/

/-- A tuple `r : Fin (k * (n - 1) + 1) → R` is a `(k, n)`-zero primary of `Q` if `gIter k r = 0`,
the first `(k - 1) * (n - 1) + 1` product is not in `Q`, and every other `(k - 1) * (n - 1) + 1`
subproduct is not in `Q.radical`. -/
def IsZeroPrimary (k : ℕ) (Q : Hyperideal m n R) (r : Fin (k * (n - 1) + 1) → R) : Prop :=
  gIter (m := m) (n := n) k r = 0 ∧
    CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∉ Q ∧
    ∀ S : Finset (Fin (k * (n - 1) + 1)),
      S.card = (k - 1) * (n - 1) + 1 → S ≠ firstSub k n →
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∉ Q.radical

lemma isZeroPrimary_def (k : ℕ) (Q : Hyperideal m n R) (r : Fin (k * (n - 1) + 1) → R) :
    IsZeroPrimary k Q r =
      (gIter (m := m) (n := n) k r = 0 ∧
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∉ Q ∧
        ∀ S : Finset (Fin (k * (n - 1) + 1)),
          S.card = (k - 1) * (n - 1) + 1 → S ≠ firstSub k n →
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∉ Q.radical) := by rfl

lemma isZeroPrimary_iff {k : ℕ} {Q : Hyperideal m n R} {r : Fin (k * (n - 1) + 1) → R} :
    IsZeroPrimary k Q r ↔
      gIter (m := m) (n := n) k r = 0 ∧
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∉ Q ∧
        ∀ S : Finset (Fin (k * (n - 1) + 1)),
          S.card = (k - 1) * (n - 1) + 1 → S ≠ firstSub k n →
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∉ Q.radical := by rfl

/-- A tuple `r : Fin (k * (n - 1) + 1) → R` is a `φ-(k, n)` primary of `Q` if
`gIter k r ∈ evalSet φ Q`, the first `(k - 1) * (n - 1) + 1` product is not in `Q`, and every other
`(k - 1) * (n - 1) + 1` subproduct is not in `Q.radical`. -/
def IsPhiPrimary (φ : HyperidealFn m n R) (k : ℕ) (Q : Hyperideal m n R)
    (r : Fin (k * (n - 1) + 1) → R) : Prop :=
  gIter (m := m) (n := n) k r ∈ evalSet φ Q ∧
    CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∉ Q ∧
    ∀ S : Finset (Fin (k * (n - 1) + 1)),
      S.card = (k - 1) * (n - 1) + 1 → S ≠ firstSub k n →
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∉ Q.radical

lemma isPhiPrimary_def (φ : HyperidealFn m n R) (k : ℕ) (Q : Hyperideal m n R)
    (r : Fin (k * (n - 1) + 1) → R) :
    IsPhiPrimary φ k Q r =
      (gIter (m := m) (n := n) k r ∈ evalSet φ Q ∧
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∉ Q ∧
        ∀ S : Finset (Fin (k * (n - 1) + 1)),
          S.card = (k - 1) * (n - 1) + 1 → S ≠ firstSub k n →
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∉ Q.radical) := by rfl

lemma isPhiPrimary_iff {φ : HyperidealFn m n R} {k : ℕ} {Q : Hyperideal m n R}
    {r : Fin (k * (n - 1) + 1) → R} :
    IsPhiPrimary φ k Q r ↔
      gIter (m := m) (n := n) k r ∈ evalSet φ Q ∧
        CommKrasnerMNHyperring.finsetProd (m := m) (n := n) (firstSub k n) r ∉ Q ∧
        ∀ S : Finset (Fin (k * (n - 1) + 1)),
          S.card = (k - 1) * (n - 1) + 1 → S ≠ firstSub k n →
            CommKrasnerMNHyperring.finsetProd (m := m) (n := n) S r ∉ Q.radical := by rfl

end AbsorbingDefs

section BinaryCase
variable {m : ℕ} {R : Type*} [CommKrasnerMNHyperring m 2 R]

/-- A triple `(x, y, z)` in a commutative Krasner `(m, 2)`-hyperring is a `(2, 2)`-zero primary
of `Q` if `g(x, y, z) = 0`, `g(x, y) ∉ Q`, `g(y, z) ∉ Q.radical`, and `g(x, z) ∉ Q.radical`. -/
def IsZeroPrimary22 (Q : Hyperideal m 2 R) (x y z : R) : Prop :=
  binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) z = 0 ∧
    binMul (m := m) (n := 2) x y ∉ Q ∧
    binMul (m := m) (n := 2) y z ∉ Q.radical ∧
    binMul (m := m) (n := 2) x z ∉ Q.radical

lemma isZeroPrimary22_def (Q : Hyperideal m 2 R) (x y z : R) :
    IsZeroPrimary22 Q x y z =
      (binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) z = 0 ∧
        binMul (m := m) (n := 2) x y ∉ Q ∧
        binMul (m := m) (n := 2) y z ∉ Q.radical ∧
        binMul (m := m) (n := 2) x z ∉ Q.radical) := by rfl

lemma isZeroPrimary22_iff {Q : Hyperideal m 2 R} {x y z : R} :
    IsZeroPrimary22 Q x y z ↔
      binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) z = 0 ∧
        binMul (m := m) (n := 2) x y ∉ Q ∧
        binMul (m := m) (n := 2) y z ∉ Q.radical ∧
        binMul (m := m) (n := 2) x z ∉ Q.radical := by rfl

/-- A triple `(x, y, z)` in a commutative Krasner `(m, 2)`-hyperring is a `φ-(2, 2)` primary of
`Q` if `g(x, y, z) ∈ evalSet φ Q`, `g(x, y) ∉ Q`, `g(y, z) ∉ Q.radical`, and
`g(x, z) ∉ Q.radical`. -/
def IsPhiPrimary22 (φ : HyperidealFn m 2 R) (Q : Hyperideal m 2 R) (x y z : R) : Prop :=
  binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) z ∈ evalSet φ Q ∧
    binMul (m := m) (n := 2) x y ∉ Q ∧
    binMul (m := m) (n := 2) y z ∉ Q.radical ∧
    binMul (m := m) (n := 2) x z ∉ Q.radical

lemma isPhiPrimary22_def (φ : HyperidealFn m 2 R) (Q : Hyperideal m 2 R) (x y z : R) :
    IsPhiPrimary22 φ Q x y z =
      (binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) z ∈ evalSet φ Q ∧
        binMul (m := m) (n := 2) x y ∉ Q ∧
        binMul (m := m) (n := 2) y z ∉ Q.radical ∧
        binMul (m := m) (n := 2) x z ∉ Q.radical) := by rfl

lemma isPhiPrimary22_iff {φ : HyperidealFn m 2 R} {Q : Hyperideal m 2 R} {x y z : R} :
    IsPhiPrimary22 φ Q x y z ↔
      binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) z ∈ evalSet φ Q ∧
        binMul (m := m) (n := 2) x y ∉ Q ∧
        binMul (m := m) (n := 2) y z ∉ Q.radical ∧
        binMul (m := m) (n := 2) x z ∉ Q.radical := by rfl

private lemma gIter_two_two (x y z : R) :
    gIter (m := m) (n := 2) 2 ![x, y, z] =
      binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) z := by
  rw [CommKrasnerMNHyperring.gIter_eq_finsetProd]
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, CommKrasnerMNHyperring.finsetProd_insert (by decide),
    CommKrasnerMNHyperring.finsetProd_insert (by decide),
    CommKrasnerMNHyperring.finsetProd_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [CommKrasnerMNHyperring.binMul_assoc]

private lemma firstSub_two_two :
    firstSub 2 2 = ({0, 1} : Finset (Fin 3)) := by
  ext i; fin_cases i <;> simp [firstSub_def]

private lemma finsetProd_pair_fin3 (r : Fin 3 → R) (i j : Fin 3) (hij : i ≠ j) :
    CommKrasnerMNHyperring.finsetProd (m := m) (n := 2) ({i, j} : Finset (Fin 3)) r =
      binMul (m := m) (n := 2) (r i) (r j) := by
  rw [CommKrasnerMNHyperring.finsetProd_insert (by simp [hij]),
    CommKrasnerMNHyperring.finsetProd_singleton]

private lemma card_two_fin3_cases (S : Finset (Fin 3)) (hcard : S.card = 2) :
    S = {0, 1} ∨ S = {1, 2} ∨ S = {0, 2} := by
  by_cases h0 : (0 : Fin 3) ∈ S
  · by_cases h1 : (1 : Fin 3) ∈ S
    · left
      refine (Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) (by rw [hcard]; decide)).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    · right; right
      have h2 : (2 : Fin 3) ∈ S := by
        by_contra h2
        have hle : S ⊆ {0} := fun i hi ↦ by
          fin_cases i
          · simp
          · exact absurd hi h1
          · exact absurd hi h2
        have := Finset.card_le_card hle
        simp [hcard] at this
      refine (Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) (by rw [hcard]; decide)).symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
  · right; left
    have hle : S ⊆ {1, 2} := fun i hi ↦ by
      fin_cases i
      · exact absurd hi h0
      · simp
      · simp
    exact Finset.eq_of_subset_of_card_le hle (by rw [hcard]; decide)

/-- Equivalence between `IsZeroPrimary22` and `IsZeroPrimary 2` on `![x, y, z]`. -/
theorem isZeroPrimary22_iff_isZeroPrimary {Q : Hyperideal m 2 R} {x y z : R} :
    IsZeroPrimary22 Q x y z ↔ IsZeroPrimary 2 Q ![x, y, z] := by
  rw [isZeroPrimary22_iff, isZeroPrimary_iff, gIter_two_two, firstSub_two_two,
    finsetProd_pair_fin3 _ 0 1 (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h0, hxy, hyz, hxz⟩
    refine ⟨h0, hxy, fun S hcard hne ↦ ?_⟩
    rcases card_two_fin3_cases S hcard with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [finsetProd_pair_fin3 _ 1 2 (by decide)]; exact hyz
    · rw [finsetProd_pair_fin3 _ 0 2 (by decide)]; exact hxz
  · rintro ⟨h0, hxy, hall⟩
    refine ⟨h0, hxy, ?_, ?_⟩
    · have h12 := hall {1, 2} (by decide) (by decide)
      rwa [finsetProd_pair_fin3 _ 1 2 (by decide)] at h12
    · have h02 := hall {0, 2} (by decide) (by decide)
      rwa [finsetProd_pair_fin3 _ 0 2 (by decide)] at h02

/-- Equivalence between `IsPhiPrimary22` and `IsPhiPrimary φ 2` on `![x, y, z]`. -/
theorem isPhiPrimary22_iff_isPhiPrimary {φ : HyperidealFn m 2 R} {Q : Hyperideal m 2 R}
    {x y z : R} :
    IsPhiPrimary22 φ Q x y z ↔ IsPhiPrimary φ 2 Q ![x, y, z] := by
  rw [isPhiPrimary22_iff, isPhiPrimary_iff, gIter_two_two, firstSub_two_two,
    finsetProd_pair_fin3 _ 0 1 (by decide)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h0, hxy, hyz, hxz⟩
    refine ⟨h0, hxy, fun S hcard hne ↦ ?_⟩
    rcases card_two_fin3_cases S hcard with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [finsetProd_pair_fin3 _ 1 2 (by decide)]; exact hyz
    · rw [finsetProd_pair_fin3 _ 0 2 (by decide)]; exact hxz
  · rintro ⟨h0, hxy, hall⟩
    refine ⟨h0, hxy, ?_, ?_⟩
    · have h12 := hall {1, 2} (by decide) (by decide)
      rwa [finsetProd_pair_fin3 _ 1 2 (by decide)] at h12
    · have h02 := hall {0, 2} (by decide) (by decide)
      rwa [finsetProd_pair_fin3 _ 0 2 (by decide)] at h02

end BinaryCase

end Papers.arxiv_2305_00364
