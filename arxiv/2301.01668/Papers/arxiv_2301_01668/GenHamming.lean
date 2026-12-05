module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hexiang Huang and Qing Xiang, "Construction
   of storage codes of rate approaching one on triangle-free graphs", arXiv:2301.01668v1,
   https://arxiv.org/abs/2301.01668v1. Original paper copyright (c) 2023 Hexiang Huang and Qing
   Xiang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, theorems, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied. See
   Papers/arxiv-2301.01668/README.md.
-/

public import Papers.arxiv_2301_01668.PolySupport

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Generalized Hamming Family of Triangle-Free Storage Codes (`arxiv-2301.01668`)

Formalizes Theorem `FinalConstruction` (Section 2, lines 348–363) of Hexiang Huang and Qing
Xiang, *Construction of storage codes of rate approaching one on triangle-free graphs*
(`arXiv:2301.01668`): for all positive integers $r, k$, the storage code $\mathscr{C}_{r,k} =
\mathrm{Ann}(f_{r,k}) \subseteq P_{mk+r}$ ($m = 2^{r-1} - 1$) lives on a triangle-free Cayley
graph, satisfies $(1 - 2^{-r})(1 - 2^{-k})^m \le R(\mathscr{C}_{r,k}) \le 1 - 2^{-r}$, and has
rate converging to $1 - 2^{-r}$ as $k \to \infty$ (hence arbitrarily close to $1$).

## Main declarations

* `Papers.«arxiv-2301.01668».genHammingBlockCount`, `Papers.«arxiv-2301.01668».genHammingDim`:
  parameters $m = 2^{r-1} - 1$ and ambient dimension $mk + r$.
* `Papers.«arxiv-2301.01668».evenWeightVecs`, `Papers.«arxiv-2301.01668».evenNonzeroVecs`,
  `Papers.«arxiv-2301.01668».evenNonzeroVecEquiv`: the $2^{r-1} - 1$ nonzero even-weight binary
  vectors of length $r$.
* `Papers.«arxiv-2301.01668».ParityPolyRing.genHammingPolyWith`,
  `Papers.«arxiv-2301.01668».ParityPolyRing.genHammingPoly`,
  `Papers.«arxiv-2301.01668».genHammingSetWith`, `Papers.«arxiv-2301.01668».genHammingSet`:
  the polynomial $f_{r,k}$ and its nonzero support set $S_{r,k}$ (both for arbitrary ordering `e`
  and canonical ordering).
* `Papers.«arxiv-2301.01668».cliqueFree_three_genHamming`,
  `Papers.«arxiv-2301.01668».isStorageCode_genHamming`,
  `Papers.«arxiv-2301.01668».checkedByGenHammingEquivAnnIdeal`: triangle-freeness, storage-code
  property, and annihilator isomorphism.
* `Papers.«arxiv-2301.01668».genHamming_rate_bounds`,
  `Papers.«arxiv-2301.01668».tendsto_codeRate_genHamming`,
  `Papers.«arxiv-2301.01668».exists_cliqueFree_storageCode_rate_gt`: exact rate bounds,
  $k \to \infty$ limit $1 - 2^{-r}$, and codes on triangle-free graphs of rate arbitrarily close
  to $1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.01668`):
* Section 2 (`\label{FinalConstruction}`, lines 348–363): `genHammingPolyWith`, `genHammingPoly`,
  `cliqueFree_three_genHamming`, `genHamming_rate_bounds`, `tendsto_codeRate_genHamming`,
  `exists_cliqueFree_storageCode_rate_gt`.

-/

@[expose] public section

namespace Papers.arxiv_2301_01668

open scoped Topology
open Filter
open SimpleGraph (addCayley)

section GenHammingParams

/-- Number of long blocks `m = 2^(r - 1) - 1` in the generalized Hamming construction. -/
def genHammingBlockCount (r : ℕ) : ℕ := 2 ^ (r - 1) - 1

theorem genHammingBlockCount_def (r : ℕ) :
    genHammingBlockCount r = 2 ^ (r - 1) - 1 := rfl

/-- Ambient dimension `n = (2^(r - 1) - 1) * k + r` of the generalized Hamming construction. -/
def genHammingDim (r k : ℕ) : ℕ := genHammingBlockCount r * k + r

theorem genHammingDim_def (r k : ℕ) :
    genHammingDim r k = genHammingBlockCount r * k + r := rfl

/-- Finset of binary vectors of length `r` with even Hamming weight (`∑ a, s a = 0`). -/
def evenWeightVecs (r : ℕ) : Finset (Fin r → ZMod 2) :=
  Finset.univ.filter fun s ↦ ∑ a, s a = 0

theorem evenWeightVecs_def (r : ℕ) :
    evenWeightVecs r = Finset.univ.filter fun s ↦ ∑ a, s a = 0 := rfl

@[simp, grind =]
theorem mem_evenWeightVecs_iff {r : ℕ} (s : Fin r → ZMod 2) :
    s ∈ evenWeightVecs r ↔ ∑ a, s a = 0 := by
  simp [evenWeightVecs_def]

/-- Finset of nonzero binary vectors of length `r` with even Hamming weight. -/
def evenNonzeroVecs (r : ℕ) : Finset (Fin r → ZMod 2) :=
  (evenWeightVecs r).erase 0

theorem evenNonzeroVecs_def (r : ℕ) :
    evenNonzeroVecs r = (evenWeightVecs r).erase 0 := rfl

@[simp, grind =]
theorem mem_evenNonzeroVecs_iff {r : ℕ} (s : Fin r → ZMod 2) :
    s ∈ evenNonzeroVecs r ↔ s ≠ 0 ∧ ∑ a, s a = 0 := by
  simp [evenNonzeroVecs_def]

private def evenWeightEquivFin {r : ℕ} (hr : 1 ≤ r) :
    (Fin (r - 1) → ZMod 2) ≃ {s : Fin r → ZMod 2 // ∑ a, s a = 0} where
  toFun t :=
    ⟨fun a ↦ if h : a.1 < r - 1 then t ⟨a.1, h⟩ else ∑ i : Fin (r - 1), t i, by
      let last : Fin r := ⟨r - 1, by omega⟩
      have hlast : ¬ last.1 < r - 1 := by simp [last]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
      simp only [hlast, ↓reduceDIte]
      have hsum : (∑ a ∈ Finset.univ.erase last,
          if h : a.1 < r - 1 then t ⟨a.1, h⟩ else ∑ i : Fin (r - 1), t i) =
          ∑ i : Fin (r - 1), t i := by
        symm
        refine Finset.sum_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin r))
          (fun i _ ↦ Finset.mem_erase.mpr ⟨by
            intro h; have := congrArg (Fin.val (n := r)) h; dsimp only [last] at this; omega,
            Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := r)) h))
          (fun a ha ↦ ?_) (fun i _ ↦ by simp [i.isLt])
        obtain ⟨hne, _⟩ := Finset.mem_erase.mp ha
        have halt := a.isLt
        have hlt : a.1 < r - 1 := by
          have hv : a.1 ≠ r - 1 := fun h ↦ hne (Fin.ext h)
          omega
        exact ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [hsum, CharTwo.add_self_eq_zero]⟩
  invFun s i := s.1 ⟨i.1, by omega⟩
  left_inv t := by ext i; simp [i.isLt]
  right_inv s := by
    ext a
    rcases Nat.lt_or_ge a.1 (r - 1) with hlt | hge
    · simp [hlt]
    · have halt := a.isLt
      have ha_val : a.1 = r - 1 := by omega
      have hnlt : ¬ a.1 < r - 1 := not_lt.mpr hge
      change (if h : a.1 < r - 1 then s.1 ⟨a.1, by omega⟩
        else ∑ i : Fin (r - 1), s.1 ⟨i.1, by omega⟩) = s.1 a
      split_ifs
      have h0 := s.2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)] at h0
      have hsum : ∑ x ∈ Finset.univ.erase a, s.1 x =
          ∑ i : Fin (r - 1), s.1 ⟨i.1, by omega⟩ := by
        symm
        refine Finset.sum_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin r))
          (fun i _ ↦ Finset.mem_erase.mpr ⟨by
            intro h
            have hval := congrArg (Fin.val (n := r)) h
            dsimp only at hval
            have hilt := i.isLt
            omega,
            Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val (n := r)) h))
          (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
        obtain ⟨hne, _⟩ := Finset.mem_erase.mp hb
        have hblt := b.isLt
        have hltb : b.1 < r - 1 := by
          have hv : b.1 ≠ r - 1 := fun h ↦ hne (Fin.ext (h.trans ha_val.symm))
          omega
        exact ⟨⟨b.1, hltb⟩, Finset.mem_univ _, Fin.ext rfl⟩
      rw [hsum] at h0
      have hsub := add_eq_zero_iff_eq_neg.mp h0
      rw [ZMod.neg_eq_self_mod_two] at hsub
      exact hsub.symm

/-- `evenWeightVecs r` has cardinality `2 ^ (r - 1)` when `1 ≤ r`. -/
theorem card_evenWeightVecs {r : ℕ} (hr : 1 ≤ r) :
    (evenWeightVecs r).card = 2 ^ (r - 1) := by
  have heq : evenWeightVecs r = Finset.univ.image
      fun t : Fin (r - 1) → ZMod 2 ↦ (evenWeightEquivFin hr t).1 := by
    ext s
    simp only [mem_evenWeightVecs_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hs
      exact ⟨(evenWeightEquivFin hr).symm ⟨s, hs⟩,
        congrArg Subtype.val ((evenWeightEquivFin hr).apply_symm_apply ⟨s, hs⟩)⟩
    · rintro ⟨t, rfl⟩
      exact (evenWeightEquivFin hr t).2
  rw [heq, Finset.card_image_of_injective _ fun a b hab ↦
    (evenWeightEquivFin hr).injective (Subtype.ext hab), Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- `evenNonzeroVecs r` has cardinality `genHammingBlockCount r = 2 ^ (r - 1) - 1` when `1 ≤ r`. -/
theorem card_evenNonzeroVecs {r : ℕ} (hr : 1 ≤ r) :
    (evenNonzeroVecs r).card = genHammingBlockCount r := by
  rw [evenNonzeroVecs_def, Finset.card_erase_of_mem (by simp), card_evenWeightVecs hr,
    genHammingBlockCount_def]

/-- Canonical enumeration of `evenNonzeroVecs r` by `Fin (genHammingBlockCount r)` for `1 ≤ r`. -/
noncomputable def evenNonzeroVecEquiv (r : ℕ) (hr : 1 ≤ r) :
    Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe, card_evenNonzeroVecs hr])).symm

end GenHammingParams

section GenHammingPolyAndSet

/-- Top-block coordinate `⟨genHammingBlockCount r * k + a, _⟩` in `Fin (genHammingDim r k)`. -/
def ghTopCoord (r k : ℕ) (a : Fin r) : Fin (genHammingDim r k) :=
  ⟨genHammingBlockCount r * k + a.1, by rw [genHammingDim_def]; omega⟩

theorem ghTopCoord_def (r k : ℕ) (a : Fin r) :
    ghTopCoord r k a = ⟨genHammingBlockCount r * k + a.1, by rw [genHammingDim_def]; omega⟩ :=
  rfl

theorem ghTopCoord_injective (r k : ℕ) : Function.Injective (ghTopCoord r k) := by
  intro a b h
  have hv := congrArg (Fin.val (n := genHammingDim r k)) h
  dsimp only [ghTopCoord] at hv
  exact Fin.ext (by omega)

/-- Bottom-block coordinate `⟨i * k + j, _⟩` in `Fin (genHammingDim r k)`. -/
def ghBotCoord (r k : ℕ) (i : Fin (genHammingBlockCount r)) (j : Fin k) :
    Fin (genHammingDim r k) :=
  ⟨i.1 * k + j.1, by
    rw [genHammingDim_def]
    have hi : i.1 + 1 ≤ genHammingBlockCount r := i.isLt
    have hmul : i.1 * k + k ≤ genHammingBlockCount r * k := by
      simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k hi
    have hj := j.isLt
    omega⟩

theorem ghBotCoord_def (r k : ℕ) (i : Fin (genHammingBlockCount r)) (j : Fin k) :
    ghBotCoord r k i j = ⟨i.1 * k + j.1, by
      rw [genHammingDim_def]
      have hi : i.1 + 1 ≤ genHammingBlockCount r := i.isLt
      have hmul : i.1 * k + k ≤ genHammingBlockCount r * k := by
        simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k hi
      have hj := j.isLt
      omega⟩ := rfl

/-- Joint injectivity of `ghBotCoord r k` in `(i, j)`. -/
theorem ghBotCoord_injective (r k : ℕ) :
    Function.Injective (fun p : Fin (genHammingBlockCount r) × Fin k ↦ ghBotCoord r k p.1 p.2) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hv := congrArg (Fin.val (n := genHammingDim r k)) h
  dsimp only [ghBotCoord] at hv
  have hj1 := j₁.isLt
  have hj2 := j₂.isLt
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hm : i₁.1 * k + k ≤ i₂.1 * k := by
        simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k hlt
      omega
    · have hm : i₂.1 * k + k ≤ i₁.1 * k := by
        simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k hlt
      omega
  subst hi_eq
  have hj_eq : j₁.1 = j₂.1 := by omega
  exact Prod.ext rfl (Fin.ext hj_eq)

/-- Injectivity of `ghBotCoord r k i` in `j`. -/
theorem ghBotCoord_inj_j (r k : ℕ) (i : Fin (genHammingBlockCount r)) :
    Function.Injective (ghBotCoord r k i) := fun j₁ j₂ h ↦
  congrArg Prod.snd (@ghBotCoord_injective r k (i, j₁) (i, j₂) h)

/-- Finset of top-block coordinates in `Fin (genHammingDim r k)`. -/
def ghTopSet (r k : ℕ) : Finset (Fin (genHammingDim r k)) :=
  Finset.univ.image (ghTopCoord r k)

theorem ghTopSet_def (r k : ℕ) :
    ghTopSet r k = Finset.univ.image (ghTopCoord r k) := rfl

@[simp, grind =]
theorem mem_ghTopSet_iff {r k : ℕ} (x : Fin (genHammingDim r k)) :
    x ∈ ghTopSet r k ↔ ∃ a : Fin r, ghTopCoord r k a = x := by
  simp [ghTopSet_def]

/-- Finset of bottom-block coordinates for block `i` in `Fin (genHammingDim r k)`. -/
def ghBotBlock (r k : ℕ) (i : Fin (genHammingBlockCount r)) :
    Finset (Fin (genHammingDim r k)) :=
  Finset.univ.image (ghBotCoord r k i)

theorem ghBotBlock_def (r k : ℕ) (i : Fin (genHammingBlockCount r)) :
    ghBotBlock r k i = Finset.univ.image (ghBotCoord r k i) := rfl

@[simp, grind =]
theorem mem_ghBotBlock_iff {r k : ℕ} {i : Fin (genHammingBlockCount r)}
    (x : Fin (genHammingDim r k)) :
    x ∈ ghBotBlock r k i ↔ ∃ j : Fin k, ghBotCoord r k i j = x := by
  simp [ghBotBlock_def]

private lemma ghTopSet_card (r k : ℕ) : (ghTopSet r k).card = r := by
  rw [ghTopSet, Finset.card_image_of_injective _ (ghTopCoord_injective r k), Finset.card_fin]

private lemma ghBotBlock_card (r k : ℕ) (i : Fin (genHammingBlockCount r)) :
    (ghBotBlock r k i).card = k := by
  rw [ghBotBlock, Finset.card_image_of_injective _ (ghBotCoord_inj_j r k i), Finset.card_fin]

/-- Disjointness between `ghTopSet r k` and `ghBotBlock r k i`. -/
theorem gh_disj_top_bot (r k : ℕ) (i : Fin (genHammingBlockCount r)) :
    Disjoint (ghTopSet r k) (ghBotBlock r k i) := by
  rw [Finset.disjoint_left]
  intro x hxT hxB
  rcases Finset.mem_image.mp hxT with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hxB with ⟨j, _, hj⟩
  have hv := congrArg (Fin.val (n := genHammingDim r k)) hj
  dsimp only [ghTopCoord, ghBotCoord] at hv
  have hi : i.1 + 1 ≤ genHammingBlockCount r := i.isLt
  have hmul : i.1 * k + k ≤ genHammingBlockCount r * k := by
    simpa [Nat.add_one_mul] using Nat.mul_le_mul_right k hi
  have hjlt := j.isLt
  omega

/-- Disjointness between distinct bottom blocks `ghBotBlock r k i₁` and `ghBotBlock r k i₂`. -/
theorem gh_disj_bot_bot {r k : ℕ} {i₁ i₂ : Fin (genHammingBlockCount r)} (hne : i₁ ≠ i₂) :
    Disjoint (ghBotBlock r k i₁) (ghBotBlock r k i₂) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
  rcases Finset.mem_image.mp hx2 with ⟨j₂, _, hj⟩
  exact hne (congrArg Prod.fst (@ghBotCoord_injective r k (i₁, j₁) (i₂, j₂) hj.symm))

/-- Every coordinate `x : Fin (genHammingDim r k)` belongs to `ghTopSet r k` or some
`ghBotBlock r k i`. -/
theorem gh_cov (r k : ℕ) (x : Fin (genHammingDim r k)) :
    x ∈ ghTopSet r k ∨ ∃ i, x ∈ ghBotBlock r k i := by
  have hxlt : x.1 < genHammingBlockCount r * k + r := by simpa [genHammingDim_def] using x.isLt
  rcases lt_or_ge x.1 (genHammingBlockCount r * k) with hlt | hge
  · have hkpos : 0 < k := by
      by_contra hk0
      have hk : k = 0 := by omega
      simp [hk] at hlt
    have hi : x.1 / k < genHammingBlockCount r :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj : x.1 % k < k := Nat.mod_lt _ hkpos
    right
    refine ⟨⟨x.1 / k, hi⟩, Finset.mem_image.mpr ⟨⟨x.1 % k, hj⟩, Finset.mem_univ _, ?_⟩⟩
    ext
    dsimp only [ghBotCoord]
    rw [mul_comm (x.1 / k) k, Nat.div_add_mod]
  · left
    have ha : x.1 - genHammingBlockCount r * k < r := by omega
    exact Finset.mem_image.mpr ⟨⟨x.1 - genHammingBlockCount r * k, ha⟩, Finset.mem_univ _,
      Fin.ext (by dsimp only [ghTopCoord]; omega)⟩

/-- Restriction of `v : Fin (genHammingDim r k) → ZMod 2` to the top block `Fin r`. -/
def ghTopVec {r k : ℕ} (v : Fin (genHammingDim r k) → ZMod 2) : Fin r → ZMod 2 :=
  fun a ↦ v (ghTopCoord r k a)

theorem ghTopVec_def {r k : ℕ} (v : Fin (genHammingDim r k) → ZMod 2) :
    ghTopVec v = fun a ↦ v (ghTopCoord r k a) := rfl

@[simp, grind =]
theorem ghTopVec_apply {r k : ℕ} (v : Fin (genHammingDim r k) → ZMod 2) (a : Fin r) :
    ghTopVec v a = v (ghTopCoord r k a) := rfl

/-- Restriction of `v : Fin (genHammingDim r k) → ZMod 2` to bottom block `i : Fin m`. -/
def ghBotVec {r k : ℕ} (v : Fin (genHammingDim r k) → ZMod 2)
    (i : Fin (genHammingBlockCount r)) : Fin k → ZMod 2 :=
  fun j ↦ v (ghBotCoord r k i j)

theorem ghBotVec_def {r k : ℕ} (v : Fin (genHammingDim r k) → ZMod 2)
    (i : Fin (genHammingBlockCount r)) :
    ghBotVec v i = fun j ↦ v (ghBotCoord r k i j) := rfl

@[simp, grind =]
theorem ghBotVec_apply {r k : ℕ} (v : Fin (genHammingDim r k) → ZMod 2)
    (i : Fin (genHammingBlockCount r)) (j : Fin k) :
    ghBotVec v i j = v (ghBotCoord r k i j) := rfl

namespace ParityPolyRing

/-- Monomial `∏ a : Fin r, genX (ghTopCoord r k a) ^ (s a).val` corresponding to `s : Fin r →
ZMod 2`. -/
noncomputable def genHammingTopMonom (r k : ℕ) (s : Fin r → ZMod 2) :
    ParityPolyRing (Fin (genHammingDim r k)) :=
  ∏ a : Fin r, genX (ghTopCoord r k a) ^ (s a).val

theorem genHammingTopMonom_def (r k : ℕ) (s : Fin r → ZMod 2) :
    genHammingTopMonom r k s = ∏ a : Fin r, genX (ghTopCoord r k a) ^ (s a).val := rfl

private def ghTopSupp (r k : ℕ) (s : Fin r → ZMod 2) : Finset (Fin (genHammingDim r k)) :=
  (Finset.univ.filter fun a : Fin r ↦ s a = 1).image (ghTopCoord r k)

private lemma genHammingTopMonom_eq_monom (r k : ℕ) (s : Fin r → ZMod 2) :
    genHammingTopMonom r k s = monom (ghTopSupp r k s) := by
  rw [genHammingTopMonom_def, monom_def, ghTopSupp,
    Finset.prod_image (fun a _ b _ hab ↦ ghTopCoord_injective r k hab), Finset.prod_filter]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rcases zmod2_eq_zero_or_one (s a) with h | h <;> simp [h, ZMod.val_one]

private lemma ghTopSupp_disj_bot (r k : ℕ) (s : Fin r → ZMod 2)
    (i : Fin (genHammingBlockCount r)) :
    Disjoint (ghTopSupp r k s) (ghBotBlock r k i) :=
  (gh_disj_top_bot r k i).mono_left fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ a)

/-- The generalized Hamming polynomial `f_{r,k}` parameterized by any bijection `e` enumerating
`evenNonzeroVecs r`. -/
noncomputable def genHammingPolyWith (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    ParityPolyRing (Fin (genHammingDim r k)) :=
  (∏ a : Fin r, (genX (ghTopCoord r k a) + 1)) +
    ∑ i : Fin (genHammingBlockCount r),
      genHammingTopMonom r k (e i).1 * ∏ j : Fin k, (genX (ghBotCoord r k i j) + 1)

theorem genHammingPolyWith_def (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    genHammingPolyWith r k e =
      (∏ a : Fin r, (genX (ghTopCoord r k a) + 1)) +
        ∑ i : Fin (genHammingBlockCount r),
          genHammingTopMonom r k (e i).1 * ∏ j : Fin k, (genX (ghBotCoord r k i j) + 1) :=
  rfl

/-- Canonical generalized Hamming polynomial `f_{r,k} ∈ P_{mk+r}` for `1 ≤ r`. -/
noncomputable def genHammingPoly (r k : ℕ) (hr : 1 ≤ r) :
    ParityPolyRing (Fin (genHammingDim r k)) :=
  genHammingPolyWith r k (evenNonzeroVecEquiv r hr)

theorem genHammingPoly_def (r k : ℕ) (hr : 1 ≤ r) :
    genHammingPoly r k hr = genHammingPolyWith r k (evenNonzeroVecEquiv r hr) := rfl

private lemma gh_poly_eq_shifted (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    genHammingPolyWith r k e =
      shiftedMonom (ghTopSet r k) +
        ∑ i : Fin (genHammingBlockCount r),
          monom (ghTopSupp r k (e i).1) * shiftedMonom (ghBotBlock r k i) := by
  rw [genHammingPolyWith_def]
  congr 1
  · rw [shiftedMonom_def, ghTopSet,
      Finset.prod_image (fun a _ b _ hab ↦ ghTopCoord_injective r k hab)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [genHammingTopMonom_eq_monom, shiftedMonom_def, ghBotBlock,
      Finset.prod_image (fun a _ b _ hab ↦ ghBotCoord_inj_j r k i hab)]

private lemma gh_cond_short (r k : ℕ) (v : Fin (genHammingDim r k) → ZMod 2) :
    (∀ x, v x = 1 → x ∈ ghTopSet r k) ↔ ∀ i, ghBotVec v i = 0 := by
  constructor
  · intro hall i
    ext j
    by_contra hnz
    exact Finset.disjoint_left.mp (gh_disj_top_bot r k i)
      (hall _ (zmod2_eq_one_of_ne_zero hnz)) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · intro hbot x hx1
    rcases gh_cov r k x with hT | ⟨i, hB⟩
    · exact hT
    · rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      have h0 := congrFun (hbot i) j
      dsimp only [ghBotVec, Pi.zero_apply] at h0
      rw [h0] at hx1
      exact absurd hx1 zero_ne_one

private lemma gh_cond_long (r k : ℕ) (s : Fin r → ZMod 2) (i : Fin (genHammingBlockCount r))
    (v : Fin (genHammingDim r k) → ZMod 2) :
    ((∀ x ∈ ghTopSupp r k s, v x = 1) ∧
      (∀ x ∉ ghTopSupp r k s, v x = 1 → x ∈ ghBotBlock r k i)) ↔
      ghTopVec v = s ∧ ∀ i' ≠ i, ghBotVec v i' = 0 := by
  constructor
  · rintro ⟨hs, hrest⟩
    refine ⟨?_, fun i' hne ↦ ?_⟩
    · ext a
      rcases zmod2_eq_zero_or_one (s a) with hsa | hsa
      · by_contra hnz
        have hnot : ghTopCoord r k a ∉ ghTopSupp r k s := by
          intro hm
          rcases Finset.mem_image.mp hm with ⟨b, hb, hba⟩
          have hab := ghTopCoord_injective r k hba
          subst hab
          have hb1 := (Finset.mem_filter.mp hb).2
          rw [hsa] at hb1
          exact zero_ne_one hb1
        have hnz' : v (ghTopCoord r k a) ≠ 0 := by
          intro hz
          apply hnz
          change v (ghTopCoord r k a) = s a
          rw [hz, hsa]
        have hmemB := hrest _ hnot (zmod2_eq_one_of_ne_zero hnz')
        exact Finset.disjoint_left.mp (gh_disj_top_bot r k i)
          (Finset.mem_image_of_mem _ (Finset.mem_univ a)) hmemB
      · rw [hsa]
        exact hs _ (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsa⟩, rfl⟩)
    · ext j
      by_contra hnz
      have hnot : ghBotCoord r k i' j ∉ ghTopSupp r k s := fun hm ↦
        Finset.disjoint_left.mp (ghTopSupp_disj_bot r k s i') hm
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hmemB := hrest _ hnot (zmod2_eq_one_of_ne_zero hnz)
      exact Finset.disjoint_left.mp (gh_disj_bot_bot hne)
        (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hmemB
  · rintro ⟨htop, hbot⟩
    refine ⟨fun x hx ↦ ?_, fun x hnot hx1 ↦ ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have hta : v (ghTopCoord r k a) = s a := congrFun htop a
      rw [hta]
      exact (Finset.mem_filter.mp ha).2
    · rcases gh_cov r k x with hT | ⟨i', hi'⟩
      · rcases Finset.mem_image.mp hT with ⟨a, _, rfl⟩
        have hta : s a = 1 := by rw [← congrFun htop a]; exact hx1
        exact absurd (Finset.mem_image.mpr
          ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hta⟩, rfl⟩) hnot
      · by_cases heq : i' = i
        · exact heq ▸ hi'
        · rcases Finset.mem_image.mp hi' with ⟨j, _, rfl⟩
          have hz := congrFun (hbot i' heq) j
          dsimp only [ghBotVec, Pi.zero_apply] at hz
          rw [hz] at hx1
          exact absurd hx1 zero_ne_one

private lemma gh_coeff_iff (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r})
    (v : Fin (genHammingDim r k) → ZMod 2) :
    (wordSpaceEquiv (Fin (genHammingDim r k))).symm (genHammingPolyWith r k e) v = 1 ↔
      ((∀ i, ghBotVec v i = 0) ∧ (ghTopVec v = 0 ∨ ∑ a, ghTopVec v a = 1)) ∨
        ∃ i₀, ghBotVec v i₀ ≠ 0 ∧ (∀ i' ≠ i₀, ghBotVec v i' = 0) ∧
          ghTopVec v = (e i₀).1 := by
  rw [gh_poly_eq_shifted, map_add, map_sum, Pi.add_apply, Finset.sum_apply,
    coeff_shiftedMonom_eq, ite_congr (propext (gh_cond_short r k v)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  have hsum : (∑ i : Fin (genHammingBlockCount r),
      (wordSpaceEquiv (Fin (genHammingDim r k))).symm
        (monom (ghTopSupp r k (e i).1) * shiftedMonom (ghBotBlock r k i)) v) =
      ∑ i : Fin (genHammingBlockCount r),
        if ghTopVec v = (e i).1 ∧ ∀ i' ≠ i, ghBotVec v i' = 0 then 1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coeff_shiftedMonom_mul_monom _ _ (ghTopSupp_disj_bot r k (e i).1 i),
      ite_congr (propext (gh_cond_long r k (e i).1 i v)) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  rw [hsum]
  by_cases hbot0 : ∀ i, ghBotVec v i = 0
  · rw [ite_eq_left hbot0]
    have hbot_if : ∀ i, (ghTopVec v = (e i).1 ∧ ∀ i' ≠ i, ghBotVec v i' = 0) ↔
        ghTopVec v = (e i).1 := fun i ↦ ⟨And.left, fun h ↦ ⟨h, fun i' _ ↦ hbot0 i'⟩⟩
    have hsum2 : (∑ i : Fin (genHammingBlockCount r),
        if ghTopVec v = (e i).1 ∧ ∀ i' ≠ i, ghBotVec v i' = 0 then (1 : ZMod 2) else 0) =
        if ghTopVec v ∈ evenNonzeroVecs r then 1 else 0 := by
      by_cases hmem : ghTopVec v ∈ evenNonzeroVecs r
      · rw [ite_eq_left hmem]
        let i0 := e.symm ⟨ghTopVec v, hmem⟩
        have hi0 : (e i0).1 = ghTopVec v :=
          congrArg (Subtype.val : {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r} → _)
            (e.apply_symm_apply ⟨ghTopVec v, hmem⟩)
        rw [Finset.sum_eq_single i0]
        · rw [ite_eq_left ((hbot_if i0).mpr hi0.symm)]
        · intro i _ hne
          refine ite_eq_right fun hc ↦ hne ?_
          apply e.injective
          exact Subtype.ext (((hbot_if i).mp hc).symm.trans hi0.symm)
        · intro habs; exact absurd (Finset.mem_univ i0) habs
      · rw [ite_eq_right hmem, Finset.sum_eq_zero]
        intro i _
        refine ite_eq_right fun hc ↦ hmem ?_
        rw [(hbot_if i).mp hc]
        exact (e i).2
    rw [hsum2]
    rcases zmod2_eq_zero_or_one (∑ a, ghTopVec v a) with hw | hw
    · by_cases htz : ghTopVec v = 0
      · have hnot : ghTopVec v ∉ evenNonzeroVecs r := by
          rw [mem_evenNonzeroVecs_iff]; exact fun ⟨h, _⟩ ↦ h htz
        rw [ite_eq_right hnot, add_zero]
        exact iff_of_true rfl (Or.inl ⟨hbot0, Or.inl htz⟩)
      · have hm : ghTopVec v ∈ evenNonzeroVecs r := (mem_evenNonzeroVecs_iff _).mpr ⟨htz, hw⟩
        rw [ite_eq_left hm, CharTwo.add_self_eq_zero]
        refine ⟨fun h ↦ absurd h zero_ne_one, ?_⟩
        rintro (⟨_, htop0 | hsum1⟩ | ⟨i₀, hi₀, _⟩)
        · exact absurd htop0 htz
        · exact absurd (hw.symm.trans hsum1) zero_ne_one
        · exact absurd (hbot0 i₀) hi₀
    · have hnot : ghTopVec v ∉ evenNonzeroVecs r := by
        rw [mem_evenNonzeroVecs_iff]
        exact fun ⟨_, h0⟩ ↦ one_ne_zero (hw.symm.trans h0)
      rw [ite_eq_right hnot, add_zero]
      exact iff_of_true rfl (Or.inl ⟨hbot0, Or.inr hw⟩)
  · rw [ite_eq_right hbot0, zero_add]
    have hex : ∃ i₀, ghBotVec v i₀ ≠ 0 := by push Not at hbot0; exact hbot0
    obtain ⟨i₀, hi₀⟩ := hex
    have hother : ∀ i ≠ i₀,
        (if ghTopVec v = (e i).1 ∧ ∀ i' ≠ i, ghBotVec v i' = 0 then (1 : ZMod 2) else 0) = 0 := by
      intro i hne
      exact ite_eq_right fun h ↦ hi₀ (h.2 i₀ hne.symm)
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ hother i hne)
      (fun habs ↦ absurd (Finset.mem_univ i₀) habs)]
    by_cases hcond : ghTopVec v = (e i₀).1 ∧ ∀ i' ≠ i₀, ghBotVec v i' = 0
    · rw [ite_eq_left hcond]
      simp only [true_iff]
      right
      exact ⟨i₀, hi₀, hcond.2, hcond.1⟩
    · rw [ite_eq_right hcond]
      simp only [zero_ne_one, false_iff, not_or, not_exists, not_and]
      refine ⟨fun h ↦ absurd h hbot0, fun i' hi' hrest htop ↦ ?_⟩
      by_cases heq : i' = i₀
      · subst heq; exact hcond ⟨htop, hrest⟩
      · exact hi₀ (hrest i₀ (Ne.symm heq))

/-- `0` lies in `polySupport (genHammingPolyWith r k e)`. -/
theorem zero_mem_polySupport_genHammingPolyWith (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    (0 : Fin (genHammingDim r k) → ZMod 2) ∈ polySupport (genHammingPolyWith r k e) := by
  rw [mem_polySupport_iff, gh_coeff_iff]
  left
  refine ⟨fun _ ↦ rfl, Or.inl rfl⟩

end ParityPolyRing

/-- The nonzero support set `S_{r,k}` for `genHammingPolyWith r k e`. -/
noncomputable def genHammingSetWith (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    Finset (Fin (genHammingDim r k) → ZMod 2) :=
  ParityPolyRing.polySupport (ParityPolyRing.genHammingPolyWith r k e) \ {0}

theorem genHammingSetWith_def (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    genHammingSetWith r k e =
      ParityPolyRing.polySupport (ParityPolyRing.genHammingPolyWith r k e) \ {0} := rfl

/-- Canonical nonzero support set `S_{r,k} ⊆ F₂^{mk+r}` for `1 ≤ r`. -/
noncomputable def genHammingSet (r k : ℕ) (hr : 1 ≤ r) :
    Finset (Fin (genHammingDim r k) → ZMod 2) :=
  genHammingSetWith r k (evenNonzeroVecEquiv r hr)

theorem genHammingSet_def (r k : ℕ) (hr : 1 ≤ r) :
    genHammingSet r k hr = genHammingSetWith r k (evenNonzeroVecEquiv r hr) := rfl

/-- `0 ∉ genHammingSetWith r k e`. -/
theorem zero_notMem_genHammingSetWith (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    (0 : Fin (genHammingDim r k) → ZMod 2) ∉ genHammingSetWith r k e := by
  simp [genHammingSetWith_def]

/-- `0 ∉ genHammingSet r k hr`. -/
theorem zero_notMem_genHammingSet (r k : ℕ) (hr : 1 ≤ r) :
    (0 : Fin (genHammingDim r k) → ZMod 2) ∉ genHammingSet r k hr :=
  zero_notMem_genHammingSetWith r k _

/-- `polyOfSubset (insert 0 (genHammingSetWith r k e)) = genHammingPolyWith r k e`. -/
theorem ParityPolyRing.polyOfSubset_genHammingSetWith (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    ParityPolyRing.polyOfSubset (insert 0 (genHammingSetWith r k e)) =
      ParityPolyRing.genHammingPolyWith r k e := by
  rw [genHammingSetWith_def]
  exact ParityPolyRing.polyOfSubset_sdiff_zero_eq
    (ParityPolyRing.zero_mem_polySupport_genHammingPolyWith r k e)

/-- `polyOfSubset (insert 0 (genHammingSet r k hr)) = genHammingPoly r k hr`. -/
theorem ParityPolyRing.polyOfSubset_genHammingSet (r k : ℕ) (hr : 1 ≤ r) :
    ParityPolyRing.polyOfSubset (insert 0 (genHammingSet r k hr)) =
      ParityPolyRing.genHammingPoly r k hr :=
  ParityPolyRing.polyOfSubset_genHammingSetWith r k _

/-- Membership characterization for `genHammingSetWith r k e`. -/
theorem mem_genHammingSetWith_iff (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r})
    (v : Fin (genHammingDim r k) → ZMod 2) :
    v ∈ genHammingSetWith r k e ↔
      ((∀ i, ghBotVec v i = 0) ∧ ∑ a, ghTopVec v a = 1) ∨
        ∃ i₀, ghBotVec v i₀ ≠ 0 ∧ (∀ i' ≠ i₀, ghBotVec v i' = 0) ∧
          ghTopVec v = (e i₀).1 := by
  rw [genHammingSetWith_def, Finset.mem_sdiff, Finset.mem_singleton,
    ParityPolyRing.mem_polySupport_iff, ParityPolyRing.gh_coeff_iff]
  constructor
  · rintro ⟨(⟨hb, htop0 | hsum⟩ | hL), hv0⟩
    · exfalso; apply hv0
      ext x
      rcases gh_cov r k x with hT | ⟨i, hB⟩
      · rcases Finset.mem_image.mp hT with ⟨a, _, rfl⟩
        exact congrFun htop0 a
      · rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
        exact congrFun (hb i) j
    · exact Or.inl ⟨hb, hsum⟩
    · exact Or.inr hL
  · rintro (⟨hb, hsum⟩ | ⟨i₀, hnz, hrest, htop⟩)
    · refine ⟨Or.inl ⟨hb, Or.inr hsum⟩, fun hv0 ↦ ?_⟩
      subst hv0
      simp [ghTopVec] at hsum
    · refine ⟨Or.inr ⟨i₀, hnz, hrest, htop⟩, fun hv0 ↦ hnz ?_⟩
      subst hv0; rfl

end GenHammingPolyAndSet

section GenHammingTriangleFree

private lemma ghTopVec_add {r k : ℕ} (u v : Fin (genHammingDim r k) → ZMod 2) :
    ghTopVec (u + v) = ghTopVec u + ghTopVec v := rfl

private lemma ghBotVec_add {r k : ℕ} (u v : Fin (genHammingDim r k) → ZMod 2)
    (i : Fin (genHammingBlockCount r)) :
    ghBotVec (u + v) i = ghBotVec u i + ghBotVec v i := rfl

private lemma gh_three_long_contradiction {r k : ℕ}
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r})
    {w₁ w₂ w₃ : Fin (genHammingDim r k) → ZMod 2} (hsum : w₁ + w₂ + w₃ = 0)
    {i₁ i₂ i₃ : Fin (genHammingBlockCount r)}
    (h1 : ghBotVec w₁ i₁ ≠ 0 ∧ (∀ i' ≠ i₁, ghBotVec w₁ i' = 0) ∧ ghTopVec w₁ = (e i₁).1)
    (h2 : ghBotVec w₂ i₂ ≠ 0 ∧ (∀ i' ≠ i₂, ghBotVec w₂ i' = 0) ∧ ghTopVec w₂ = (e i₂).1)
    (h3 : ghBotVec w₃ i₃ ≠ 0 ∧ (∀ i' ≠ i₃, ghBotVec w₃ i' = 0) ∧ ghTopVec w₃ = (e i₃).1) :
    False := by
  by_cases h12 : i₁ = i₂
  · by_cases h23 : i₂ = i₃
    · subst h12; subst h23
      have htop : ghTopVec w₁ + ghTopVec w₂ + ghTopVec w₃ = 0 := by
        rw [← ghTopVec_add, ← ghTopVec_add, hsum]; rfl
      have hself : (e i₁).1 + (e i₁).1 = 0 := by ext a; exact CharTwo.add_self_eq_zero _
      rw [h1.2.2, h2.2.2, h3.2.2, add_assoc, hself, add_zero] at htop
      exact ((mem_evenNonzeroVecs_iff _).mp (e i₁).2).1 htop
    · have hbot : ghBotVec w₁ i₃ + ghBotVec w₂ i₃ + ghBotVec w₃ i₃ = 0 := by
        rw [← ghBotVec_add, ← ghBotVec_add, hsum]; rfl
      rw [h1.2.1 i₃ (h12 ▸ Ne.symm h23), h2.2.1 i₃ (Ne.symm h23), zero_add, zero_add] at hbot
      exact h3.1 hbot
  · by_cases h13 : i₁ = i₃
    · have hbot : ghBotVec w₁ i₂ + ghBotVec w₂ i₂ + ghBotVec w₃ i₂ = 0 := by
        rw [← ghBotVec_add, ← ghBotVec_add, hsum]; rfl
      rw [h1.2.1 i₂ (Ne.symm h12), h3.2.1 i₂ (h13 ▸ Ne.symm h12), zero_add, add_zero] at hbot
      exact h2.1 hbot
    · have hbot : ghBotVec w₁ i₁ + ghBotVec w₂ i₁ + ghBotVec w₃ i₁ = 0 := by
        rw [← ghBotVec_add, ← ghBotVec_add, hsum]; rfl
      rw [h2.2.1 i₁ h12, h3.2.1 i₁ h13, add_zero, add_zero] at hbot
      exact h1.1 hbot

/-- No three vectors in `genHammingSetWith r k e` sum to zero. -/
theorem genHammingSetWith_sum_ne_zero (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    ∀ w₁ ∈ genHammingSetWith r k e, ∀ w₂ ∈ genHammingSetWith r k e,
      ∀ w₃ ∈ genHammingSetWith r k e, w₁ + w₂ + w₃ ≠ 0 := by
  intro w₁ hw₁ w₂ hw₂ w₃ hw₃ hsum
  have h1 := (mem_genHammingSetWith_iff r k e w₁).mp hw₁
  have h2 := (mem_genHammingSetWith_iff r k e w₂).mp hw₂
  have h3 := (mem_genHammingSetWith_iff r k e w₃).mp hw₃
  have htop_sum : (∑ a, ghTopVec w₁ a) + (∑ a, ghTopVec w₂ a) + (∑ a, ghTopVec w₃ a) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun a _ ↦ congrFun (congrArg ghTopVec hsum) a
  have hparity : ∀ w : Fin (genHammingDim r k) → ZMod 2,
      (∃ i₀, ghBotVec w i₀ ≠ 0 ∧ (∀ i' ≠ i₀, ghBotVec w i' = 0) ∧
        ghTopVec w = (e i₀).1) → ∑ a, ghTopVec w a = 0 := by
    rintro w ⟨i₀, _, _, htop⟩
    rw [htop]
    exact ((mem_evenNonzeroVecs_iff _).mp (e i₀).2).2
  have htwo_short_one_long : ∀ {u v w : Fin (genHammingDim r k) → ZMod 2},
      ((∀ i, ghBotVec u i = 0) ∧ ∑ a, ghTopVec u a = 1) →
      ((∀ i, ghBotVec v i = 0) ∧ ∑ a, ghTopVec v a = 1) →
      (∃ i₀, ghBotVec w i₀ ≠ 0 ∧ (∀ i' ≠ i₀, ghBotVec w i' = 0) ∧ ghTopVec w = (e i₀).1) →
      u + v + w = 0 → False := by
    rintro u v w ⟨hu, _⟩ ⟨hv, _⟩ ⟨i₀, hw, _⟩ huvw
    have hbot : ghBotVec u i₀ + ghBotVec v i₀ + ghBotVec w i₀ = 0 := by
      rw [← ghBotVec_add, ← ghBotVec_add, huvw]; rfl
    rw [hu i₀, hv i₀, zero_add, zero_add] at hbot
    exact hw hbot
  rcases h1 with ⟨hb1, hs1⟩ | hL1 <;> rcases h2 with ⟨hb2, hs2⟩ | hL2 <;>
    rcases h3 with ⟨hb3, hs3⟩ | hL3
  · rw [hs1, hs2, hs3] at htop_sum; exact absurd htop_sum (by decide)
  · exact htwo_short_one_long ⟨hb1, hs1⟩ ⟨hb2, hs2⟩ hL3 hsum
  · exact htwo_short_one_long ⟨hb1, hs1⟩ ⟨hb3, hs3⟩ hL2 (by rw [← hsum]; abel)
  · rw [hs1, hparity w₂ hL2, hparity w₃ hL3] at htop_sum; exact absurd htop_sum (by decide)
  · exact htwo_short_one_long ⟨hb2, hs2⟩ ⟨hb3, hs3⟩ hL1 (by rw [← hsum]; abel)
  · rw [hparity w₁ hL1, hs2, hparity w₃ hL3] at htop_sum; exact absurd htop_sum (by decide)
  · rw [hparity w₁ hL1, hparity w₂ hL2, hs3] at htop_sum; exact absurd htop_sum (by decide)
  · obtain ⟨i₁, hL1'⟩ := hL1; obtain ⟨i₂, hL2'⟩ := hL2; obtain ⟨i₃, hL3'⟩ := hL3
    exact gh_three_long_contradiction e hsum hL1' hL2' hL3'

/-- Any three distinct vectors in `genHammingSet r k hr` are linearly independent over `ZMod 2`. -/
theorem linearIndependent_three_genHammingSet (r k : ℕ) (hr : 1 ≤ r)
    {w₁ w₂ w₃ : Fin (genHammingDim r k) → ZMod 2}
    (hw₁ : w₁ ∈ genHammingSet r k hr) (hw₂ : w₂ ∈ genHammingSet r k hr)
    (hw₃ : w₃ ∈ genHammingSet r k hr) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) :
    LinearIndependent (ZMod 2) ![w₁, w₂, w₃] :=
  linearIndependent_three_of_sum_ne_zero (zero_notMem_genHammingSet r k hr)
    (genHammingSetWith_sum_ne_zero r k _) hw₁ hw₂ hw₃ h12 h13 h23

/-- The Cayley graph `SimpleGraph.addCayley (genHammingSetWith r k e)` is triangle-free. -/
theorem cliqueFree_three_genHammingWith (r k : ℕ)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    (addCayley (genHammingSetWith r k e : Set (Fin (genHammingDim r k) → ZMod 2))).CliqueFree 3 :=
  cliqueFree_three_addCayley_of_linearIndep (zero_notMem_genHammingSetWith r k e)
    fun _ _ _ hw₁ hw₂ hw₃ h12 h13 h23 ↦
      linearIndependent_three_of_sum_ne_zero (zero_notMem_genHammingSetWith r k e)
        (genHammingSetWith_sum_ne_zero r k e) hw₁ hw₂ hw₃ h12 h13 h23

/-- The Cayley graph `SimpleGraph.addCayley (genHammingSet r k hr)` is triangle-free. -/
theorem cliqueFree_three_genHamming (r k : ℕ) (hr : 1 ≤ r) :
    (addCayley (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2))).CliqueFree 3 :=
  cliqueFree_three_genHammingWith r k (evenNonzeroVecEquiv r hr)

/-- The linear code checked by `cosetParityMatrix (addCayley (genHammingSet r k hr))` is a binary
storage code on `addCayley (genHammingSet r k hr)`. -/
theorem isStorageCode_genHamming (r k : ℕ) (hr : 1 ≤ r) :
    IsStorageCode
      (addCayley (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2)))
      ((cosetParityMatrix (addCayley (genHammingSet r k hr :
        Set (Fin (genHammingDim r k) → ZMod 2)))).checkedBy :
          Set ((Fin (genHammingDim r k) → ZMod 2) → ZMod 2)) :=
  isStorageCode_checkedBy_cosetParityMatrix _

/-- Linear equivalence between the generalized Hamming storage code and
`annIdeal (genHammingPoly r k hr)`. -/
noncomputable def checkedByGenHammingEquivAnnIdeal (r k : ℕ) (hr : 1 ≤ r) :
    (cosetParityMatrix
      (addCayley (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2)))).checkedBy
      ≃ₗ[ZMod 2]
      (ParityPolyRing.annIdeal (ParityPolyRing.genHammingPoly r k hr) :
        Ideal (ParityPolyRing (Fin (genHammingDim r k)))) :=
  checkedByAddCayleyEquivAnnIdeal (zero_notMem_genHammingSet r k hr)
    (ParityPolyRing.polyOfSubset_genHammingSet r k hr)

end GenHammingTriangleFree

section GenHammingRates

namespace ParityPolyRing

/-- Lower-bound ideal
`(∑_{a=1}^r ⟨x_{mk+a}+1⟩) * ∏_{i=0}^{m-1} ∑_{j=1}^k ⟨x_{ik+j}+1⟩` in `P_{mk+r}`. -/
noncomputable def genHammingIdeal (r k : ℕ) : Ideal (ParityPolyRing (Fin (genHammingDim r k))) :=
  (∑ a : Fin r, Ideal.span {genX (ghTopCoord r k a) + 1}) *
    ∏ i : Fin (genHammingBlockCount r), ∑ j : Fin k, Ideal.span {genX (ghBotCoord r k i j) + 1}

theorem genHammingIdeal_def (r k : ℕ) :
    genHammingIdeal r k =
      (∑ a : Fin r, Ideal.span {genX (ghTopCoord r k a) + 1}) *
        ∏ i : Fin (genHammingBlockCount r),
          ∑ j : Fin k, Ideal.span {genX (ghBotCoord r k i j) + 1} := rfl

private noncomputable def ghVars (r k : ℕ) : Option (Fin (genHammingBlockCount r)) →
    Finset (Fin (genHammingDim r k))
  | none => ghTopSet r k
  | some i => ghBotBlock r k i

private lemma ghVars_pairwise_disjoint (r k : ℕ) :
    ((Finset.univ : Finset (Option (Fin (genHammingBlockCount r)))) :
      Set (Option (Fin (genHammingBlockCount r)))).Pairwise
      (Function.onFun Disjoint (ghVars r k)) := by
  intro a _ b _ hab
  rcases a with _ | i <;> rcases b with _ | j
  · exact absurd rfl hab
  · exact gh_disj_top_bot r k j
  · exact (gh_disj_top_bot r k i).symm
  · exact gh_disj_bot_bot fun hij ↦ hab (congrArg some hij)

private lemma gh_ideal_eq_prod (r k : ℕ) :
    genHammingIdeal r k =
      ∏ o : Option (Fin (genHammingBlockCount r)), ∑ x ∈ ghVars r k o, Ideal.span {genX x + 1} := by
  rw [genHammingIdeal_def, Fintype.prod_option]
  dsimp only [ghVars]
  rw [sum_span_genX_add_one_image (ghTopCoord r k)]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ sum_span_genX_add_one_image (ghBotCoord r k i)

private lemma genX_add_one_mul_shiftedMonom_gh {ι : Type*}
    {i : ι} {s : Finset ι} (hi : i ∈ s) :
    (genX i + 1) * shiftedMonom s = 0 := by
  classical
  rw [shiftedMonom_def, ← Finset.mul_prod_erase s _ hi, ← mul_assoc, ← sq, genX_add_one_sq,
    zero_mul]

/-- Algebraic ideal inclusion `genHammingIdeal r k ≤ annIdeal (genHammingPolyWith r k e)` for
`1 ≤ r`. -/
theorem genHamming_ideal_inclusion_with (r k : ℕ) (hr : 1 ≤ r)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    genHammingIdeal r k ≤ annIdeal (genHammingPolyWith r k e) := by
  have : Nonempty (Fin (genHammingDim r k)) := ⟨⟨0, by rw [genHammingDim_def]; omega⟩⟩
  rw [gh_ideal_eq_prod]
  refine prod_sum_span_le_annIdeal Finset.univ (ghVars r k) (genHammingPolyWith r k e)
    fun g hg ↦ ?_
  have hT : g none ∈ ghTopSet r k := hg none (Finset.mem_univ _)
  have hB : ∀ i, g (some i) ∈ ghBotBlock r k i := fun i ↦ hg (some i) (Finset.mem_univ _)
  rw [Fintype.prod_option, gh_poly_eq_shifted r k e, mul_add]
  have hshort : (genX (g none) + 1) * (∏ i, (genX (g (some i)) + 1)) *
      shiftedMonom (ghTopSet r k) = 0 := by
    calc (genX (g none) + 1) * (∏ i, (genX (g (some i)) + 1)) * shiftedMonom (ghTopSet r k)
        = ((genX (g none) + 1) * shiftedMonom (ghTopSet r k)) *
            ∏ i, (genX (g (some i)) + 1) := by ring
      _ = 0 := by rw [genX_add_one_mul_shiftedMonom_gh hT, zero_mul]
  have hlong : (genX (g none) + 1) * (∏ i, (genX (g (some i)) + 1)) *
      (∑ i : Fin (genHammingBlockCount r),
        monom (ghTopSupp r k (e i).1) * shiftedMonom (ghBotBlock r k i)) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpi := (Finset.mul_prod_erase Finset.univ
      (fun m : Fin (genHammingBlockCount r) ↦ (genX (g (some m)) + 1 :
        ParityPolyRing (Fin (genHammingDim r k)))) (Finset.mem_univ i)).symm
    rw [hpi]
    calc (genX (g none) + 1) *
          ((genX (g (some i)) + 1) * ∏ m ∈ Finset.univ.erase i, (genX (g (some m)) + 1)) *
          (monom (ghTopSupp r k (e i).1) * shiftedMonom (ghBotBlock r k i))
        = ((genX (g (some i)) + 1) * shiftedMonom (ghBotBlock r k i)) *
            ((genX (g none) + 1) * (∏ m ∈ Finset.univ.erase i, (genX (g (some m)) + 1)) *
              monom (ghTopSupp r k (e i).1)) := by ring
      _ = 0 := by rw [genX_add_one_mul_shiftedMonom_gh (hB i), zero_mul]
  rw [hshort, hlong, zero_add]

/-- Ideal rate of `genHammingIdeal r k` equals `(1 - 1 / 2 ^ r) * (1 - 1 / 2 ^ k) ^ m`. -/
theorem idealRate_genHammingIdeal (r k : ℕ) :
    idealRate (genHammingIdeal r k) =
      (1 - 1 / (2 : ℝ) ^ r) * (1 - 1 / (2 : ℝ) ^ k) ^ genHammingBlockCount r := by
  rw [gh_ideal_eq_prod, idealRate_prod_sum_span_genX_add_one_eq Finset.univ (ghVars r k)
    (ghVars_pairwise_disjoint r k), Fintype.prod_option]
  dsimp only [ghVars]
  rw [ghTopSet_card]
  congr 1
  simp_rw [ghBotBlock_card]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end ParityPolyRing

private lemma filter_top_all_ones_card_odd {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k)
    (e : Fin (genHammingBlockCount r) ≃ {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r}) :
    Odd (((insert 0 (genHammingSetWith r k e)).filter fun w ↦
      ∀ x ∈ ghTopSet r k, w x = 1).card) := by
  let onesTop : Fin r → ZMod 2 := fun _ ↦ 1
  have hsum_ones : (∑ a : Fin r, onesTop a) = (r : ZMod 2) := by simp [onesTop]
  have hfilt_eq : ∀ w : Fin (genHammingDim r k) → ZMod 2,
      (∀ x ∈ ghTopSet r k, w x = 1) ↔ ghTopVec w = onesTop := fun w ↦ by
    constructor
    · intro hw; ext a; exact hw _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    · intro htw x hx; rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩; exact congrFun htw a
  by_cases hr_odd : Odd r
  · have hsum1 : ∑ a : Fin r, onesTop a = 1 := by
      rw [hsum_ones, ← ZMod.natCast_mod, Nat.odd_iff.mp hr_odd]; simp
    let topOnly : Fin (genHammingDim r k) → ZMod 2 := fun x ↦ if x ∈ ghTopSet r k then 1 else 0
    have heq : ((insert 0 (genHammingSetWith r k e)).filter fun w ↦
        ∀ x ∈ ghTopSet r k, w x = 1) = {topOnly} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | hw, hwT⟩
        · have h := (hfilt_eq 0).mp hwT
          have ha := congrFun h ⟨0, hr⟩
          exact absurd ha (by simp [ghTopVec, onesTop])
        · rw [hfilt_eq] at hwT
          rcases (mem_genHammingSetWith_iff r k e w).mp hw with ⟨hb, _⟩ | ⟨i₀, _, _, htop⟩
          · ext x
            rcases gh_cov r k x with hT | ⟨i, hB⟩
            · simp only [topOnly, hT, ite_true]
              rcases Finset.mem_image.mp hT with ⟨a, _, rfl⟩
              exact congrFun hwT a
            · have hinT : x ∉ ghTopSet r k := Finset.disjoint_right.mp (gh_disj_top_bot r k i) hB
              dsimp only [topOnly]
              rw [ite_eq_right hinT]
              rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
              exact congrFun (hb i) j
          · have hev := ((mem_evenNonzeroVecs_iff _).mp (e i₀).2).2
            rw [← htop, hwT, hsum1] at hev
            exact absurd hev one_ne_zero
      · rintro rfl
        refine ⟨Or.inr ((mem_genHammingSetWith_iff r k e topOnly).mpr (Or.inl ⟨fun i ↦ ?_, ?_⟩)),
          fun x hx ↦ by simp only [topOnly, hx, ↓reduceIte]⟩
        · ext j
          have hinT : ghBotCoord r k i j ∉ ghTopSet r k :=
            Finset.disjoint_right.mp (gh_disj_top_bot r k i)
              (Finset.mem_image_of_mem _ (Finset.mem_univ j))
          simp only [ghBotVec_apply, topOnly, hinT, ↓reduceIte]; rfl
        · have hfun : ghTopVec topOnly = onesTop := by
            ext a
            have ha : ghTopCoord r k a ∈ ghTopSet r k := (mem_ghTopSet_iff _).mpr ⟨a, rfl⟩
            simp only [ghTopVec_apply, topOnly, ha, ↓reduceIte, onesTop]
          rw [hfun]
          exact hsum1
    rw [heq, Finset.card_singleton]
    exact odd_one
  · have hr_even : Even r := Nat.not_odd_iff_even.mp hr_odd
    have hsum0 : ∑ a : Fin r, onesTop a = 0 := by
      rw [hsum_ones, ← ZMod.natCast_mod, Nat.even_iff.mp hr_even]; simp
    have hne0 : onesTop ≠ 0 := fun h ↦ by
      have ha := congrFun h ⟨0, hr⟩; simp [onesTop] at ha
    have hmem_even : onesTop ∈ evenNonzeroVecs r :=
      (mem_evenNonzeroVecs_iff onesTop).mpr ⟨hne0, hsum0⟩
    let i₀ := e.symm ⟨onesTop, hmem_even⟩
    have hi₀_eq : (e i₀).1 = onesTop :=
      congrArg (Subtype.val : {s : Fin r → ZMod 2 // s ∈ evenNonzeroVecs r} → _)
        (e.apply_symm_apply ⟨onesTop, hmem_even⟩)
    let buildW : {b : Fin k → ZMod 2 // b ≠ 0} → (Fin (genHammingDim r k) → ZMod 2) := fun b x ↦
      if x ∈ ghTopSet r k then 1 else
        if h : x ∈ ghBotBlock r k i₀ then b.1 ⟨x.1 - i₀.1 * k, by
          rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
          have hv := congrArg (Fin.val (n := genHammingDim r k)) hj
          dsimp only [ghBotCoord] at hv
          have hjlt := j.isLt; omega⟩ else 0
    have hbuildW_prop : ∀ b : {b : Fin k → ZMod 2 // b ≠ 0},
        ghTopVec (buildW b) = onesTop ∧ ghBotVec (buildW b) i₀ = b.1 ∧
          ∀ i' ≠ i₀, ghBotVec (buildW b) i' = 0 := by
      intro b
      refine ⟨?_, ?_, fun i' hne ↦ ?_⟩
      · ext a
        have ha : ghTopCoord r k a ∈ ghTopSet r k := (mem_ghTopSet_iff _).mpr ⟨a, rfl⟩
        simp only [ghTopVec_apply, buildW, ha, ↓reduceIte, onesTop]
      · ext j
        have hnt : ghBotCoord r k i₀ j ∉ ghTopSet r k :=
          Finset.disjoint_right.mp (gh_disj_top_bot r k i₀)
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hmemB : ghBotCoord r k i₀ j ∈ ghBotBlock r k i₀ :=
          Finset.mem_image_of_mem _ (Finset.mem_univ j)
        simp only [ghBotVec_apply, buildW, hnt, ↓reduceIte, hmemB, ↓reduceDIte]
        exact congrArg b.1 (Fin.ext (by dsimp only [ghBotCoord]; omega))
      · ext j
        have hnt : ghBotCoord r k i' j ∉ ghTopSet r k :=
          Finset.disjoint_right.mp (gh_disj_top_bot r k i')
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        have hnb : ghBotCoord r k i' j ∉ ghBotBlock r k i₀ :=
          Finset.disjoint_left.mp (gh_disj_bot_bot hne)
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        simp only [ghBotVec_apply, buildW, hnt, ↓reduceIte, hnb, ↓reduceDIte]; rfl
    have hcard_eq : ((insert 0 (genHammingSetWith r k e)).filter fun w ↦
        ∀ x ∈ ghTopSet r k, w x = 1).card = (Finset.univ.erase (0 : Fin k → ZMod 2)).card := by
      refine Finset.card_bij (fun w _ ↦ ghBotVec w i₀) (fun w hw ↦ ?_)
        (fun w₁ hw₁ w₂ hw₂ hbot ↦ ?_) (fun b hb ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_insert] at hw
        simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]
        rcases hw with ⟨rfl | hw, hwT⟩
        · have h := (hfilt_eq 0).mp hwT
          exact absurd (congrFun h ⟨0, hr⟩) (by simp [ghTopVec, onesTop])
        · rw [hfilt_eq] at hwT
          rcases (mem_genHammingSetWith_iff r k e w).mp hw with ⟨_, hsum⟩ | ⟨i₁, hi₁, _, htop⟩
          · rw [hwT, hsum0] at hsum; exact absurd hsum zero_ne_one
          · have hi_eq : i₁ = i₀ :=
              e.injective (Subtype.ext ((htop.symm.trans hwT).trans hi₀_eq.symm))
            rwa [hi_eq] at hi₁
      · simp only [Finset.mem_filter, Finset.mem_insert] at hw₁ hw₂
        have ht1 := (hfilt_eq w₁).mp hw₁.2
        have ht2 := (hfilt_eq w₂).mp hw₂.2
        have hb1 : ∀ i' ≠ i₀, ghBotVec w₁ i' = 0 := by
          rcases hw₁.1 with rfl | h
          · exact fun _ _ ↦ rfl
          · rcases (mem_genHammingSetWith_iff r k e w₁).mp h with ⟨hb, _⟩ |
              ⟨i₁, _, hrest, htop⟩
            · exact fun i' _ ↦ hb i'
            · have heq : i₁ = i₀ :=
                e.injective (Subtype.ext ((htop.symm.trans ht1).trans hi₀_eq.symm))
              exact heq ▸ hrest
        have hb2 : ∀ i' ≠ i₀, ghBotVec w₂ i' = 0 := by
          rcases hw₂.1 with rfl | h
          · exact fun _ _ ↦ rfl
          · rcases (mem_genHammingSetWith_iff r k e w₂).mp h with ⟨hb, _⟩ |
              ⟨i₂, _, hrest, htop⟩
            · exact fun i' _ ↦ hb i'
            · have heq : i₂ = i₀ :=
                e.injective (Subtype.ext ((htop.symm.trans ht2).trans hi₀_eq.symm))
              exact heq ▸ hrest
        ext x
        rcases gh_cov r k x with hT | ⟨i', hB⟩
        · rcases Finset.mem_image.mp hT with ⟨a, _, rfl⟩
          exact congrFun (ht1.trans ht2.symm) a
        · rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
          by_cases heq : i' = i₀
          · subst heq; exact congrFun hbot j
          · exact (congrFun (hb1 i' heq) j).trans (congrFun (hb2 i' heq) j).symm
      · obtain ⟨hbne, _⟩ := Finset.mem_erase.mp hb
        obtain ⟨htop, hbi₀, hbrest⟩ := hbuildW_prop ⟨b, hbne⟩
        have hmemS : buildW ⟨b, hbne⟩ ∈ genHammingSetWith r k e :=
          (mem_genHammingSetWith_iff r k e _).mpr
            (Or.inr ⟨i₀, by rwa [hbi₀], hbrest, htop.trans hi₀_eq.symm⟩)
        exact ⟨buildW ⟨b, hbne⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hmemS, (hfilt_eq _).mpr htop⟩,
          hbi₀⟩
    rw [hcard_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
    have htwo_even : Even (2 ^ k) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    obtain ⟨m, hm⟩ := htwo_even
    rw [hm]
    refine ⟨m - 1, by
      have h2m : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega⟩

/-- Theorem `FinalConstruction` (rate bounds): for all `1 ≤ r` and `1 ≤ k`,
`(1 - 2^(-r)) * (1 - 2^(-k))^m ≤ R(C_{r,k}) ≤ 1 - 2^(-r)`. -/
theorem genHamming_rate_bounds {r k : ℕ} (hr : 1 ≤ r) (hk : 1 ≤ k) :
    (1 - 1 / (2 : ℝ) ^ r) * (1 - 1 / (2 : ℝ) ^ k) ^ genHammingBlockCount r ≤
      codeRate (ZMod 2)
        (cosetParityMatrix
          (addCayley (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2)))).checkedBy ∧
    codeRate (ZMod 2)
        (cosetParityMatrix
          (addCayley (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2)))).checkedBy ≤
      1 - 1 / (2 : ℝ) ^ r := by
  rw [codeRate_checkedBy_addCayley_eq_idealRate_annIdeal (zero_notMem_genHammingSet r k hr)
    (ParityPolyRing.polyOfSubset_genHammingSet r k hr)]
  constructor
  · rw [← ParityPolyRing.idealRate_genHammingIdeal r k]
    exact ParityPolyRing.idealRate_mono
      (ParityPolyRing.genHamming_ideal_inclusion_with r k hr (evenNonzeroVecEquiv r hr))
  · rw [← ParityPolyRing.polyOfSubset_genHammingSet r k hr]
    have hodd := filter_top_all_ones_card_odd hr hk (evenNonzeroVecEquiv r hr)
    have hle := ParityPolyRing.codeRate_annIdeal_le_of_odd_inter
      (insert 0 (genHammingSet r k hr)) (ghTopSet r k) hodd
    rw [← ParityPolyRing.idealRate_def, ghTopSet_card] at hle
    exact hle

/-- Theorem `FinalConstruction` (asymptotic rate for fixed `r ≥ 1`):
`R(C_{r,k}) → 1 - 2^(-r)` as `k → ∞`. -/
theorem tendsto_codeRate_genHamming {r : ℕ} (hr : 1 ≤ r) :
    Tendsto
      (fun k ↦ codeRate (ZMod 2)
        (cosetParityMatrix
          (addCayley (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2)))).checkedBy)
      atTop (𝓝 (1 - 1 / (2 : ℝ) ^ r)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun k ↦ (1 - 1 / (2 : ℝ) ^ r) * (1 - (1 / 2 : ℝ) ^ k) ^ genHammingBlockCount r)
    (h := fun _ ↦ 1 - 1 / (2 : ℝ) ^ r) ?_ tendsto_const_nhds ?_ ?_
  · have hhalf : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpow : Tendsto (fun k : ℕ ↦ (1 - (1 / 2 : ℝ) ^ k) ^ genHammingBlockCount r) atTop
        (𝓝 (((1 : ℝ) - 0) ^ genHammingBlockCount r)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hhalf).pow _
    have hmul : Tendsto (fun k : ℕ ↦
        (1 - 1 / (2 : ℝ) ^ r) * (1 - (1 / 2 : ℝ) ^ k) ^ genHammingBlockCount r) atTop
        (𝓝 ((1 - 1 / (2 : ℝ) ^ r) * ((1 : ℝ) - 0) ^ genHammingBlockCount r)) :=
      hpow.const_mul _
    simpa only [sub_zero, one_pow, mul_one] using hmul
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    simpa [one_div] using (genHamming_rate_bounds hr hk).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact (genHamming_rate_bounds hr hk).2

/-- Theorem `FinalConstruction` (rate arbitrarily close to 1): for every `ε > 0`, there exist `r`
and `k` (`1 ≤ r, 1 ≤ k`) yielding a storage code on a triangle-free Cayley graph with rate strictly
greater than `1 - ε`. -/
theorem exists_cliqueFree_storageCode_rate_gt {ε : ℝ} (hε : 0 < ε) :
    ∃ r k : ℕ, ∃ hr : 1 ≤ r, 1 ≤ k ∧
      (addCayley (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2))).CliqueFree 3 ∧
      IsStorageCode
        (addCayley (genHammingSet r k hr : Set (Fin (genHammingDim r k) → ZMod 2)))
        ((cosetParityMatrix (addCayley (genHammingSet r k hr :
          Set (Fin (genHammingDim r k) → ZMod 2)))).checkedBy :
            Set ((Fin (genHammingDim r k) → ZMod 2) → ZMod 2)) ∧
      1 - ε < codeRate (ZMod 2)
        (cosetParityMatrix (addCayley (genHammingSet r k hr :
          Set (Fin (genHammingDim r k) → ZMod 2)))).checkedBy := by
  obtain ⟨r, hpow⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  have hr : 1 ≤ max r 1 := le_max_right r 1
  let r' := max r 1
  have hr_half : (1 / 2 : ℝ) ^ r' < ε := by
    calc (1 / 2 : ℝ) ^ r' ≤ (1 / 2 : ℝ) ^ r :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left r 1)
      _ < ε := hpow
  have hlim := tendsto_codeRate_genHamming hr
  have hmem : Set.Ioi (1 - ε) ∈ 𝓝 (1 - 1 / (2 : ℝ) ^ r') := by
    refine isOpen_Ioi.mem_nhds ?_
    change 1 - ε < 1 - 1 / (2 : ℝ) ^ r'
    simpa [one_div] using hr_half
  have hev := (Filter.tendsto_atTop'.mp hlim) (Set.Ioi (1 - ε)) hmem
  obtain ⟨K, hK⟩ := hev
  let k := max K 1
  exact ⟨r', k, hr, le_max_right K 1, cliqueFree_three_genHamming r' k hr,
    isStorageCode_genHamming r' k hr, hK k (le_max_left K 1)⟩

end GenHammingRates

end Papers.arxiv_2301_01668
