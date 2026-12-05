module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Langton, Netanel Raviv, "A Generalized
   Covering Algorithm for Chained Codes", arXiv:2305.05157 (v1),
   https://arxiv.org/abs/2305.05157. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05157.BinaryReedMullerGHW
public import Papers.arxiv_2305_05157.CoveringAlgorithm

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Modification to Elimelech and Schwartz's Binary Reed–Muller Covering Algorithm

This module formalizes Section 4.2 of Langton and Raviv (`arXiv:2305.05157v1`):
* **Joint error support & $(u, u+v)$ assembly (`jointErrorCard`, `rmAssemble`)**:
  exact joint error count $\lvert \bigcup_{s=0}^{t-1} \mathrm{supp}(v_s - c_s) \rvert$ and
  inverse `(rmSplit₀, rmSplit₁)` assembly for `reedMullerCode (ZMod 2) (r : ℤ) (m + 1)`.
* **Elimelech–Schwartz algorithm `COVER` (`elimelechBaseCase`, `elimelechRecursive`,
  `elimelechSubadditive`, `elimelechCover`)**: recursive $(u, u+v)$ covering with brute-force
  minimum-radius base case on $\mathrm{RM}_2(1, m)$ and subadditive row-by-row comparison,
  together with codeword membership (`elimelechCover_mem`) and covering bound
  (`jointErrorCard_elimelechCover_le`).
* **Modified algorithm `COVER'` (`modifiedBaseCase`, `modifiedRecursive`,
  `modifiedSubadditive`, `modifiedCover`)**: replaces the brute-force base case with Algorithm 1
  (`chainedCoveringAlg`) over `GaloisField 2 t` using `rmChainedGeneratorMatrix (ZMod 2)`,
  proving codeword membership (`modifiedCover_mem`) and the covering bound
  (`jointErrorCard_modifiedCover_le`, `generalizedCoveringRadius_le_modifiedCover`).
* **Complexity analysis (Theorems 12 & 13)**:
  * **Theorem 12 (`\label{ElimelechRuntime}`, `elimelechCoverSteps_le`)**:
    `COVER(v, r)` runs in time
    $O(t 2^t 2^{(t+1)(\log_2 n + 1)} (2^{t+1} - 1)^{-r} + t n \log_2 n)$.
  * **Theorem 13 (`modifiedCoverSteps_le`, `modifiedCoverSteps_le_add_one`)**:
    `COVER'(v, r)` runs in time $O(t n \log_2 n)$ using Theorem 8 (`chainedCoveringAlgSteps_le`).

## Source correspondence

* `conference_101719.tex` (`arXiv:2305.05157v1`, Section 4.2):
  * `COVER` description (`729-733`): `elimelechBaseCase`, `elimelechRecursive`,
    `elimelechSubadditive`, `elimelechCover`.
  * `COVER'` description (`734-735`): `modifiedBaseCase`, `modifiedRecursive`,
    `modifiedSubadditive`, `modifiedCover`.
  * Theorem 12 (`\label{ElimelechRuntime}`, `746-748`): `elimelechCoverSteps`,
    `elimelechCoverSteps_le`.
  * Theorem 13 (`753-776`): `modifiedCoverSteps`, `modifiedCoverSteps_le`,
    `modifiedCoverSteps_le_add_one`.
-/

public section

open Finset Function Set Submodule TauCeti
open scoped BigOperators

namespace Papers.arxiv_2305_05157

section JointErrorAndAssemble

/-- Joint error support cardinality
$\lvert \bigcup_{s : \mathrm{Fin}\, t} \mathrm{supp}(v_s - c_s) \rvert$
of a `t`-tuple of binary approximations `c` against targets `v`. -/
noncomputable def jointErrorCard {m t : ℕ}
    (v c : Fin t → (Fin m → ZMod 2) → ZMod 2) : ℕ :=
  (⋃ s : Fin t, Function.support (v s - c s)).ncard

/-- Defining equation for `jointErrorCard`. -/
theorem jointErrorCard_def {m t : ℕ}
    (v c : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    jointErrorCard v c = (⋃ s : Fin t, Function.support (v s - c s)).ncard := by
  simp only [jointErrorCard]

@[simp]
theorem jointErrorCard_self {m t : ℕ} (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    jointErrorCard v v = 0 := by
  simp [jointErrorCard_def]

/-- Subadditivity of `jointErrorCard` across individual rows `s : Fin t`. -/
theorem jointErrorCard_le_sum_rows {m t : ℕ}
    (v c : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    jointErrorCard v c ≤
      ∑ s : Fin t, jointErrorCard (fun _ : Fin 1 ↦ v s) (fun _ : Fin 1 ↦ c s) := by
  classical
  have hrow : ∀ s : Fin t,
      jointErrorCard (fun _ : Fin 1 ↦ v s) (fun _ : Fin 1 ↦ c s) =
        (Function.support (v s - c s)).ncard := fun s ↦ by
    rw [jointErrorCard_def]
    congr 1
    ext x
    simp
  simp_rw [hrow, jointErrorCard_def]
  let S : Finset (Fin m → ZMod 2) :=
    Finset.univ.biUnion fun s : Fin t ↦ (Function.support (v s - c s)).toFinset
  have hunion : (⋃ s : Fin t, Function.support (v s - c s)) = (S : Set (Fin m → ZMod 2)) := by
    ext x
    simp [S]
  calc
    (⋃ s : Fin t, Function.support (v s - c s)).ncard
        = (S : Set (Fin m → ZMod 2)).ncard := by rw [hunion]
    _ = S.card := Set.ncard_coe_finset S
    _ ≤ ∑ s : Fin t, (Function.support (v s - c s)).toFinset.card :=
          Finset.card_biUnion_le
    _ = ∑ s : Fin t, (Function.support (v s - c s)).ncard := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Set.ncard_eq_toFinset_card']

/-- Reassemble a `(m + 1)`-variable binary function from its `x 0 = 0` and `x 0 = 1`
halves (`rmSplit₀` and `rmSplit₁`). -/
def rmAssemble {m : ℕ} (u₀ u₁ : (Fin m → ZMod 2) → ZMod 2) :
    (Fin (m + 1) → ZMod 2) → ZMod 2 :=
  fun x ↦ if x 0 = 0 then u₀ (Fin.tail x) else u₁ (Fin.tail x)

/-- Defining formula for `rmAssemble`. -/
theorem rmAssemble_def {m : ℕ} (u₀ u₁ : (Fin m → ZMod 2) → ZMod 2) :
    rmAssemble u₀ u₁ = fun x ↦ if x 0 = 0 then u₀ (Fin.tail x) else u₁ (Fin.tail x) := by
  unfold rmAssemble
  rfl

@[simp]
theorem rmSplit₀_rmAssemble {m : ℕ} (u₀ u₁ : (Fin m → ZMod 2) → ZMod 2) :
    rmSplit₀ (rmAssemble u₀ u₁) = u₀ := by
  ext x
  rw [rmSplit₀_apply, rmAssemble_def]
  simp

@[simp]
theorem rmSplit₁_rmAssemble {m : ℕ} (u₀ u₁ : (Fin m → ZMod 2) → ZMod 2) :
    rmSplit₁ (rmAssemble u₀ u₁) = u₁ := by
  ext x
  rw [rmSplit₁_apply, rmAssemble_def]
  simp

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- If `u ∈ reedMullerCode (ZMod 2) r m` and `w ∈ reedMullerCode (ZMod 2) (r - 1) m`, then
`rmAssemble u (u + w) ∈ reedMullerCode (ZMod 2) r (m + 1)`. -/
theorem rmAssemble_uv_mem {r : ℤ} {m : ℕ} {u w : (Fin m → ZMod 2) → ZMod 2}
    (hu : u ∈ reedMullerCode (ZMod 2) r m) (hw : w ∈ reedMullerCode (ZMod 2) (r - 1) m) :
    rmAssemble u (u + w) ∈ reedMullerCode (ZMod 2) r (m + 1) := by
  rw [reedMullerCode_zmod_two_uv]
  exact ⟨u, hu, w, hw, rmSplit₀_rmAssemble u (u + w), rmSplit₁_rmAssemble u (u + w)⟩

/-- Exact joint error decomposition under the `(u, u + w)` assembly over `ZMod 2`. -/
theorem jointErrorCard_rmAssemble_add {m t : ℕ}
    (v : Fin t → (Fin (m + 1) → ZMod 2) → ZMod 2)
    (u w : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    jointErrorCard v (fun s ↦ rmAssemble (u s) (u s + w s)) =
      jointErrorCard (fun s ↦ rmSplit₀ (v s)) u +
        jointErrorCard (fun s ↦ rmSplit₁ (v s) - u s) w := by
  rw [jointErrorCard_def, jointErrorCard_def, jointErrorCard_def]
  let S₀ : Set (Fin m → ZMod 2) := ⋃ s : Fin t, Function.support (rmSplit₀ (v s) - u s)
  let S₁ : Set (Fin m → ZMod 2) := ⋃ s : Fin t, Function.support (rmSplit₁ (v s) - u s - w s)
  let f₀ : (Fin m → ZMod 2) → (Fin (m + 1) → ZMod 2) :=
    fun x ↦ Fin.cons (α := fun _ ↦ ZMod 2) 0 x
  let f₁ : (Fin m → ZMod 2) → (Fin (m + 1) → ZMod 2) :=
    fun x ↦ Fin.cons (α := fun _ ↦ ZMod 2) 1 x
  have hf₀_inj : Function.Injective f₀ := fun a b hab ↦ by
    simpa [f₀] using congrArg Fin.tail hab
  have hf₁_inj : Function.Injective f₁ := fun a b hab ↦ by
    simpa [f₁] using congrArg Fin.tail hab
  have hdisj : Disjoint (f₀ '' S₀) (f₁ '' S₁) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, hab⟩
    have h0 := congrFun hab 0
    simp [f₀, f₁] at h0
  have hunion : (⋃ s : Fin t, Function.support (v s - rmAssemble (u s) (u s + w s))) =
      (f₀ '' S₀) ∪ (f₁ '' S₁) := by
    ext x
    simp only [Set.mem_iUnion, Function.mem_support, Pi.sub_apply, Set.mem_union,
      Set.mem_image, S₀, S₁]
    constructor
    · rintro ⟨s, hs⟩
      rcases zmod_two_eq_zero_or_one (x 0) with hx0 | hx1
      · refine Or.inl ⟨Fin.tail x, ⟨s, ?_⟩, ?_⟩
        · have hx : Fin.cons 0 (Fin.tail x) = x := by
            ext i; refine Fin.cases hx0.symm (fun _ ↦ rfl) i
          rw [rmSplit₀_apply, hx]
          simpa [rmAssemble_def, hx0] using hs
        · ext i; refine Fin.cases hx0.symm (fun _ ↦ rfl) i
      · refine Or.inr ⟨Fin.tail x, ⟨s, ?_⟩, ?_⟩
        · have hx : Fin.cons 1 (Fin.tail x) = x := by
            ext i; refine Fin.cases hx1.symm (fun _ ↦ rfl) i
          have h2 : (u s (Fin.tail x) + u s (Fin.tail x) : ZMod 2) = 0 :=
            CharTwo.add_self_eq_zero _
          have heq : rmSplit₁ (v s) (Fin.tail x) - u s (Fin.tail x) - w s (Fin.tail x) =
              v s x - rmAssemble (u s) (u s + w s) x := by
            rw [rmSplit₁_apply, hx, rmAssemble_def]
            have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
            simp only [hx1, h10, ↓reduceIte, Pi.add_apply]
            have hneg : -(u s (Fin.tail x)) = u s (Fin.tail x) :=
              CharTwo.neg_eq _
            calc
              v s x - u s (Fin.tail x) - w s (Fin.tail x)
                  = v s x + (-(u s (Fin.tail x)) - w s (Fin.tail x)) := by ring
              _ = v s x + (u s (Fin.tail x) - w s (Fin.tail x)) := by rw [hneg]
              _ = v s x + (u s (Fin.tail x) + -(w s (Fin.tail x))) := by rw [sub_eq_add_neg]
              _ = v s x + (u s (Fin.tail x) + w s (Fin.tail x)) := by
                  rw [CharTwo.neg_eq]
              _ = v s x - (u s (Fin.tail x) + w s (Fin.tail x)) := by
                  rw [sub_eq_add_neg, CharTwo.neg_eq]
          rw [heq]
          exact hs
        · ext i; refine Fin.cases hx1.symm (fun _ ↦ rfl) i
    · rintro (⟨y, ⟨s, hy⟩, rfl⟩ | ⟨y, ⟨s, hy⟩, rfl⟩)
      · refine ⟨s, ?_⟩
        simpa [f₀, rmSplit₀_apply, rmAssemble_def] using hy
      · refine ⟨s, ?_⟩
        have h10 : (1 : ZMod 2) ≠ 0 := one_ne_zero
        have heq : v s (f₁ y) - rmAssemble (u s) (u s + w s) (f₁ y) =
            rmSplit₁ (v s) y - u s y - w s y := by
          simp only [f₁, rmSplit₁_apply, rmAssemble_def, Fin.cons_zero, h10, ↓reduceIte,
            Fin.tail_cons, Pi.add_apply]
          have hneg1 : -(u s y) = u s y := CharTwo.neg_eq _
          have hneg2 : -(w s y) = w s y := CharTwo.neg_eq _
          have hneg3 : -(u s y + w s y) = u s y + w s y := CharTwo.neg_eq _
          rw [sub_eq_add_neg, hneg3, sub_eq_add_neg, sub_eq_add_neg, hneg1, hneg2, add_assoc]
        rw [heq]
        exact hy
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ hf₀_inj, Set.ncard_image_of_injective _ hf₁_inj]

end JointErrorAndAssemble

section ElimelechAlgorithm

/-- Brute-force base case used in Elimelech and Schwartz's `COVER` (2022, Alg. 1):
finds a `t`-tuple of codewords in `reedMullerCode (ZMod 2) (r : ℤ) m` minimizing
`jointErrorCard v`. -/
noncomputable def elimelechBaseCase (t r m : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    Fin t → (Fin m → ZMod 2) → ZMod 2 :=
  by
    classical
    let C := reedMullerCode (ZMod 2) (r : ℤ) m
    let obj : (Fin t → C) → ℕ :=
      fun c ↦ jointErrorCard v (fun s ↦ (c s : (Fin m → ZMod 2) → ZMod 2))
    let copt := Classical.choose (Finset.exists_min_image Finset.univ obj Finset.univ_nonempty)
    exact fun s ↦ (copt s : (Fin m → ZMod 2) → ZMod 2)

/-- Every codeword output by `elimelechBaseCase` belongs to `reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem elimelechBaseCase_mem (t r m : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) (s : Fin t) :
    elimelechBaseCase t r m v s ∈ reedMullerCode (ZMod 2) (r : ℤ) m := by
  classical
  dsimp only [elimelechBaseCase]
  exact (Classical.choose (Finset.exists_min_image Finset.univ
    (fun c : Fin t → reedMullerCode (ZMod 2) (r : ℤ) m ↦
      jointErrorCard v (fun s' ↦ (c s' : (Fin m → ZMod 2) → ZMod 2)))
    Finset.univ_nonempty) s).2

/-- `elimelechBaseCase` achieves `jointErrorCard ≤ generalizedCoveringRadius (RM_2(r, m)) t`. -/
theorem jointErrorCard_elimelechBaseCase_le (t r m : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    jointErrorCard v (elimelechBaseCase t r m v) ≤
      generalizedCoveringRadius (reedMullerCode (ZMod 2) (r : ℤ) m) t := by
  classical
  let C := reedMullerCode (ZMod 2) (r : ℤ) m
  obtain ⟨c, hc⟩ := generalizedCoveringRadius_spec C t v
  have hmin := (Classical.choose_spec (Finset.exists_min_image Finset.univ
    (fun c' : Fin t → C ↦ jointErrorCard v (fun s ↦ (c' s : (Fin m → ZMod 2) → ZMod 2)))
    Finset.univ_nonempty)).2 c (Finset.mem_univ c)
  change jointErrorCard v (elimelechBaseCase t r m v) ≤
    jointErrorCard v (fun s ↦ (c s : (Fin m → ZMod 2) → ZMod 2)) at hmin
  exact hmin.trans hc

/-- Elimelech–Schwartz `RECURSIVE(v, r)` routine on binary Reed–Muller codes:
returns `v` when `m ≤ r` (`RM_2(r, m) = ⊤`), applies `elimelechBaseCase` when `r ≤ 1`,
and otherwise splits `(v₀, v₁)` lengthwise and recurses on `(m - 1, r)` and `(m - 1, r - 1)`. -/
noncomputable def elimelechRecursive (t : ℕ) :
    (m : ℕ) → ℕ → (Fin t → (Fin m → ZMod 2) → ZMod 2) →
      Fin t → (Fin m → ZMod 2) → ZMod 2
  | 0, _, v => v
  | m' + 1, r, v =>
    if m' + 1 ≤ r then v
    else if r ≤ 1 then elimelechBaseCase t r (m' + 1) v
    else
      let v₀ : Fin t → (Fin m' → ZMod 2) → ZMod 2 := fun s ↦ rmSplit₀ (v s)
      let v₁ : Fin t → (Fin m' → ZMod 2) → ZMod 2 := fun s ↦ rmSplit₁ (v s)
      let u := elimelechRecursive t m' r v₀
      let w := elimelechRecursive t m' (r - 1) (fun s ↦ v₁ s - u s)
      fun s ↦ rmAssemble (u s) (u s + w s)

/-- Every codeword output by `elimelechRecursive` lies in `reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem elimelechRecursive_mem (t : ℕ) :
    ∀ (m r : ℕ) (v : Fin t → (Fin m → ZMod 2) → ZMod 2) (s : Fin t),
      elimelechRecursive t m r v s ∈ reedMullerCode (ZMod 2) (r : ℤ) m
  | 0, r, v, s => by
      rw [elimelechRecursive]
      have htop : reedMullerCode (ZMod 2) (r : ℤ) 0 = ⊤ := by
        refine reedMullerCode_eq_top_of_le (ZMod 2) ?_
        simp
      rw [htop]
      exact Submodule.mem_top
  | m' + 1, r, v, s => by
      rw [elimelechRecursive]
      split_ifs with hmr hr1
      · have htop : reedMullerCode (ZMod 2) (r : ℤ) (m' + 1) = ⊤ := by
          refine reedMullerCode_eq_top_of_le (ZMod 2) ?_
          rw [ZMod.card 2]
          omega
        rw [htop]
        exact Submodule.mem_top
      · exact elimelechBaseCase_mem t r (m' + 1) v s
      · have h1 : 1 ≤ r := by omega
        have ih_u := elimelechRecursive_mem t m' r (fun s' ↦ rmSplit₀ (v s')) s
        have ih_w := elimelechRecursive_mem t m' (r - 1)
          (fun s' ↦ rmSplit₁ (v s') - elimelechRecursive t m' r (fun s'' ↦ rmSplit₀ (v s'')) s') s
        have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        rw [hcast] at ih_w
        exact rmAssemble_uv_mem ih_u ih_w

/-- Recursive joint-error radius bound achieved by `elimelechRecursive`. -/
noncomputable def elimelechRadiusBound (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m' + 1, r =>
    if m' + 1 ≤ r then 0
    else if r ≤ 1 then generalizedCoveringRadius (reedMullerCode (ZMod 2) (r : ℤ) (m' + 1)) t
    else elimelechRadiusBound t m' r + elimelechRadiusBound t m' (r - 1)

/-- `elimelechRecursive` attains joint error cardinality at most `elimelechRadiusBound t m r`. -/
theorem jointErrorCard_elimelechRecursive_le (t : ℕ) :
    ∀ (m r : ℕ) (v : Fin t → (Fin m → ZMod 2) → ZMod 2),
      jointErrorCard v (elimelechRecursive t m r v) ≤ elimelechRadiusBound t m r
  | 0, r, v => by
      rw [elimelechRecursive, elimelechRadiusBound]
      simp
  | m' + 1, r, v => by
      rw [elimelechRecursive, elimelechRadiusBound]
      split_ifs with hmr hr1
      · simp
      · exact jointErrorCard_elimelechBaseCase_le t r (m' + 1) v
      · let v₀ := fun s ↦ rmSplit₀ (v s)
        let v₁ := fun s ↦ rmSplit₁ (v s)
        let u := elimelechRecursive t m' r v₀
        let w := elimelechRecursive t m' (r - 1) (fun s ↦ v₁ s - u s)
        have hdecomp := jointErrorCard_rmAssemble_add v u w
        have ih_u := jointErrorCard_elimelechRecursive_le t m' r v₀
        have ih_w := jointErrorCard_elimelechRecursive_le t m' (r - 1) (fun s ↦ v₁ s - u s)
        exact hdecomp.le.trans (Nat.add_le_add ih_u ih_w)

/-- Elimelech–Schwartz `SUBADDITIVE(v, r)` routine: runs `elimelechRecursive 1 m r` on each
row individually and collects the resulting codewords. -/
noncomputable def elimelechSubadditive (t m r : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    Fin t → (Fin m → ZMod 2) → ZMod 2 :=
  fun s ↦ elimelechRecursive 1 m r (fun _ : Fin 1 ↦ v s) 0

/-- Elimelech–Schwartz `COVER(v, r)` algorithm (Elimelech and Schwartz 2022, Alg. 1):
returns whichever of `elimelechRecursive` and `elimelechSubadditive` has smaller joint error. -/
noncomputable def elimelechCover (t m r : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    Fin t → (Fin m → ZMod 2) → ZMod 2 :=
  by
    classical
    exact if jointErrorCard v (elimelechRecursive t m r v) ≤
        jointErrorCard v (elimelechSubadditive t m r v)
      then elimelechRecursive t m r v
      else elimelechSubadditive t m r v

/-- Every codeword returned by `elimelechCover` lies in `reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem elimelechCover_mem (t m r : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) (s : Fin t) :
    elimelechCover t m r v s ∈ reedMullerCode (ZMod 2) (r : ℤ) m := by
  classical
  dsimp only [elimelechCover]
  split_ifs
  · exact elimelechRecursive_mem t m r v s
  · exact elimelechRecursive_mem 1 m r (fun _ : Fin 1 ↦ v s) 0

/-- Joint error bound for `elimelechCover`: at most
`min (elimelechRadiusBound t m r) (t * elimelechRadiusBound 1 m r)`. -/
theorem jointErrorCard_elimelechCover_le (t m r : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    jointErrorCard v (elimelechCover t m r v) ≤
      min (elimelechRadiusBound t m r) (t * elimelechRadiusBound 1 m r) := by
  classical
  have hrec : jointErrorCard v (elimelechRecursive t m r v) ≤ elimelechRadiusBound t m r :=
    jointErrorCard_elimelechRecursive_le t m r v
  have hsub : jointErrorCard v (elimelechSubadditive t m r v) ≤ t * elimelechRadiusBound 1 m r := by
    calc
      jointErrorCard v (elimelechSubadditive t m r v)
          ≤ ∑ s : Fin t, jointErrorCard (fun _ : Fin 1 ↦ v s)
              (fun _ : Fin 1 ↦ elimelechSubadditive t m r v s) :=
            jointErrorCard_le_sum_rows v _
      _ ≤ ∑ _s : Fin t, elimelechRadiusBound 1 m r := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have h1 : (fun _ : Fin 1 ↦ elimelechSubadditive t m r v s) =
              elimelechRecursive 1 m r (fun _ : Fin 1 ↦ v s) := by
            ext i x
            fin_cases i
            rfl
          rw [h1]
          exact jointErrorCard_elimelechRecursive_le 1 m r (fun _ : Fin 1 ↦ v s)
      _ = t * elimelechRadiusBound 1 m r := by simp
  dsimp only [elimelechCover]
  split_ifs with hle
  · refine le_min hrec (hle.trans hsub)
  · have hlt : jointErrorCard v (elimelechSubadditive t m r v) ≤
        jointErrorCard v (elimelechRecursive t m r v) := by omega
    exact le_min (hlt.trans hrec) hsub

end ElimelechAlgorithm

section ModifiedAlgorithm

private noncomputable def gf2Basis (t : ℕ) (ht : t ≠ 0) :
    Module.Basis (Fin t) (ZMod 2) (GaloisField 2 t) :=
  Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 t)
    (GaloisField.finrank (p := 2) (n := t) ht)

private noncomputable def modifiedBaseCaseAux (t r m : ℕ) (ht : t ≠ 0)
    [Fintype (GaloisField 2 t)]
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    Fin t → (Fin m → ZMod 2) → ZMod 2 :=
  let e := vecEquivFin (ZMod 2) m
  let C' := TauCeti.reindex (reedMullerCode (ZMod 2) (r : ℤ) m) e
  let hdim := finrank_reindex_reedMullerCode (ZMod 2) r m
  let Γ := (rmChainedGeneratorMatrix (ZMod 2) r m).submatrix (finCongr hdim) id
  let b := gf2Basis t ht
  let v' : Fin t → Fin (Fintype.card (ZMod 2) ^ m) → ZMod 2 := fun s j ↦ v s (e j)
  let out := chainedCoveringAlg (E := GaloisField 2 t) C' Γ b v'
  fun s x ↦ out s (e.symm x)

/-- Modified base case for `COVER'` (Section 4.2): replaces brute-force search over
$\mathrm{RM}_2(1, m)$ by Algorithm 1 (`chainedCoveringAlg`) applied to the chained generator
matrix `rmChainedGeneratorMatrix (ZMod 2) r m` over the degree-$t$ extension
`GaloisField 2 t`. -/
noncomputable def modifiedBaseCase (t r m : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    Fin t → (Fin m → ZMod 2) → ZMod 2 :=
  if ht : t = 0 then
    fun s ↦ False.elim (Nat.not_lt_zero s.1 (by omega))
  else
    let _ := Fintype.ofFinite (GaloisField 2 t)
    modifiedBaseCaseAux t r m ht v

/-- Every codeword output by `modifiedBaseCase` belongs to `reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem modifiedBaseCase_mem (t r m : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) (s : Fin t) :
    modifiedBaseCase t r m v s ∈ reedMullerCode (ZMod 2) (r : ℤ) m := by
  dsimp only [modifiedBaseCase]
  split_ifs with ht
  · exact False.elim (Nat.not_lt_zero s.1 (by omega))
  · let _ := Fintype.ofFinite (GaloisField 2 t)
    let e := vecEquivFin (ZMod 2) m
    let C' := TauCeti.reindex (reedMullerCode (ZMod 2) (r : ℤ) m) e
    let hdim := finrank_reindex_reedMullerCode (ZMod 2) r m
    let Γ := (rmChainedGeneratorMatrix (ZMod 2) r m).submatrix (finCongr hdim) id
    let b := gf2Basis t ht
    let v' : Fin t → Fin (Fintype.card (ZMod 2) ^ m) → ZMod 2 := fun s' j ↦ v s' (e j)
    have hΓ := isChainedGeneratorMatrix_rmChainedGeneratorMatrix (ZMod 2) r m
    have hmem := chainedCoveringAlg_mem (E := GaloisField 2 t) hΓ b v' s
    rcases mem_reindex.mp hmem with ⟨f, hfRM, hfeq⟩
    have heq : (fun x ↦ chainedCoveringAlg (E := GaloisField 2 t) C' Γ b v' s (e.symm x)) = f := by
      ext x
      exact (hfeq (e.symm x)).symm.trans (congrArg f (e.apply_symm_apply x))
    change (fun x ↦ chainedCoveringAlg (E := GaloisField 2 t) C' Γ b v' s (e.symm x)) ∈
      reedMullerCode (ZMod 2) (r : ℤ) m
    rwa [heq]

private lemma ghwCoveringBound_reindex {F ι κ : Type*} [Field F] [Fintype ι] [Fintype κ]
    (q t : ℕ) (C : LinearCode F ι) (e : κ ≃ ι) :
    ghwCoveringBound q t (TauCeti.reindex C e) = ghwCoveringBound q t C := by
  rw [ghwCoveringBound_def, ghwCoveringBound_def, Fintype.card_congr e, finrank_reindex]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [generalizedHammingWeight_reindex, generalizedHammingWeight_reindex]

/-- `modifiedBaseCase` guarantees joint error cardinality at most
`ghwCoveringBound 2 t (reedMullerCode (ZMod 2) (r : ℤ) m)` (Theorem 7). -/
theorem jointErrorCard_modifiedBaseCase_le (t r m : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    jointErrorCard v (modifiedBaseCase t r m v) ≤
      ghwCoveringBound 2 t (reedMullerCode (ZMod 2) (r : ℤ) m) := by
  by_cases ht : t = 0
  · subst ht
    rw [jointErrorCard_def]
    have hemp : (⋃ s : Fin 0, Function.support (v s - modifiedBaseCase 0 r m v s)) = ∅ := by
      ext x; simp
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  · let _ := Fintype.ofFinite (GaloisField 2 t)
    let e := vecEquivFin (ZMod 2) m
    let C' := TauCeti.reindex (reedMullerCode (ZMod 2) (r : ℤ) m) e
    let hdim := finrank_reindex_reedMullerCode (ZMod 2) r m
    let Γ := (rmChainedGeneratorMatrix (ZMod 2) r m).submatrix (finCongr hdim) id
    let b := gf2Basis t ht
    let v' : Fin t → Fin (Fintype.card (ZMod 2) ^ m) → ZMod 2 := fun s j ↦ v s (e j)
    have hΓ := isChainedGeneratorMatrix_rmChainedGeneratorMatrix (ZMod 2) r m
    obtain ⟨I', hI'_card, hI'_supp⟩ :=
      chainedCoveringAlg_support_card_le (E := GaloisField 2 t) hΓ b v'
    rw [ghwCoveringBound_reindex] at hI'_card
    have hI'_card' : I'.card ≤ ghwCoveringBound 2 t (reedMullerCode (ZMod 2) (r : ℤ) m) :=
      hI'_card.trans_eq (by rw [ZMod.card 2])
    have hmod_eq : modifiedBaseCase t r m v =
        fun s x ↦ chainedCoveringAlg (E := GaloisField 2 t) C' Γ b v' s (e.symm x) := by
      dsimp only [modifiedBaseCase, modifiedBaseCaseAux]
      simp [ht, C', Γ, b, v', e]
    rw [hmod_eq, jointErrorCard_def]
    let I : Finset (Fin m → ZMod 2) := I'.map e.toEmbedding
    have hsub : (⋃ s : Fin t, Function.support
        (v s - fun x ↦ chainedCoveringAlg (E := GaloisField 2 t) C' Γ b v' s (e.symm x))) ⊆
        (I : Set (Fin m → ZMod 2)) := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨s, hs⟩
      rw [Function.mem_support, Pi.sub_apply] at hs
      have hne' : v' s (e.symm x) -
          chainedCoveringAlg (E := GaloisField 2 t) C' Γ b v' s (e.symm x) ≠ 0 := by
        simpa [v', e.apply_symm_apply x] using hs
      have hjI' := hI'_supp s (e.symm x) hne'
      simp only [I, Finset.coe_map, Equiv.toEmbedding_apply, Set.mem_image, Finset.mem_coe]
      exact ⟨e.symm x, hjI', e.apply_symm_apply x⟩
    calc
      (⋃ s : Fin t, Function.support _).ncard
          ≤ (I : Set (Fin m → ZMod 2)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = I.card := Set.ncard_coe_finset I
      _ = I'.card := Finset.card_map _
      _ ≤ ghwCoveringBound 2 t (reedMullerCode (ZMod 2) (r : ℤ) m) := hI'_card'

/-- Modified `RECURSIVE(v, r)` routine for `COVER'` (Section 4.2): uses the same $(u, u+v)$
recursion as `elimelechRecursive` and replaces the brute-force base case by `modifiedBaseCase`
(Algorithm 1). -/
noncomputable def modifiedRecursive (t : ℕ) :
    (m : ℕ) → ℕ → (Fin t → (Fin m → ZMod 2) → ZMod 2) →
      Fin t → (Fin m → ZMod 2) → ZMod 2
  | 0, _, v => v
  | m' + 1, r, v =>
    if m' + 1 ≤ r then v
    else if r ≤ 1 then modifiedBaseCase t r (m' + 1) v
    else
      let v₀ : Fin t → (Fin m' → ZMod 2) → ZMod 2 := fun s ↦ rmSplit₀ (v s)
      let v₁ : Fin t → (Fin m' → ZMod 2) → ZMod 2 := fun s ↦ rmSplit₁ (v s)
      let u := modifiedRecursive t m' r v₀
      let w := modifiedRecursive t m' (r - 1) (fun s ↦ v₁ s - u s)
      fun s ↦ rmAssemble (u s) (u s + w s)

/-- Every codeword output by `modifiedRecursive` lies in `reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem modifiedRecursive_mem (t : ℕ) :
    ∀ (m r : ℕ) (v : Fin t → (Fin m → ZMod 2) → ZMod 2) (s : Fin t),
      modifiedRecursive t m r v s ∈ reedMullerCode (ZMod 2) (r : ℤ) m
  | 0, r, v, s => by
      rw [modifiedRecursive]
      have htop : reedMullerCode (ZMod 2) (r : ℤ) 0 = ⊤ := by
        refine reedMullerCode_eq_top_of_le (ZMod 2) ?_
        simp
      rw [htop]
      exact Submodule.mem_top
  | m' + 1, r, v, s => by
      rw [modifiedRecursive]
      split_ifs with hmr hr1
      · have htop : reedMullerCode (ZMod 2) (r : ℤ) (m' + 1) = ⊤ := by
          refine reedMullerCode_eq_top_of_le (ZMod 2) ?_
          rw [ZMod.card 2]
          omega
        rw [htop]
        exact Submodule.mem_top
      · exact modifiedBaseCase_mem t r (m' + 1) v s
      · have h1 : 1 ≤ r := by omega
        have ih_u := modifiedRecursive_mem t m' r (fun s' ↦ rmSplit₀ (v s')) s
        have ih_w := modifiedRecursive_mem t m' (r - 1)
          (fun s' ↦ rmSplit₁ (v s') - modifiedRecursive t m' r (fun s'' ↦ rmSplit₀ (v s'')) s') s
        have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
        rw [hcast] at ih_w
        exact rmAssemble_uv_mem ih_u ih_w

/-- Recursive joint-error bound guaranteed by `modifiedRecursive`: `0` when $m \le r$,
`ghwCoveringBound 2 t (RM_2(r, m))` when $r \le 1 < m$, and additive across $(r, m-1)$ and
$(r-1, m-1)$ otherwise. -/
noncomputable def modifiedRadiusBound (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m' + 1, r =>
    if m' + 1 ≤ r then 0
    else if r ≤ 1 then ghwCoveringBound 2 t (reedMullerCode (ZMod 2) (r : ℤ) (m' + 1))
    else modifiedRadiusBound t m' r + modifiedRadiusBound t m' (r - 1)

/-- `modifiedRecursive` attains joint error cardinality at most `modifiedRadiusBound t m r`. -/
theorem jointErrorCard_modifiedRecursive_le (t : ℕ) :
    ∀ (m r : ℕ) (v : Fin t → (Fin m → ZMod 2) → ZMod 2),
      jointErrorCard v (modifiedRecursive t m r v) ≤ modifiedRadiusBound t m r
  | 0, r, v => by
      rw [modifiedRecursive, modifiedRadiusBound]
      simp
  | m' + 1, r, v => by
      rw [modifiedRecursive, modifiedRadiusBound]
      split_ifs with hmr hr1
      · simp
      · exact jointErrorCard_modifiedBaseCase_le t r (m' + 1) v
      · let v₀ := fun s ↦ rmSplit₀ (v s)
        let v₁ := fun s ↦ rmSplit₁ (v s)
        let u := modifiedRecursive t m' r v₀
        let w := modifiedRecursive t m' (r - 1) (fun s ↦ v₁ s - u s)
        have hdecomp := jointErrorCard_rmAssemble_add v u w
        have ih_u := jointErrorCard_modifiedRecursive_le t m' r v₀
        have ih_w := jointErrorCard_modifiedRecursive_le t m' (r - 1) (fun s ↦ v₁ s - u s)
        exact hdecomp.le.trans (Nat.add_le_add ih_u ih_w)

/-- Modified `SUBADDITIVE(v, r)` routine: runs `modifiedRecursive 1 m r` on each row of `v`. -/
noncomputable def modifiedSubadditive (t m r : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    Fin t → (Fin m → ZMod 2) → ZMod 2 :=
  fun s ↦ modifiedRecursive 1 m r (fun _ : Fin 1 ↦ v s) 0

/-- Modified algorithm `COVER'(v, r)` (Section 4.2): returns whichever of `modifiedRecursive`
and `modifiedSubadditive` achieves smaller joint error. -/
noncomputable def modifiedCover (t m r : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    Fin t → (Fin m → ZMod 2) → ZMod 2 :=
  by
    classical
    exact if jointErrorCard v (modifiedRecursive t m r v) ≤
        jointErrorCard v (modifiedSubadditive t m r v)
      then modifiedRecursive t m r v
      else modifiedSubadditive t m r v

/-- Every codeword returned by `modifiedCover` lies in `reedMullerCode (ZMod 2) (r : ℤ) m`. -/
theorem modifiedCover_mem (t m r : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) (s : Fin t) :
    modifiedCover t m r v s ∈ reedMullerCode (ZMod 2) (r : ℤ) m := by
  classical
  dsimp only [modifiedCover]
  split_ifs
  · exact modifiedRecursive_mem t m r v s
  · exact modifiedRecursive_mem 1 m r (fun _ : Fin 1 ↦ v s) 0

/-- Joint error bound for `modifiedCover`: at most
`min (modifiedRadiusBound t m r) (t * modifiedRadiusBound 1 m r)`. -/
theorem jointErrorCard_modifiedCover_le (t m r : ℕ)
    (v : Fin t → (Fin m → ZMod 2) → ZMod 2) :
    jointErrorCard v (modifiedCover t m r v) ≤
      min (modifiedRadiusBound t m r) (t * modifiedRadiusBound 1 m r) := by
  classical
  have hrec : jointErrorCard v (modifiedRecursive t m r v) ≤ modifiedRadiusBound t m r :=
    jointErrorCard_modifiedRecursive_le t m r v
  have hsub : jointErrorCard v (modifiedSubadditive t m r v) ≤ t * modifiedRadiusBound 1 m r := by
    calc
      jointErrorCard v (modifiedSubadditive t m r v)
          ≤ ∑ s : Fin t, jointErrorCard (fun _ : Fin 1 ↦ v s)
              (fun _ : Fin 1 ↦ modifiedSubadditive t m r v s) :=
            jointErrorCard_le_sum_rows v _
      _ ≤ ∑ _s : Fin t, modifiedRadiusBound 1 m r := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have h1 : (fun _ : Fin 1 ↦ modifiedSubadditive t m r v s) =
              modifiedRecursive 1 m r (fun _ : Fin 1 ↦ v s) := by
            ext i x
            fin_cases i
            rfl
          rw [h1]
          exact jointErrorCard_modifiedRecursive_le 1 m r (fun _ : Fin 1 ↦ v s)
      _ = t * modifiedRadiusBound 1 m r := by simp
  dsimp only [modifiedCover]
  split_ifs with hle
  · refine le_min hrec (hle.trans hsub)
  · have hlt : jointErrorCard v (modifiedSubadditive t m r v) ≤
        jointErrorCard v (modifiedRecursive t m r v) := by omega
    exact le_min (hlt.trans hrec) hsub

/-- `modifiedCover` yields an explicit upper bound on `generalizedCoveringRadius (RM_2(r, m)) t`. -/
theorem generalizedCoveringRadius_le_modifiedCover (t m r : ℕ) :
    generalizedCoveringRadius (reedMullerCode (ZMod 2) (r : ℤ) m) t ≤
      min (modifiedRadiusBound t m r) (t * modifiedRadiusBound 1 m r) := by
  rw [generalizedCoveringRadius_le_iff]
  intro v
  refine ⟨fun s ↦ ⟨modifiedCover t m r v s, modifiedCover_mem t m r v s⟩, ?_⟩
  exact jointErrorCard_modifiedCover_le t m r v

end ModifiedAlgorithm

section ComplexityAnalysis

/-- Bit-operation step count of `elimelechRecursive t m r` (`COVER`'s `RECURSIVE` subroutine):
* When $m \le r$: $O(1)$ (`1` step, returning the input).
* When $r \le 1 < m$: brute-force search over all $|RM_2(r, m)|^t = (2^{\rho(r, m)})^t$
  codeword $t$-tuples, evaluating $t \cdot 2^m$ coordinates per tuple.
* When $2 \le r < m$: $3 t \cdot 2^m$ splitting/assembly operations plus recursive calls on
  $(m - 1, r)$ and $(m - 1, r - 1)$. -/
def elimelechRecursiveSteps (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m' + 1, r =>
    if m' + 1 ≤ r then 1
    else if r ≤ 1 then (2 ^ rmBinomDim r (m' + 1)) ^ t * (t * 2 ^ (m' + 1))
    else
      3 * t * 2 ^ (m' + 1) +
        elimelechRecursiveSteps t m' r + elimelechRecursiveSteps t m' (r - 1)

/-- Total bit-operation step count of Elimelech and Schwartz's `COVER(v, r)` (calling
`RECURSIVE(v, r)` once and `SUBADDITIVE(v, r)` via $t$ single-row calls). -/
def elimelechCoverSteps (t m r : ℕ) : ℕ :=
  elimelechRecursiveSteps t m r + t * elimelechRecursiveSteps 1 m r + 2 * t * 2 ^ m

/-- Bit-operation step count of `modifiedRecursive t m r` (`COVER'`'s `RECURSIVE` subroutine):
replaces the brute-force base case ($r \le 1 < m$) with Algorithm 1 (`chainedCoveringAlgSteps`)
on `TauCeti.reindex (reedMullerCode (ZMod 2) (r : ℤ) m) (vecEquivFin (ZMod 2) m)`. -/
noncomputable def modifiedRecursiveSteps (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m' + 1, r =>
    if m' + 1 ≤ r then 1
    else if r ≤ 1 then
      let C' := TauCeti.reindex (reedMullerCode (ZMod 2) (r : ℤ) (m' + 1))
        (vecEquivFin (ZMod 2) (m' + 1))
      chainedCoveringAlgSteps 2 t (Module.finrank (ZMod 2) C') C'
    else
      3 * t * 2 ^ (m' + 1) +
        modifiedRecursiveSteps t m' r + modifiedRecursiveSteps t m' (r - 1)

/-- Total bit-operation step count of the modified algorithm `COVER'(v, r)` (Section 4.2). -/
noncomputable def modifiedCoverSteps (t m r : ℕ) : ℕ :=
  modifiedRecursiveSteps t m r + t * modifiedRecursiveSteps 1 m r + 2 * t * 2 ^ m

private noncomputable def elimelechExpTerm (t m r : ℕ) : ℚ :=
  (t : ℚ) * (2 : ℚ) ^ t * (2 : ℚ) ^ ((t + 1) * (m + 1)) /
    ((2 : ℚ) ^ (t + 1) - 1) ^ r

private lemma two_pow_succ_sub_one_pos (t : ℕ) : (0 : ℚ) < (2 : ℚ) ^ (t + 1) - 1 := by
  have hpow : (2 : ℚ) ≤ (2 : ℚ) ^ (t + 1) := by
    have hnat : 2 ^ 1 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast hnat
  linarith

private lemma two_pow_succ_sub_one_le_three_pow {t : ℕ} (ht : 1 ≤ t) :
    2 ^ (t + 1) - 1 ≤ 3 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · decide
    · have hih := ih hk
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      omega

private lemma elimelechRecursiveSteps_le {t : ℕ} (ht : 1 ≤ t) :
    ∀ (m r : ℕ), 1 ≤ m →
      (elimelechRecursiveSteps t m r : ℚ) ≤
        elimelechExpTerm t m r + 3 * (t : ℚ) * (2 : ℚ) ^ m * (m : ℚ)
  | 0, _, hm => by omega
  | m' + 1, r, hm => by
      rw [elimelechRecursiveSteps]
      have hD_pos : (0 : ℚ) < (2 : ℚ) ^ (t + 1) - 1 := two_pow_succ_sub_one_pos t
      have hDr_pos : (0 : ℚ) < ((2 : ℚ) ^ (t + 1) - 1) ^ r := pow_pos hD_pos r
      have hE_nonneg : 0 ≤ elimelechExpTerm t (m' + 1) r := by
        dsimp only [elimelechExpTerm]
        positivity
      split_ifs with hmr hr1
      · have hm_rat : (1 : ℚ) ≤ ((m' + 1 : ℕ) : ℚ) := by exact_mod_cast hm
        have ht_rat : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
        have h2m_rat : (1 : ℚ) ≤ (2 : ℚ) ^ (m' + 1) := by
          exact_mod_cast Nat.one_le_pow (m' + 1) 2 (by omega)
        have hmul1 : (1 : ℚ) ≤ (t : ℚ) * (2 : ℚ) ^ (m' + 1) := by nlinarith
        have hmul2 : (1 : ℚ) ≤ (t : ℚ) * (2 : ℚ) ^ (m' + 1) * ((m' + 1 : ℕ) : ℚ) := by nlinarith
        push_cast at hmul2 ⊢
        linarith
      · have hlin_nonneg : 0 ≤ 3 * (t : ℚ) * (2 : ℚ) ^ (m' + 1) * ((m' + 1 : ℕ) : ℚ) := by
          positivity
        refine le_trans ?_ (le_add_of_nonneg_right hlin_nonneg)
        have hdim_le : rmBinomDim r (m' + 1) ≤ (m' + 1) + 1 := by
          calc
            rmBinomDim r (m' + 1) ≤ rmBinomDim 1 (m' + 1) := rmBinomDim_mono_left hr1 (m' + 1)
            _ = (m' + 1) + 1 := by
              rw [rmBinomDim_def, Finset.sum_range_succ, Finset.sum_range_one]
              simp [Nat.choose_zero_right, Nat.choose_one_right, add_comm]
        have hnat_le : (2 ^ rmBinomDim r (m' + 1)) ^ t * (t * 2 ^ (m' + 1)) ≤
            t * 2 ^ (t * (m' + 1 + 1) + (m' + 1)) := by
          have h1 : (2 ^ rmBinomDim r (m' + 1)) ^ t ≤ (2 ^ (m' + 1 + 1)) ^ t :=
            Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hdim_le) t
          have h2 : (2 ^ (m' + 1 + 1)) ^ t * (t * 2 ^ (m' + 1)) =
              t * 2 ^ (t * (m' + 1 + 1) + (m' + 1)) := by
            rw [← pow_mul, mul_comm (m' + 1 + 1) t]
            ring_nf
          exact (Nat.mul_le_mul_right _ h1).trans_eq h2
        have hpow_le : (2 : ℚ) ^ (t * (m' + 1 + 1) + (m' + 1)) * ((2 : ℚ) ^ (t + 1) - 1) ^ r ≤
            (2 : ℚ) ^ t * (2 : ℚ) ^ ((t + 1) * (m' + 1 + 1)) := by
          have hr_pow : ((2 : ℚ) ^ (t + 1) - 1) ^ r ≤ ((2 : ℚ) ^ (t + 1)) ^ r :=
            pow_le_pow_left₀ hD_pos.le (by linarith) r
          have hr1_pow : ((2 : ℚ) ^ (t + 1)) ^ r ≤ (2 : ℚ) ^ (t + 1) := by
            rcases Nat.eq_zero_or_pos r with rfl | hr_pos
            · rw [pow_zero]
              exact_mod_cast Nat.one_le_pow (t + 1) 2 (by omega)
            · have hr_eq : r = 1 := by omega
              subst hr_eq
              rw [pow_one]
          have hmul_pow : (2 : ℚ) ^ (t * (m' + 1 + 1) + (m' + 1)) * (2 : ℚ) ^ (t + 1) =
              (2 : ℚ) ^ t * (2 : ℚ) ^ ((t + 1) * (m' + 1 + 1)) := by
            rw [← pow_add, ← pow_add]
            congr 1
            ring
          calc
            (2 : ℚ) ^ (t * (m' + 1 + 1) + (m' + 1)) * ((2 : ℚ) ^ (t + 1) - 1) ^ r
                ≤ (2 : ℚ) ^ (t * (m' + 1 + 1) + (m' + 1)) * ((2 : ℚ) ^ (t + 1)) ^ r := by
                  gcongr
            _ ≤ (2 : ℚ) ^ (t * (m' + 1 + 1) + (m' + 1)) * (2 : ℚ) ^ (t + 1) := by
                  gcongr
            _ = (2 : ℚ) ^ t * (2 : ℚ) ^ ((t + 1) * (m' + 1 + 1)) := hmul_pow
        have hq_le :
            (((2 ^ rmBinomDim r (m' + 1)) ^ t * (t * 2 ^ (m' + 1)) : ℕ) : ℚ) ≤
              elimelechExpTerm t (m' + 1) r := by
          dsimp only [elimelechExpTerm]
          rw [le_div_iff₀ hDr_pos]
          have hq1 : (((2 ^ rmBinomDim r (m' + 1)) ^ t * (t * 2 ^ (m' + 1)) : ℕ) : ℚ) ≤
              (t : ℚ) * (2 : ℚ) ^ (t * (m' + 1 + 1) + (m' + 1)) := by
            exact_mod_cast hnat_le
          calc
            (((2 ^ rmBinomDim r (m' + 1)) ^ t * (t * 2 ^ (m' + 1)) : ℕ) : ℚ) *
                ((2 : ℚ) ^ (t + 1) - 1) ^ r
                ≤ (t : ℚ) * ((2 : ℚ) ^ (t * (m' + 1 + 1) + (m' + 1)) *
                    ((2 : ℚ) ^ (t + 1) - 1) ^ r) := by
                  have := mul_le_mul_of_nonneg_right hq1 hDr_pos.le
                  linarith
            _ ≤ (t : ℚ) * ((2 : ℚ) ^ t * (2 : ℚ) ^ ((t + 1) * (m' + 1 + 1))) := by gcongr
            _ = (t : ℚ) * (2 : ℚ) ^ t * (2 : ℚ) ^ ((t + 1) * (m' + 1 + 1)) := by ring
        exact hq_le
      · have hm'_pos : 1 ≤ m' := by omega
        have ih1 := elimelechRecursiveSteps_le ht m' r hm'_pos
        have ih2 := elimelechRecursiveSteps_le ht m' (r - 1) hm'_pos
        have hr_pos : 1 ≤ r := by omega
        have hExp_sum : elimelechExpTerm t m' r + elimelechExpTerm t m' (r - 1) =
            elimelechExpTerm t (m' + 1) r := by
          dsimp only [elimelechExpTerm]
          obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
          rw [Nat.succ_sub_one, pow_succ ((2 : ℚ) ^ (t + 1) - 1) r']
          have hDr'_pos : (0 : ℚ) < ((2 : ℚ) ^ (t + 1) - 1) ^ r' := pow_pos hD_pos r'
          have h1 : (2 : ℚ) ^ ((t + 1) * (m' + 1 + 1)) =
              (2 : ℚ) ^ ((t + 1) * (m' + 1)) * (2 : ℚ) ^ (t + 1) := by
            rw [← pow_add, mul_add, mul_one]
          rw [h1]
          field_simp [hD_pos.ne', hDr'_pos.ne']
          ring
        have hlin_sum : 3 * (t : ℚ) * (2 : ℚ) ^ (m' + 1) +
            3 * (t : ℚ) * (2 : ℚ) ^ m' * (m' : ℚ) +
            3 * (t : ℚ) * (2 : ℚ) ^ m' * (m' : ℚ) =
            3 * (t : ℚ) * (2 : ℚ) ^ (m' + 1) * ((m' : ℚ) + 1) := by
          rw [pow_succ (2 : ℚ) m']
          ring
        push_cast at ih1 ih2 ⊢
        linarith

private lemma mul_elimelechExpTerm_one_le {t : ℕ} (ht : 1 ≤ t) (m r : ℕ) :
    (t : ℚ) * elimelechExpTerm 1 m r ≤
      elimelechExpTerm t m r + 8 * (t : ℚ) * (2 : ℚ) ^ m := by
  have hD_pos : (0 : ℚ) < (2 : ℚ) ^ (t + 1) - 1 := two_pow_succ_sub_one_pos t
  have hDr_pos : (0 : ℚ) < ((2 : ℚ) ^ (t + 1) - 1) ^ r := pow_pos hD_pos r
  have h3r_pos : (0 : ℚ) < (3 : ℚ) ^ r := by positivity
  by_cases hcmp : 3 ^ r ≤ 2 ^ m
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hbase : (2 : ℕ) ^ (t + 1) - 1 ≤ 3 ^ t := two_pow_succ_sub_one_le_three_pow ht
    have hpow_nat : (2 ^ (t + 1) - 1) ^ r ≤ 3 ^ r * 2 ^ (m * (t - 1)) := by
      calc
        (2 ^ (t + 1) - 1) ^ r ≤ (3 ^ t) ^ r := Nat.pow_le_pow_left hbase r
        _ = 3 ^ r * (3 ^ r) ^ (t - 1) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          calc
            t * r = 1 * r + (t - 1) * r := by
              rw [← add_mul, Nat.add_sub_cancel' ht]
            _ = r + r * (t - 1) := by ring
        _ ≤ 3 ^ r * (2 ^ m) ^ (t - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcmp _)
        _ = 3 ^ r * 2 ^ (m * (t - 1)) := by rw [← pow_mul]
    have hpow_main : 2 * 2 ^ (2 * (m + 1)) * (2 ^ (t + 1) - 1) ^ r ≤
        3 ^ r * (2 ^ t * 2 ^ ((t + 1) * (m + 1))) := by
      have hexp : 1 + 2 * (m + 1) + m * (t - 1) ≤ t + (t + 1) * (m + 1) := by
        have hmt : m * (t - 1) + m = m * t := by
          calc
            m * (t - 1) + m = m * (t - 1) + m * 1 := by ring
            _ = m * (t - 1 + 1) := by ring
            _ = m * t := by rw [Nat.sub_add_cancel ht]
        nlinarith
      calc
        2 * 2 ^ (2 * (m + 1)) * (2 ^ (t + 1) - 1) ^ r
            ≤ 2 * 2 ^ (2 * (m + 1)) * (3 ^ r * 2 ^ (m * (t - 1))) :=
              Nat.mul_le_mul_left _ hpow_nat
        _ = 3 ^ r * 2 ^ (1 + 2 * (m + 1) + m * (t - 1)) := by
              rw [pow_add, pow_add, pow_one]
              ring
        _ ≤ 3 ^ r * 2 ^ (t + (t + 1) * (m + 1)) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
        _ = 3 ^ r * (2 ^ t * 2 ^ ((t + 1) * (m + 1))) := by rw [pow_add]
    have hpow_q : (2 : ℚ) * (2 : ℚ) ^ (2 * (m + 1)) * ((2 : ℚ) ^ (t + 1) - 1) ^ r ≤
        (3 : ℚ) ^ r * ((2 : ℚ) ^ t * (2 : ℚ) ^ ((t + 1) * (m + 1))) := by
      have hcast : ((2 * 2 ^ (2 * (m + 1)) * (2 ^ (t + 1) - 1) ^ r : ℕ) : ℚ) ≤
          ((3 ^ r * (2 ^ t * 2 ^ ((t + 1) * (m + 1))) : ℕ) : ℚ) := by
        exact_mod_cast hpow_main
      have h21 : (2 : ℕ) ^ (t + 1) ≥ 1 := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub h21] at hcast
      exact hcast
    dsimp only [elimelechExpTerm]
    have h3eq : ((2 : ℚ) ^ (1 + 1) - 1) ^ r = (3 : ℚ) ^ r := by norm_num
    rw [h3eq, ← mul_div_assoc, div_le_div_iff₀ h3r_pos hDr_pos]
    calc
      (t : ℚ) * ((1 : ℚ) * (2 : ℚ) ^ 1 * (2 : ℚ) ^ ((1 + 1) * (m + 1))) *
          ((2 : ℚ) ^ (t + 1) - 1) ^ r
          = (t : ℚ) * ((2 : ℚ) * (2 : ℚ) ^ (2 * (m + 1)) * ((2 : ℚ) ^ (t + 1) - 1) ^ r) := by
            ring
      _ ≤ (t : ℚ) * ((3 : ℚ) ^ r * ((2 : ℚ) ^ t * (2 : ℚ) ^ ((t + 1) * (m + 1)))) := by
            gcongr
      _ = (t : ℚ) * (2 : ℚ) ^ t * (2 : ℚ) ^ ((t + 1) * (m + 1)) * (3 : ℚ) ^ r := by ring
  · have hE_nonneg : 0 ≤ elimelechExpTerm t m r := by
      dsimp only [elimelechExpTerm]
      positivity
    refine le_trans ?_ (le_add_of_nonneg_left hE_nonneg)
    have hlt : 2 ^ m < 3 ^ r := Nat.not_le.mp hcmp
    have hq_nat : 2 * 2 ^ (2 * (m + 1)) ≤ 8 * 2 ^ m * 3 ^ r := by
      calc
        2 * 2 ^ (2 * (m + 1)) = 8 * 2 ^ m * 2 ^ m := by
          rw [show 2 * (m + 1) = m + m + 2 by ring, pow_add, pow_add]
          ring
        _ ≤ 8 * 2 ^ m * 3 ^ r := Nat.mul_le_mul_left _ hlt.le
    have hq_q : (2 : ℚ) * (2 : ℚ) ^ (2 * (m + 1)) ≤ 8 * (2 : ℚ) ^ m * (3 : ℚ) ^ r := by
      exact_mod_cast hq_nat
    dsimp only [elimelechExpTerm]
    have h3eq : ((2 : ℚ) ^ (1 + 1) - 1) ^ r = (3 : ℚ) ^ r := by norm_num
    rw [h3eq, ← mul_div_assoc, div_le_iff₀ h3r_pos]
    calc
      (t : ℚ) * ((1 : ℚ) * (2 : ℚ) ^ 1 * (2 : ℚ) ^ ((1 + 1) * (m + 1)))
          = (t : ℚ) * ((2 : ℚ) * (2 : ℚ) ^ (2 * (m + 1))) := by ring
      _ ≤ (t : ℚ) * (8 * (2 : ℚ) ^ m * (3 : ℚ) ^ r) := by gcongr
      _ = 8 * (t : ℚ) * (2 : ℚ) ^ m * (3 : ℚ) ^ r := by ring

/-- **Theorem 12 (`\label{ElimelechRuntime}`, Elimelech–Schwartz complexity)**:
for all $t \ge 1$ and $m, r \in \mathbb{N}$ with $1 \le m$ or $r \le m$ (so either $n = 2^m \ge 2$
or $r = m = 0$), the bit-operation complexity `elimelechCoverSteps t m r` of `COVER` is
$O(t 2^t 2^{(t+1)(\log_2 n + 1)} (2^{t+1} - 1)^{-r} + t n \log_2 n)$, explicitly bounded by
$16$ times that expression. -/
theorem elimelechCoverSteps_le {t m r : ℕ} (ht : 1 ≤ t) (hmr : 1 ≤ m ∨ r ≤ m) :
    (elimelechCoverSteps t m r : ℚ) ≤
      16 * ((t : ℚ) * (2 : ℚ) ^ t * (2 : ℚ) ^ ((t + 1) * (Nat.log 2 (2 ^ m) + 1)) *
          ((2 : ℚ) ^ (t + 1) - 1) ^ (-(r : ℤ)) +
        (t : ℚ) * (2 : ℚ) ^ m * (Nat.log 2 (2 ^ m) : ℚ)) := by
  have hlog : Nat.log 2 (2 ^ m) = m := Nat.log_pow Nat.one_lt_two m
  have hzpow : ((2 : ℚ) ^ (t + 1) - 1) ^ (-(r : ℤ)) =
      (((2 : ℚ) ^ (t + 1) - 1) ^ r)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hlog, hzpow, ← div_eq_mul_inv]
  change (elimelechCoverSteps t m r : ℚ) ≤
    16 * (elimelechExpTerm t m r + (t : ℚ) * (2 : ℚ) ^ m * (m : ℚ))
  rcases hmr with hm | hrm
  · have h1 := elimelechRecursiveSteps_le ht m r hm
    have h2 := elimelechRecursiveSteps_le (t := 1) le_rfl m r hm
    have h3 := mul_elimelechExpTerm_one_le ht m r
    have ht_nonneg : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
    have hm_q : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have h2m : (t : ℚ) * (2 : ℚ) ^ m ≤ (t : ℚ) * (2 : ℚ) ^ m * (m : ℚ) := by
      simpa using mul_le_mul_of_nonneg_left hm_q (by positivity : (0 : ℚ) ≤ (t : ℚ) * (2 : ℚ) ^ m)
    have hrec1 : (t : ℚ) * (elimelechRecursiveSteps 1 m r : ℚ) ≤
        elimelechExpTerm t m r + 11 * (t : ℚ) * (2 : ℚ) ^ m * (m : ℚ) := by
      have hm2 := mul_le_mul_of_nonneg_left h2 ht_nonneg
      simp only [Nat.cast_one] at hm2
      nlinarith
    have hE_nonneg : 0 ≤ elimelechExpTerm t m r := by
      dsimp only [elimelechExpTerm]
      have hD_pos := two_pow_succ_sub_one_pos t
      positivity
    dsimp only [elimelechCoverSteps]
    push_cast
    linarith
  · cases m with
    | zero =>
      have hr0 : r = 0 := by omega
      subst hr0
      have hst : elimelechCoverSteps t 0 0 = 3 * t + 1 := by
        simp [elimelechCoverSteps, elimelechRecursiveSteps]
        omega
      rw [hst]
      have hExp : elimelechExpTerm t 0 0 = (t : ℚ) * (2 : ℚ) ^ (2 * t + 1) := by
        dsimp only [elimelechExpTerm]
        simp [pow_add]
        ring
      rw [hExp]
      have h2t : (4 : ℚ) ≤ (2 : ℚ) ^ (2 * t + 1) := by
        have hnat : 2 ^ 2 ≤ 2 ^ (2 * t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast hnat
      have ht_q : (1 : ℚ) ≤ (t : ℚ) := by exact_mod_cast ht
      push_cast
      nlinarith
    | succ m' =>
      have hm : 1 ≤ m' + 1 := by omega
      have h1 := elimelechRecursiveSteps_le ht (m' + 1) r hm
      have h2 := elimelechRecursiveSteps_le (t := 1) le_rfl (m' + 1) r hm
      have h3 := mul_elimelechExpTerm_one_le ht (m' + 1) r
      have ht_nonneg : (0 : ℚ) ≤ (t : ℚ) := Nat.cast_nonneg t
      have hm_q : (1 : ℚ) ≤ ((m' + 1 : ℕ) : ℚ) := by exact_mod_cast hm
      have h2m : (t : ℚ) * (2 : ℚ) ^ (m' + 1) ≤
          (t : ℚ) * (2 : ℚ) ^ (m' + 1) * ((m' + 1 : ℕ) : ℚ) := by
        simpa using mul_le_mul_of_nonneg_left hm_q
          (by positivity : (0 : ℚ) ≤ (t : ℚ) * (2 : ℚ) ^ (m' + 1))
      have hrec1 : (t : ℚ) * (elimelechRecursiveSteps 1 (m' + 1) r : ℚ) ≤
          elimelechExpTerm t (m' + 1) r +
            11 * (t : ℚ) * (2 : ℚ) ^ (m' + 1) * ((m' + 1 : ℕ) : ℚ) := by
        have hm2 := mul_le_mul_of_nonneg_left h2 ht_nonneg
        simp only [Nat.cast_one] at hm2
        nlinarith
      have hE_nonneg : 0 ≤ elimelechExpTerm t (m' + 1) r := by
        dsimp only [elimelechExpTerm]
        have hD_pos := two_pow_succ_sub_one_pos t
        positivity
      dsimp only [elimelechCoverSteps]
      push_cast at h1 h2m hrec1 ⊢
      linarith

private lemma modifiedRecursiveSteps_le_add_one {t : ℕ} (ht : 1 ≤ t) :
    ∀ (m r : ℕ), modifiedRecursiveSteps t m r ≤ 48 * t * 2 ^ m * (m + 1)
  | 0, _ => by
      rw [modifiedRecursiveSteps]
      nlinarith
  | m' + 1, r => by
      rw [modifiedRecursiveSteps]
      split_ifs with hmr hr1
      · have h2m : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_pow (m' + 1) 2 (by omega)
        exact Nat.mul_pos (Nat.mul_pos (by omega : 0 < 48 * t) h2m) (by omega : 0 < m' + 1 + 1)
      · let C' := TauCeti.reindex (reedMullerCode (ZMod 2) (r : ℤ) (m' + 1))
          (vecEquivFin (ZMod 2) (m' + 1))
        have hdim : Module.finrank (ZMod 2) C' = rmBinomDim r (m' + 1) := by
          rw [finrank_reindex, finrank_reedMullerCode_zmod_two]
        have hdim_pos : 1 ≤ rmBinomDim r (m' + 1) := by
          simpa [rmBinomDim_zero_left] using rmBinomDim_mono_left (Nat.zero_le r) (m' + 1)
        have hdim_le : rmBinomDim r (m' + 1) ≤ (m' + 1) + 1 := by
          calc
            rmBinomDim r (m' + 1) ≤ rmBinomDim 1 (m' + 1) := rmBinomDim_mono_left hr1 (m' + 1)
            _ = (m' + 1) + 1 := by
              rw [rmBinomDim_def, Finset.sum_range_succ, Finset.sum_range_one]
              simp [Nat.choose_zero_right, Nat.choose_one_right, add_comm]
        have hstep := chainedCoveringAlgSteps_le (C := C') 2 ht hdim_pos hdim
        have hcard : Fintype.card (ZMod 2) ^ (m' + 1) = 2 ^ (m' + 1) := by simp [ZMod.card]
        have hlog2 : Nat.log 2 2 + 1 = 2 := by decide
        have hstep_eq : 6 * Fintype.card (ZMod 2) ^ (m' + 1) * t *
            rmBinomDim r (m' + 1) * (Nat.log 2 2 + 1) ^ 2 =
            24 * t * 2 ^ (m' + 1) * rmBinomDim r (m' + 1) := by
          rw [hcard, hlog2]
          ring
        have hmul : 24 * t * 2 ^ (m' + 1) * rmBinomDim r (m' + 1) ≤
            48 * t * 2 ^ (m' + 1) * (m' + 1 + 1) := by
          calc
            24 * t * 2 ^ (m' + 1) * rmBinomDim r (m' + 1)
                ≤ 24 * t * 2 ^ (m' + 1) * (m' + 1 + 1) :=
                  Nat.mul_le_mul_left _ hdim_le
            _ ≤ 48 * t * 2 ^ (m' + 1) * (m' + 1 + 1) := by nlinarith
        dsimp only
        rw [hdim]
        exact (hstep.trans_eq hstep_eq).trans hmul
      · have ih1 := modifiedRecursiveSteps_le_add_one ht m' r
        have ih2 := modifiedRecursiveSteps_le_add_one ht m' (r - 1)
        have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
        have h3le : 3 * t * 2 ^ (m' + 1) ≤ 48 * t * 2 ^ (m' + 1) := by
          have : 3 * (t * 2 ^ (m' + 1)) ≤ 48 * (t * 2 ^ (m' + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          linarith
        calc
          3 * t * 2 ^ (m' + 1) +
              modifiedRecursiveSteps t m' r + modifiedRecursiveSteps t m' (r - 1)
              ≤ 3 * t * 2 ^ (m' + 1) + 48 * t * 2 ^ m' * (m' + 1) +
                  48 * t * 2 ^ m' * (m' + 1) := by omega
          _ = 3 * t * 2 ^ (m' + 1) + 48 * t * (2 * 2 ^ m') * (m' + 1) := by ring
          _ = 3 * t * 2 ^ (m' + 1) + 48 * t * 2 ^ (m' + 1) * (m' + 1) := by rw [← hpow]
          _ ≤ 48 * t * 2 ^ (m' + 1) + 48 * t * 2 ^ (m' + 1) * (m' + 1) := by omega
          _ = 48 * t * 2 ^ (m' + 1) * (m' + 1 + 1) := by ring

private lemma modifiedRecursiveSteps_le_mul {t : ℕ} (ht : 1 ≤ t) :
    ∀ (m r : ℕ), 1 ≤ m → modifiedRecursiveSteps t m r ≤ 48 * t * 2 ^ m * m
  | 0, _, hm => by omega
  | m' + 1, r, hm => by
      rw [modifiedRecursiveSteps]
      split_ifs with hmr hr1
      · have h2m : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_pow (m' + 1) 2 (by omega)
        exact Nat.mul_pos (Nat.mul_pos (by omega : 0 < 48 * t) h2m) (by omega : 0 < m' + 1)
      · let C' := TauCeti.reindex (reedMullerCode (ZMod 2) (r : ℤ) (m' + 1))
          (vecEquivFin (ZMod 2) (m' + 1))
        have hdim : Module.finrank (ZMod 2) C' = rmBinomDim r (m' + 1) := by
          rw [finrank_reindex, finrank_reedMullerCode_zmod_two]
        have hdim_pos : 1 ≤ rmBinomDim r (m' + 1) := by
          simpa [rmBinomDim_zero_left] using rmBinomDim_mono_left (Nat.zero_le r) (m' + 1)
        have hdim_le : rmBinomDim r (m' + 1) ≤ 2 * (m' + 1) := by
          calc
            rmBinomDim r (m' + 1) ≤ rmBinomDim 1 (m' + 1) := rmBinomDim_mono_left hr1 (m' + 1)
            _ = (m' + 1) + 1 := by
              rw [rmBinomDim_def, Finset.sum_range_succ, Finset.sum_range_one]
              simp [Nat.choose_zero_right, Nat.choose_one_right, add_comm]
            _ ≤ 2 * (m' + 1) := by omega
        have hstep := chainedCoveringAlgSteps_le (C := C') 2 ht hdim_pos hdim
        have hcard : Fintype.card (ZMod 2) ^ (m' + 1) = 2 ^ (m' + 1) := by simp [ZMod.card]
        have hlog2 : Nat.log 2 2 + 1 = 2 := by decide
        have hstep_eq : 6 * Fintype.card (ZMod 2) ^ (m' + 1) * t *
            rmBinomDim r (m' + 1) * (Nat.log 2 2 + 1) ^ 2 =
            24 * t * 2 ^ (m' + 1) * rmBinomDim r (m' + 1) := by
          rw [hcard, hlog2]
          ring
        have hmul : 24 * t * 2 ^ (m' + 1) * rmBinomDim r (m' + 1) ≤
            48 * t * 2 ^ (m' + 1) * (m' + 1) := by
          calc
            24 * t * 2 ^ (m' + 1) * rmBinomDim r (m' + 1)
                ≤ 24 * t * 2 ^ (m' + 1) * (2 * (m' + 1)) := by gcongr
            _ = 48 * t * 2 ^ (m' + 1) * (m' + 1) := by ring
        dsimp only
        rw [hdim]
        exact (hstep.trans_eq hstep_eq).trans hmul
      · have hm'_pos : 1 ≤ m' := by omega
        have ih1 := modifiedRecursiveSteps_le_mul ht m' r hm'_pos
        have ih2 := modifiedRecursiveSteps_le_mul ht m' (r - 1) hm'_pos
        have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
        have h3le : 3 * t * 2 ^ (m' + 1) ≤ 48 * t * 2 ^ (m' + 1) := by
          have : 3 * (t * 2 ^ (m' + 1)) ≤ 48 * (t * 2 ^ (m' + 1)) :=
            Nat.mul_le_mul_right _ (by omega)
          linarith
        calc
          3 * t * 2 ^ (m' + 1) +
              modifiedRecursiveSteps t m' r + modifiedRecursiveSteps t m' (r - 1)
              ≤ 3 * t * 2 ^ (m' + 1) + 48 * t * 2 ^ m' * m' + 48 * t * 2 ^ m' * m' := by omega
          _ = 3 * t * 2 ^ (m' + 1) + 48 * t * (2 * 2 ^ m') * m' := by ring
          _ = 3 * t * 2 ^ (m' + 1) + 48 * t * 2 ^ (m' + 1) * m' := by rw [← hpow]
          _ ≤ 48 * t * 2 ^ (m' + 1) + 48 * t * 2 ^ (m' + 1) * m' := by omega
          _ = 48 * t * 2 ^ (m' + 1) * (m' + 1) := by ring

/-- **All-parameter variant of Theorem 13 (`modifiedCoverSteps_le_add_one`)**:
for all $t \ge 1$ and $m, r \in \mathbb{N}$ (including $m = 0$),
`modifiedCoverSteps t m r ≤ 98 * t * 2 ^ m * (m + 1)`. -/
theorem modifiedCoverSteps_le_add_one {t m r : ℕ} (ht : 1 ≤ t) :
    modifiedCoverSteps t m r ≤ 98 * t * 2 ^ m * (m + 1) := by
  have h1 := modifiedRecursiveSteps_le_add_one ht m r
  have h2 := modifiedRecursiveSteps_le_add_one (t := 1) le_rfl m r
  have h2mul : t * modifiedRecursiveSteps 1 m r ≤ 48 * t * 2 ^ m * (m + 1) := by
    calc
      t * modifiedRecursiveSteps 1 m r ≤ t * (48 * 1 * 2 ^ m * (m + 1)) :=
        Nat.mul_le_mul_left t h2
      _ = 48 * t * 2 ^ m * (m + 1) := by ring
  have h3 : 2 * t * 2 ^ m ≤ 2 * t * 2 ^ m * (m + 1) := by nlinarith
  dsimp only [modifiedCoverSteps]
  calc
    modifiedRecursiveSteps t m r + t * modifiedRecursiveSteps 1 m r + 2 * t * 2 ^ m
        ≤ 48 * t * 2 ^ m * (m + 1) + 48 * t * 2 ^ m * (m + 1) + 2 * t * 2 ^ m * (m + 1) := by
          omega
    _ = 98 * t * 2 ^ m * (m + 1) := by ring

/-- **Theorem 13 (`modifiedCoverSteps_le`)**: for all $t \ge 1$ and $m, r \in \mathbb{N}$ with
$1 \le m$ (i.e., blocklength $n = 2^m \ge 2$), `COVER'` runs in time $O(t n \log_2 n)$,
explicitly bounded by $98 \cdot t \cdot 2^m \cdot \log_2(2^m)$. -/
theorem modifiedCoverSteps_le {t m r : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    modifiedCoverSteps t m r ≤ 98 * t * 2 ^ m * Nat.log 2 (2 ^ m) := by
  rw [Nat.log_pow Nat.one_lt_two m]
  have h1 := modifiedRecursiveSteps_le_mul ht m r hm
  have h2 := modifiedRecursiveSteps_le_mul (t := 1) le_rfl m r hm
  have h2mul : t * modifiedRecursiveSteps 1 m r ≤ 48 * t * 2 ^ m * m := by
    calc
      t * modifiedRecursiveSteps 1 m r ≤ t * (48 * 1 * 2 ^ m * m) :=
        Nat.mul_le_mul_left t h2
      _ = 48 * t * 2 ^ m * m := by ring
  have h3 : 2 * t * 2 ^ m ≤ 2 * t * 2 ^ m * m := by nlinarith
  dsimp only [modifiedCoverSteps]
  calc
    modifiedRecursiveSteps t m r + t * modifiedRecursiveSteps 1 m r + 2 * t * 2 ^ m
        ≤ 48 * t * 2 ^ m * m + 48 * t * 2 ^ m * m + 2 * t * 2 ^ m * m := by omega
    _ = 98 * t * 2 ^ m * m := by ring

end ComplexityAnalysis

section NonVacuityCheck

/-- Concrete non-vacuity and bound check on $\mathrm{RM}_2(2, 3)$ ($n = 8, k = 7$) and
$\mathrm{RM}_2(1, 3)$ ($n = 8, k = 4$) with $t = 2$: hypotheses of `modifiedCover_mem`,
`jointErrorCard_modifiedCover_le`, `elimelechCoverSteps_le`, and `modifiedCoverSteps_le` hold
simultaneously on non-degenerate Reed–Muller codes, and `modifiedCover` returns valid codewords
within `modifiedRadiusBound`. -/
theorem elimelechModification_nonvacuous_rm23 (v : Fin 2 → (Fin 3 → ZMod 2) → ZMod 2) :
    (∀ s : Fin 2, modifiedCover 2 3 2 v s ∈ reedMullerCode (ZMod 2) 2 3) ∧
      jointErrorCard v (modifiedCover 2 3 2 v) ≤
        min (modifiedRadiusBound 2 3 2) (2 * modifiedRadiusBound 1 3 2) ∧
      (elimelechCoverSteps 2 3 2 : ℚ) ≤
        16 * ((2 : ℚ) * (2 : ℚ) ^ 2 * (2 : ℚ) ^ ((2 + 1) * (Nat.log 2 (2 ^ 3) + 1)) *
            ((2 : ℚ) ^ (2 + 1) - 1) ^ (-(2 : ℤ)) +
          (2 : ℚ) * (2 : ℚ) ^ 3 * (Nat.log 2 (2 ^ 3) : ℚ)) ∧
      modifiedCoverSteps 2 3 2 ≤ 98 * 2 * 2 ^ 3 * Nat.log 2 (2 ^ 3) :=
  ⟨fun s ↦ modifiedCover_mem 2 3 2 v s,
   jointErrorCard_modifiedCover_le 2 3 2 v,
   elimelechCoverSteps_le (t := 2) (m := 3) (r := 2) (by omega) (Or.inl (by omega)),
   modifiedCoverSteps_le (t := 2) (m := 3) (r := 2) (by omega) (by omega)⟩

end NonVacuityCheck

end Papers.arxiv_2305_05157
