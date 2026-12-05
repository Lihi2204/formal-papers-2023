module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Jarosław Błasiok, "Matrix
   Multiplication and Number On the Forehead Communication", arXiv:2302.11476,
   https://arxiv.org/abs/2302.11476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2302_11476.ColoringAndHypergraph
public import Papers.arxiv_2302_11476.Communication
public import Papers.arxiv_2302_11476.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slice Rank, Cap-Set Bound, and Group Promise Problems

This module formalizes Section 2.8 of `arXiv:2302.11476` (`math.tex:434-475`) together with the
full unconditional proof of Tao's slice-rank method and the Ellenberg–Gijswijt / Tao cap-set bound:

- `IsSlice`, `SliceRank`, `sliceRank`: slice rank of order-3 tensors over any field `K`, with
  sub-additivity (`sliceRank_add_le`), monotonicity under zeroing outs (`sliceRank_zeroOut_le`),
  and domination by tensor rank (`sliceRank_le_tensorRank`).
- `sliceRank_unit`: Tao's Diagonal Lemma (`sliceRank (Tensor.unit m) = m`), proved over every
  field `K` via maximum-support kernel vectors and matrix rank.
- `zeroOutSubrank_le_sliceRank`: `Q_zo(P) ≤ sliceRank (indicatorThreeTensor K P)`.
- `sliceRank_evalNOF_zmod3_le`: Tao's polynomial-method slice-rank upper bound for the `𝔽₃^N`
  group structure tensor, `sliceRank (T_{𝔽₃^N}) ≤ 3 · ((343 / 16)^(1/3))^N`.
- `commComplexity_kroneckerPow_linear_of_submaximal_subrank` (`fct:group-promise-hard`,
  `math.tex:439-449`): non-maximal asymptotic subrank `limsup α(P^{⊗ N})^(1/N) < |α|` implies
  `CC((I, P)^{⊗ N}) ≥ Ω(N)` for every permutation problem `I ⊆ P`.
- `eqGroupProblem` and `commComplexity_eqGroup_zmod3_linear` (`math.tex:457-459`): `Eq_{𝔽₃^N}`
  requires `Ω(N)` deterministic communication.
- `commComplexity_eqGroup_le_of_threeAPFree` (`math.tex:465-474`): a 3-AP-free subset `S ⊆ G` of
  size `|G|^(1 - δ)` yields a deterministic protocol for `Eq_G` with cost
  `≤ δ log₂ |G| + log₂ (log₂ |G|) + 2`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_11476

open Finset Filter
open Cslib (Tensor)

/-! ### Slice Rank and Tao's Diagonal Lemma -/

section SliceRank

/-- An order-3 tensor `S : Tensor K X Y Z` is a *slice* if it factors as a function of one
coordinate times a function of the other two (`math.tex:143, 512`). -/
@[expose] def IsSlice {K X Y Z : Type*} [Mul K] (S : Tensor K X Y Z) : Prop :=
  (∃ (f : X → K) (g : Y → Z → K), S = fun x y z => f x * g y z) ∨
  (∃ (f : Y → K) (g : X → Z → K), S = fun x y z => f y * g x z) ∨
  (∃ (f : Z → K) (g : X → Y → K), S = fun x y z => f z * g x y)

/-- `SliceRank r T` holds when `T` is a sum of `r` slices. -/
@[expose] def SliceRank {K X Y Z : Type*} [AddCommMonoid K] [Mul K]
    (r : ℕ) (T : Tensor K X Y Z) : Prop :=
  ∃ S : Fin r → Tensor K X Y Z, (∀ i, IsSlice (S i)) ∧ T = ∑ i, S i

theorem exists_sliceRank {K X Y Z : Type*} [Semiring K] [Finite X] (T : Tensor K X Y Z) :
    ∃ r : ℕ, SliceRank r T := by
  classical
  have := Fintype.ofFinite X
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  refine ⟨Fintype.card X, fun i x y z => (if x = e i then (1 : K) else 0) * T (e i) y z,
    fun i => Or.inl ⟨fun x => if x = e i then 1 else 0, fun y z => T (e i) y z, rfl⟩, ?_⟩
  funext x y z
  simp only [Finset.sum_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm x)]
  · simp
  · intro i _ hi
    have hne : x ≠ e i := fun h => hi (by simp [h])
    simp [hne]
  · intro h; exact absurd (mem_univ _) h

/-- The slice rank of an order-3 tensor `T : Tensor K X Y Z`. -/
noncomputable def sliceRank {K X Y Z : Type*} [AddCommMonoid K] [Mul K]
    (T : Tensor K X Y Z) : ℕ :=
  sInf {r : ℕ | SliceRank r T}

theorem sliceRank_spec {K X Y Z : Type*} [Semiring K] [Finite X] (T : Tensor K X Y Z) :
    SliceRank (sliceRank T) T := by
  obtain ⟨r, hr⟩ := exists_sliceRank T
  exact Nat.sInf_mem (s := {r : ℕ | SliceRank r T}) ⟨r, hr⟩

theorem sliceRank_le_of_sliceRank {K X Y Z : Type*} [AddCommMonoid K] [Mul K]
    {T : Tensor K X Y Z} {r : ℕ} (h : SliceRank r T) : sliceRank T ≤ r :=
  Nat.sInf_le h

/-- Slice rank is sub-additive: `sr(A + B) ≤ sr(A) + sr(B)`. -/
theorem sliceRank_add_le {K X Y Z : Type*} [Semiring K] [Finite X]
    (A B : Tensor K X Y Z) :
    sliceRank (A + B) ≤ sliceRank A + sliceRank B := by
  obtain ⟨S₁, hS₁, hA⟩ := sliceRank_spec A
  obtain ⟨S₂, hS₂, hB⟩ := sliceRank_spec B
  let S : Fin (sliceRank A + sliceRank B) → Tensor K X Y Z :=
    Fin.addCases (motive := fun _ => Tensor K X Y Z) S₁ S₂
  refine sliceRank_le_of_sliceRank ⟨S, fun i =>
    Fin.addCases (fun i₁ => by simpa [S, Fin.addCases_left] using hS₁ i₁)
      (fun i₂ => by simpa [S, Fin.addCases_right] using hS₂ i₂) i, ?_⟩
  funext x y z
  have h1 := congrFun (congrFun (congrFun hA x) y) z
  have h2 := congrFun (congrFun (congrFun hB x) y) z
  change A x y z + B x y z = (∑ i, S i) x y z
  rw [h1, h2]
  simp only [Finset.sum_apply, S]
  rw [Fin.sum_univ_add]
  simp [Fin.addCases_left, Fin.addCases_right]

/-- Pulling back a tensor along arbitrary coordinate maps cannot increase slice rank. -/
theorem sliceRank_comp_le {K X Y Z X' Y' Z' : Type*} [Semiring K] [Finite X']
    (T : Tensor K X' Y' Z') (fX : X → X') (fY : Y → Y') (fZ : Z → Z') :
    sliceRank (fun x y z => T (fX x) (fY y) (fZ z)) ≤ sliceRank T := by
  obtain ⟨S, hS, hT⟩ := sliceRank_spec T
  refine sliceRank_le_of_sliceRank ⟨fun i x y z => S i (fX x) (fY y) (fZ z), fun i => ?_, ?_⟩
  · rcases hS i with ⟨f, g, h⟩ | ⟨f, g, h⟩ | ⟨f, g, h⟩
    · exact Or.inl ⟨f ∘ fX, fun y z => g (fY y) (fZ z), by funext x y z; simp [h]⟩
    · exact Or.inr (Or.inl ⟨f ∘ fY, fun x z => g (fX x) (fZ z), by funext x y z; simp [h]⟩)
    · exact Or.inr (Or.inr ⟨f ∘ fZ, fun x y => g (fX x) (fY y), by funext x y z; simp [h]⟩)
  · funext x y z
    have h1 := congrFun (congrFun (congrFun hT (fX x)) (fY y)) (fZ z)
    simpa [Finset.sum_apply] using h1

/-- Slice rank is monotone under zeroing outs (`math.tex:512`). -/
theorem sliceRank_zeroOut_le {K X Y Z : Type*} [Semiring K] [Finite X]
    (T : Tensor K X Y Z) (X' : Set X) (Y' : Set Y) (Z' : Set Z) :
    sliceRank (tensorZeroOut T X' Y' Z') ≤ sliceRank T := by
  classical
  obtain ⟨S, hS, hT⟩ := sliceRank_spec T
  refine sliceRank_le_of_sliceRank ⟨fun i => tensorZeroOut (S i) X' Y' Z', fun i => ?_, ?_⟩
  · rcases hS i with ⟨f, g, h⟩ | ⟨f, g, h⟩ | ⟨f, g, h⟩
    · refine Or.inl ⟨fun x => if x ∈ X' then f x else 0,
        fun y z => if y ∈ Y' ∧ z ∈ Z' then g y z else 0, ?_⟩
      funext x y z
      simp only [tensorZeroOut_apply_eq_ite, h]
      by_cases hx : x ∈ X' <;> by_cases hy : y ∈ Y' <;> by_cases hz : z ∈ Z' <;>
        simp [hx, hy, hz]
    · refine Or.inr (Or.inl ⟨fun y => if y ∈ Y' then f y else 0,
        fun x z => if x ∈ X' ∧ z ∈ Z' then g x z else 0, ?_⟩)
      funext x y z
      simp only [tensorZeroOut_apply_eq_ite, h]
      by_cases hx : x ∈ X' <;> by_cases hy : y ∈ Y' <;> by_cases hz : z ∈ Z' <;>
        simp [hx, hy, hz]
    · refine Or.inr (Or.inr ⟨fun z => if z ∈ Z' then f z else 0,
        fun x y => if x ∈ X' ∧ y ∈ Y' then g x y else 0, ?_⟩)
      funext x y z
      simp only [tensorZeroOut_apply_eq_ite, h]
      by_cases hx : x ∈ X' <;> by_cases hy : y ∈ Y' <;> by_cases hz : z ∈ Z' <;>
        simp [hx, hy, hz]
  · funext x y z
    have h1 := congrFun (congrFun (congrFun hT x) y) z
    simp only [tensorZeroOut_apply_eq_ite, h1, Finset.sum_apply]
    split_ifs <;> simp

/-- Every tensor has slice rank at most its tensor rank. -/
theorem sliceRank_le_tensorRank {K X Y Z : Type*} [CommSemiring K] [Finite X] [Finite Y]
    (T : Tensor K X Y Z) : sliceRank T ≤ tensorRank T := by
  obtain ⟨α, β, γ, hT⟩ := tensorRank_spec T
  refine sliceRank_le_of_sliceRank
    ⟨fun i x y z => α i x * (β i y * γ z i),
      fun i => Or.inl ⟨fun x => α i x, fun y z => β i y * γ z i, rfl⟩, ?_⟩
  funext x y z
  have h := congrFun (congrFun (congrFun hT x) y) z
  rw [Tensor.restrict_unit] at h
  rw [← h]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Every subspace `W ≤ (Fin m → K)` contains a vector of support size at least `finrank K W`. -/
private theorem exists_mem_support_ge_finrank {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (W : Submodule K (Fin m → K)) :
    ∃ c ∈ W, Module.finrank K W ≤ (Finset.univ.filter fun i : Fin m => c i ≠ 0).card := by
  classical
  let supp (c : Fin m → K) : Finset (Fin m) := Finset.univ.filter fun i => c i ≠ 0
  have hne : (Finset.image (fun c : W => (supp c.1).card) ∅).Nonempty ∨
      ∃ d ≤ m, ∃ c ∈ W, (supp c).card = d :=
    Or.inr ⟨0, Nat.zero_le m, 0, W.zero_mem, by simp [supp]⟩
  -- Pick `c ∈ W` maximizing `(supp c).card` (bounded above by `m`).
  let sizes : Finset ℕ := (Finset.range (m + 1)).filter fun d => ∃ c ∈ W, (supp c).card = d
  have hsizes_ne : sizes.Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_range.mpr (Nat.zero_lt_succ m), 0, W.zero_mem, by simp [supp]⟩⟩
  let dmax := sizes.max' hsizes_ne
  obtain ⟨c, hcW, hcCard⟩ := (mem_filter.mp (Finset.max'_mem sizes hsizes_ne)).2
  have hmax : ∀ w ∈ W, (supp w).card ≤ (supp c).card := fun w hw => by
    have hle : (supp w).card ≤ m := by
      simpa using Finset.card_le_univ (supp w)
    have hmem : (supp w).card ∈ sizes :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), w, hw, rfl⟩
    exact hcCard ▸ Finset.le_max' sizes _ hmem
  -- Restrict `W` to coordinates in `supp c`.
  let res : W →ₗ[K] ({i : Fin m // i ∈ supp c} → K) :=
    { toFun := fun w i => w.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro ⟨w, hwW⟩ hwker
    apply Subtype.ext
    by_contra hw0
    have hex : ∃ i₀ : Fin m, w i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero_on_S : ∀ i ∈ supp c, w i = 0 := fun i hi =>
      congrFun (LinearMap.mem_ker.mp hwker) ⟨i, hi⟩
    have hi₀_not : i₀ ∉ supp c := fun h => hi₀ (hzero_on_S i₀ h)
    have hsub : insert i₀ (supp c) ⊆ supp (c + w) := by
      intro i hi
      rw [mem_insert] at hi
      simp only [supp, mem_filter, mem_univ, true_and, Pi.add_apply]
      rcases hi with rfl | hiS
      · have hc0 : c i = 0 := by
          by_contra hne; exact hi₀_not (mem_filter.mpr ⟨mem_univ _, hne⟩)
        simpa [hc0] using hi₀
      · have hci : c i ≠ 0 := (mem_filter.mp hiS).2
        simpa [hzero_on_S i hiS] using hci
    have hlt : (supp c).card < (supp (c + w)).card := by
      have h1 : (insert i₀ (supp c)).card = (supp c).card + 1 := card_insert_of_notMem hi₀_not
      have h2 := Finset.card_le_card hsub
      omega
    exact absurd (hmax (c + w) (W.add_mem hcW hwW)) (not_le.mpr hlt)
  refine ⟨c, hcW, ?_⟩
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi, Fintype.card_coe] using hle

/-- **Tao's Diagonal Lemma (`[T16]`)**: Over any field `K`, the unit (diagonal) tensor `unit m` has
slice rank equal to `m`. -/
theorem sliceRank_unit (K : Type*) [Field K] (m : ℕ) :
    sliceRank (Tensor.unit m : Tensor K (Fin m) (Fin m) (Fin m)) = m := by
  classical
  apply le_antisymm
  · refine sliceRank_le_of_sliceRank ⟨fun i x y z =>
        (if x = i then (1 : K) else 0) * (if y = i ∧ z = i then (1 : K) else 0),
      fun i => Or.inl ⟨fun x => if x = i then 1 else 0,
        fun y z => if y = i ∧ z = i then 1 else 0, rfl⟩, ?_⟩
    funext x y z
    simp only [Tensor.unit_apply, Finset.sum_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single x (fun i _ hi => by simp [Ne.symm hi])
      (fun h => absurd (mem_univ x) h)]
    simp only [ite_true]
    by_cases h1 : x = y <;> by_cases h2 : y = z
    · subst h1; subst h2; simp
    · subst h1; simp [h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]
  · set r := sliceRank (Tensor.unit m : Tensor K (Fin m) (Fin m) (Fin m))
    obtain ⟨S, hS, hEq⟩ := sliceRank_spec (Tensor.unit m : Tensor K (Fin m) (Fin m) (Fin m))
    let is1 (i : Fin r) : Prop := ∃ (f : Fin m → K) (g : Fin m → Fin m → K),
      S i = fun x y z => f x * g y z
    let is2 (i : Fin r) : Prop := ¬ is1 i ∧ ∃ (f : Fin m → K) (g : Fin m → Fin m → K),
      S i = fun x y z => f y * g x z
    let is3 (i : Fin r) : Prop := ¬ is1 i ∧ ¬ is2 i
    let I₁ : Finset (Fin r) := Finset.univ.filter is1
    let I₂ : Finset (Fin r) := Finset.univ.filter is2
    let I₃ : Finset (Fin r) := Finset.univ.filter is3
    have hcard_sum : I₁.card + I₂.card + I₃.card = r := by
      have h12 : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1
      have h123 : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_left.mpr fun i hi h3 => by
        rw [mem_union] at hi; rw [mem_filter] at h3
        rcases hi with h1 | h2
        · exact h3.2.1 (mem_filter.mp h1).2
        · exact h3.2.2 (mem_filter.mp h2).2
      have hunion : I₁ ∪ I₂ ∪ I₃ = Finset.univ := by
        ext i
        by_cases h1 : is1 i <;> by_cases h2 : is2 i <;> simp [I₁, I₂, I₃, is3, h1, h2]
      rw [← card_union_of_disjoint h12, ← card_union_of_disjoint h123, hunion, card_univ,
        Fintype.card_fin]
    have h3_slice (i : {i : Fin r // i ∈ I₃}) :
        ∃ (f : Fin m → K) (g : Fin m → Fin m → K), S i.1 = fun x y z => f z * g x y := by
      have hi := (mem_filter.mp i.2).2
      rcases hS i.1 with h1 | h2 | h3
      · exact absurd h1 hi.1
      · exact absurd ⟨hi.1, h2⟩ hi.2
      · exact h3
    choose f₃ g₃ hS₃ using h3_slice
    let L : (Fin m → K) →ₗ[K] ({i : Fin r // i ∈ I₃} → K) :=
      { toFun := fun c i => ∑ z : Fin m, f₃ i z * c z
        map_add' := fun c₁ c₂ => funext fun i => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun a c => funext fun i => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring }
    have hker_dim : m ≤ Module.finrank K (LinearMap.ker L) + I₃.card := by
      have hrn := LinearMap.finrank_range_add_finrank_ker L
      have hdom : Module.finrank K (Fin m → K) = m := by simp
      have hcod : Module.finrank K (LinearMap.range L) ≤ I₃.card := by
        have hle := Submodule.finrank_le (LinearMap.range L)
        simpa [Module.finrank_pi, Fintype.card_coe] using hle
      omega
    obtain ⟨c, hcKer, hcSupp⟩ := exists_mem_support_ge_finrank (LinearMap.ker L)
    let M : Matrix (Fin m) (Fin m) K := Matrix.of fun x y => ∑ z : Fin m, Tensor.unit m x y z * c z
    have hM_diag : M = Matrix.diagonal c := by
      ext x y
      simp only [M, Matrix.of_apply, Tensor.unit_apply, ite_mul, one_mul, zero_mul,
        Matrix.diagonal_apply]
      by_cases hxy : x = y
      · subst hxy
        rw [Finset.sum_eq_single x (fun z _ hz => by simp [Ne.symm hz])
          (fun h => absurd (mem_univ x) h)]
        simp
      · simp [hxy]
    have hM_rank_ge : (Finset.univ.filter fun i : Fin m => c i ≠ 0).card ≤ M.rank := by
      rw [hM_diag, Matrix.rank_diagonal]
      have hcard : Fintype.card {i : Fin m // c i ≠ 0} =
          (Finset.univ.filter fun i : Fin m => c i ≠ 0).card := by
        rw [Fintype.card_subtype]
      exact hcard.ge
    -- Contract each slice `S i` with `c`: slices in `I₃` vanish; slices in `I₁ ∪ I₂` have rank ≤ 1.
    let Mi (i : Fin r) : Matrix (Fin m) (Fin m) K :=
      Matrix.of fun x y => ∑ z : Fin m, S i x y z * c z
    have hM_sum : M = ∑ i : Fin r, Mi i := by
      ext x y
      simp only [M, Mi, Matrix.sum_apply, Matrix.of_apply, hEq, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    have hMi_zero : ∀ i ∈ I₃, Mi i = 0 := fun i hi => by
      ext x y
      simp only [Mi, Matrix.of_apply, Matrix.zero_apply, hS₃ ⟨i, hi⟩]
      have h0 : ∑ z : Fin m, f₃ ⟨i, hi⟩ z * c z = 0 :=
        congrFun (LinearMap.mem_ker.mp hcKer) ⟨i, hi⟩
      calc ∑ z : Fin m, f₃ ⟨i, hi⟩ z * g₃ ⟨i, hi⟩ x y * c z
          = g₃ ⟨i, hi⟩ x y * ∑ z : Fin m, f₃ ⟨i, hi⟩ z * c z := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
        _ = 0 := by rw [h0, mul_zero]
    have hrank_vecMulVec (u v : Fin m → K) : (Matrix.vecMulVec u v).rank ≤ 1 := by
      have hrange : LinearMap.range (Matrix.vecMulVec u v).mulVecLin ≤ Submodule.span K {u} := by
        rintro _ ⟨w, rfl⟩
        have hEqW : (Matrix.vecMulVec u v).mulVecLin w = (v ⬝ᵥ w) • u := by
          ext x
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
            Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => by ring
        rw [hEqW]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
      calc (Matrix.vecMulVec u v).rank
          ≤ Module.finrank K (Submodule.span K {u}) := Submodule.finrank_mono hrange
        _ ≤ 1 := (finrank_span_le_card ({u} : Set (Fin m → K))).trans (by simp)
    have hMi_rank_le_one : ∀ i ∈ I₁ ∪ I₂, (Mi i).rank ≤ 1 := by
      intro i hi
      rw [mem_union, mem_filter, mem_filter] at hi
      rcases hi with ⟨-, ⟨f, g, hSi⟩⟩ | ⟨-, -, ⟨f, g, hSi⟩⟩
      · have hmat : Mi i = Matrix.vecMulVec f (fun y => ∑ z, g y z * c z) := by
          ext x y
          simp only [Mi, Matrix.of_apply, hSi, Matrix.vecMulVec_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [hmat]; exact hrank_vecMulVec _ _
      · have hmat : Mi i = Matrix.vecMulVec (fun x => ∑ z, g x z * c z) f := by
          ext x y
          simp only [Mi, Matrix.of_apply, hSi, Matrix.vecMulVec_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun z _ => by ring
        rw [hmat]; exact hrank_vecMulVec _ _
    have hrank_add (A B : Matrix (Fin m) (Fin m) K) : (A + B).rank ≤ A.rank + B.rank := by
      have hsup : LinearMap.range (A + B).mulVecLin ≤
          LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
        rintro _ ⟨w, rfl⟩
        rw [Matrix.mulVecLin_add, LinearMap.add_apply]
        exact Submodule.add_mem_sup ⟨w, rfl⟩ ⟨w, rfl⟩
      have hle1 := Submodule.finrank_mono hsup
      have hle2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin)
        (LinearMap.range B.mulVecLin)
      change Module.finrank K (LinearMap.range (A + B).mulVecLin) ≤
        Module.finrank K (LinearMap.range A.mulVecLin) +
        Module.finrank K (LinearMap.range B.mulVecLin)
      omega
    have hrank_sum_le : ∀ (T : Finset (Fin r)),
        (∑ i ∈ T, Mi i).rank ≤ ∑ i ∈ T, (Mi i).rank := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (hrank_add _ _).trans (Nat.add_le_add_left ih _)
    have hM_eq_I12 : M = ∑ i ∈ I₁ ∪ I₂, Mi i := by
      rw [hM_sum]
      have hsplit : Finset.univ = (I₁ ∪ I₂) ∪ I₃ := by
        ext i
        by_cases h1 : is1 i <;> by_cases h2 : is2 i <;> simp [I₁, I₂, I₃, is3, h1, h2]
      have hdisj : Disjoint (I₁ ∪ I₂) I₃ := Finset.disjoint_left.mpr fun i hi h3 => by
        rw [mem_union] at hi; rw [mem_filter] at h3
        rcases hi with h1 | h2
        · exact h3.2.1 (mem_filter.mp h1).2
        · exact h3.2.2 (mem_filter.mp h2).2
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_eq_zero hMi_zero, add_zero]
    have hM_rank_le : M.rank ≤ I₁.card + I₂.card := by
      have h12 : Disjoint I₁ I₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1
      calc M.rank = (∑ i ∈ I₁ ∪ I₂, Mi i).rank := by rw [hM_eq_I12]
        _ ≤ ∑ i ∈ I₁ ∪ I₂, (Mi i).rank := hrank_sum_le _
        _ ≤ ∑ _i ∈ I₁ ∪ I₂, 1 := Finset.sum_le_sum hMi_rank_le_one
        _ = (I₁ ∪ I₂).card := by simp
        _ = I₁.card + I₂.card := Finset.card_union_of_disjoint h12
    omega

/-- The zeroing-out subrank of a `{0, 1}`-valued tensor `P` is bounded above by the slice rank
of its indicator tensor over any field `K` (`math.tex:143`). -/
theorem zeroOutSubrank_le_sliceRank (K : Type*) [Field K] {A B C : Type*}
    [Finite A] (P : Finset (A × B × C)) :
    zeroOutSubrank P ≤ sliceRank (Tensor.indicatorThreeTensor K (P : Set (A × B × C))) := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_isIndependentSet_card_eq_indepNum (PromiseProblem.ofPromise P)
  set m := zeroOutSubrank P
  let e : Fin m ≃ {t // t ∈ S} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard)).symm
  let fA : Fin m → A := fun i => (e i).1.1
  let fB : Fin m → B := fun j => (e j).1.2.1
  let fC : Fin m → C := fun k => (e k).1.2.2
  have hcomp : (fun i j k => Tensor.indicatorThreeTensor K (P : Set (A × B × C))
      (fA i) (fB j) (fC k)) = Tensor.unit m := by
    funext i j k
    simp only [Tensor.indicatorThreeTensor_apply, mem_coe, Tensor.unit_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · intro hP
      have hmem : (fA i, fB j, fC k) ∈ S :=
        hS.2.2 (fA i, fB j, fC k) hP ⟨(e i).1, (e i).2, rfl⟩
          ⟨(e j).1, (e j).2, rfl⟩ ⟨(e k).1, (e k).2, rfl⟩
      have he1 : (fA i, fB j, fC k) = (e i).1 := hS.2.1.1 _ hmem _ (e i).2 rfl
      have he2 : (fA i, fB j, fC k) = (e j).1 := hS.2.1.2.1 _ hmem _ (e j).2 rfl
      have he3 : (fA i, fB j, fC k) = (e k).1 := hS.2.1.2.2 _ hmem _ (e k).2 rfl
      have hij : i = j := e.injective (Subtype.ext (he1.symm.trans he2))
      have hjk : j = k := e.injective (Subtype.ext (he2.symm.trans he3))
      exact ⟨hij, hjk⟩
    · rintro ⟨rfl, rfl⟩
      exact hS.1 (e i).2
  rw [← sliceRank_unit K m, ← hcomp]
  exact sliceRank_comp_le (Tensor.indicatorThreeTensor K (P : Set (A × B × C))) fA fB fC

end SliceRank

/-! ### Tao's Cap-Set Slice-Rank Bound over `𝔽₃^N` (`[T16, CLP17, ED17]`) -/

section CapSet

/-- Degree-`≤ 2` polynomial expansion of `1 - (u + v + w)^2` over `ZMod 3`. -/
private def zmod3Coeff (a b c : Fin 3) : ZMod 3 :=
  match a.val, b.val, c.val with
  | 0, 0, 0 => 1
  | 2, 0, 0 => 2
  | 0, 2, 0 => 2
  | 0, 0, 2 => 2
  | 1, 1, 0 => 1
  | 1, 0, 1 => 1
  | 0, 1, 1 => 1
  | _, _, _ => 0

private theorem zmod3Coeff_eq_zero_of_gt {a b c : Fin 3} (h : 2 < a.val + b.val + c.val) :
    zmod3Coeff a b c = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [zmod3Coeff]

private theorem zmod3_indicator_eq_sum (u v w : ZMod 3) :
    (if u + v + w = 0 then (1 : ZMod 3) else 0) =
      ∑ t : Fin 3 × Fin 3 × Fin 3,
        zmod3Coeff t.1 t.2.1 t.2.2 * u ^ t.1.val * v ^ t.2.1.val * w ^ t.2.2.val := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> decide

/-- **Tao's Slice-Rank Bound for `𝔽₃^N` (`[T16]`)**: the slice rank of the structure tensor
`T_{𝔽₃^N}` (indicator of `x + y + z = 0`) is at most `3 · #{a : Fin N → Fin 3 | ∑ a_i ≤ 2N/3}`. -/
theorem sliceRank_evalNOF_zmod3_le_card (N : ℕ) :
    sliceRank (Tensor.indicatorThreeTensor (ZMod 3)
        (evalNOF (Fin N → ZMod 3) :
          Set ((Fin N → ZMod 3) × (Fin N → ZMod 3) × (Fin N → ZMod 3)))) ≤
      3 * (Finset.univ.filter fun a : Fin N → Fin 3 => ∑ i, (a i).val ≤ 2 * N / 3).card := by
  classical
  let T : Tensor (ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) :=
    Tensor.indicatorThreeTensor (ZMod 3)
      (evalNOF (Fin N → ZMod 3) :
        Set ((Fin N → ZMod 3) × (Fin N → ZMod 3) × (Fin N → ZMod 3)))
  let lowSet : Finset (Fin N → Fin 3) :=
    Finset.univ.filter fun a => ∑ i, (a i).val ≤ 2 * N / 3
  let Deg := Fin N → Fin 3 × Fin 3 × Fin 3
  let validDeg : Finset Deg :=
    Finset.univ.filter fun d => ∀ i, (d i).1.val + (d i).2.1.val + (d i).2.2.val ≤ 2
  let coeff (d : Deg) : ZMod 3 := ∏ i : Fin N, zmod3Coeff (d i).1 (d i).2.1 (d i).2.2
  have hT_expand : ∀ x y z : Fin N → ZMod 3,
      T x y z = ∑ d ∈ validDeg,
        coeff d * (∏ i, (x i) ^ (d i).1.val) * (∏ i, (y i) ^ (d i).2.1.val) *
          (∏ i, (z i) ^ (d i).2.2.val) := by
    intro x y z
    have hprod : T x y z = ∏ i : Fin N, (if x i + y i + z i = 0 then (1 : ZMod 3) else 0) := by
      simp only [T, Tensor.indicatorThreeTensor_apply, mem_coe, mem_evalNOF]
      by_cases h : x + y + z = 0
      · rw [ite_eq_left h]
        exact (Finset.prod_eq_one fun i _ => ite_eq_left (congrFun h i)).symm
      · rw [ite_eq_right h]
        have hex : ∃ i, x i + y i + z i ≠ 0 := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact (Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm
    rw [hprod]
    simp_rw [zmod3_indicator_eq_sum]
    rw [Fintype.prod_sum]
    have hterm : ∀ d : Deg,
        (∏ i : Fin N, zmod3Coeff (d i).1 (d i).2.1 (d i).2.2 *
          (x i) ^ (d i).1.val * (y i) ^ (d i).2.1.val * (z i) ^ (d i).2.2.val) =
        coeff d * (∏ i, (x i) ^ (d i).1.val) * (∏ i, (y i) ^ (d i).2.1.val) *
          (∏ i, (z i) ^ (d i).2.2.val) := fun d => by
      simp only [coeff, Finset.prod_mul_distrib]
    simp_rw [hterm]
    symm
    refine Finset.sum_subset (filter_subset _ _) fun d _ hd => ?_
    simp only [validDeg, mem_filter, mem_univ, true_and, not_forall, not_le] at hd
    obtain ⟨i, hi⟩ := hd
    have h0 : coeff d = 0 := Finset.prod_eq_zero (mem_univ i) (zmod3Coeff_eq_zero_of_gt hi)
    simp [h0]
  -- Partition `validDeg` into three disjoint subsets according to which coordinate sum ≤ 2N/3.
  let D₁ := validDeg.filter fun d => ∑ i, (d i).1.val ≤ 2 * N / 3
  let D₂ := validDeg.filter fun d =>
    ¬ (∑ i, (d i).1.val ≤ 2 * N / 3) ∧ ∑ i, (d i).2.1.val ≤ 2 * N / 3
  let D₃ := validDeg.filter fun d =>
    ¬ (∑ i, (d i).1.val ≤ 2 * N / 3) ∧ ¬ (∑ i, (d i).2.1.val ≤ 2 * N / 3)
  have hD_cover : ∀ d ∈ validDeg, d ∈ D₁ ∨ d ∈ D₂ ∨ d ∈ D₃ := fun d hd => by
    simp only [D₁, D₂, D₃, mem_filter, hd, true_and]
    tauto
  have hD3_low : ∀ d ∈ D₃, ∑ i, (d i).2.2.val ≤ 2 * N / 3 := by
    intro d hd
    simp only [D₃, validDeg, mem_filter, mem_univ, true_and] at hd
    have hsum : ∑ i : Fin N, ((d i).1.val + (d i).2.1.val + (d i).2.2.val) ≤ 2 * N := by
      calc ∑ i : Fin N, ((d i).1.val + (d i).2.1.val + (d i).2.2.val)
          ≤ ∑ _i : Fin N, 2 := Finset.sum_le_sum fun i _ => hd.1 i
        _ = 2 * N := by simp [mul_comm]
    simp only [Finset.sum_add_distrib] at hsum
    omega
  let T₁ : Tensor (ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) :=
    fun x y z => ∑ d ∈ D₁, coeff d * (∏ i, (x i) ^ (d i).1.val) *
      (∏ i, (y i) ^ (d i).2.1.val) * (∏ i, (z i) ^ (d i).2.2.val)
  let T₂ : Tensor (ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) :=
    fun x y z => ∑ d ∈ D₂, coeff d * (∏ i, (x i) ^ (d i).1.val) *
      (∏ i, (y i) ^ (d i).2.1.val) * (∏ i, (z i) ^ (d i).2.2.val)
  let T₃ : Tensor (ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) (Fin N → ZMod 3) :=
    fun x y z => ∑ d ∈ D₃, coeff d * (∏ i, (x i) ^ (d i).1.val) *
      (∏ i, (y i) ^ (d i).2.1.val) * (∏ i, (z i) ^ (d i).2.2.val)
  have hT_split : T = T₁ + (T₂ + T₃) := by
    funext x y z
    rw [hT_expand x y z]
    simp only [Pi.add_apply, T₁, T₂, T₃]
    have hd12 : Disjoint D₁ D₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1
    have hd123 : Disjoint (D₁ ∪ D₂) D₃ := Finset.disjoint_left.mpr fun d h12 h3 => by
      rw [mem_union] at h12; simp only [D₁, D₂, D₃, mem_filter] at h12 h3
      rcases h12 with h1 | h2
      · exact h3.2.1 h1.2
      · exact h3.2.2 h2.2.2
    have hu : D₁ ∪ D₂ ∪ D₃ = validDeg := by
      ext d; simp only [mem_union, D₁, D₂, D₃, mem_filter]; tauto
    rw [← hu, Finset.sum_union hd123, Finset.sum_union hd12, add_assoc]
  let e : Fin lowSet.card ≃ {a // a ∈ lowSet} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe lowSet)).symm
  have hsr₁ : sliceRank T₁ ≤ lowSet.card := by
    refine sliceRank_le_of_sliceRank ⟨fun j x y z =>
        (∏ i, (x i) ^ ((e j).1 i).val) *
          ∑ d ∈ D₁.filter (fun d => (fun i => (d i).1) = (e j).1),
            coeff d * (∏ i, (y i) ^ (d i).2.1.val) * (∏ i, (z i) ^ (d i).2.2.val),
      fun j => Or.inl ⟨_, _, rfl⟩, ?_⟩
    funext x y z
    simp only [T₁, Finset.sum_apply, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : Deg => fun i => (d i).1)
      (t := lowSet) (fun d hd => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2⟩)]
    rw [← Finset.sum_coe_sort lowSet]
    refine Fintype.sum_equiv e.symm _ _ fun a => ?_
    simp only [Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeq : (fun i => (d i).1) = a.1 := (mem_filter.mp hd).2
    rw [← hdeq]
    ring
  have hsr₂ : sliceRank T₂ ≤ lowSet.card := by
    refine sliceRank_le_of_sliceRank ⟨fun j x y z =>
        (∏ i, (y i) ^ ((e j).1 i).val) *
          ∑ d ∈ D₂.filter (fun d => (fun i => (d i).2.1) = (e j).1),
            coeff d * (∏ i, (x i) ^ (d i).1.val) * (∏ i, (z i) ^ (d i).2.2.val),
      fun j => Or.inr (Or.inl ⟨_, _, rfl⟩), ?_⟩
    funext x y z
    simp only [T₂, Finset.sum_apply, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : Deg => fun i => (d i).2.1)
      (t := lowSet) (fun d hd => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hd).2.2⟩)]
    rw [← Finset.sum_coe_sort lowSet]
    refine Fintype.sum_equiv e.symm _ _ fun a => ?_
    simp only [Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeq : (fun i => (d i).2.1) = a.1 := (mem_filter.mp hd).2
    rw [← hdeq]
    ring
  have hsr₃ : sliceRank T₃ ≤ lowSet.card := by
    refine sliceRank_le_of_sliceRank ⟨fun j x y z =>
        (∏ i, (z i) ^ ((e j).1 i).val) *
          ∑ d ∈ D₃.filter (fun d => (fun i => (d i).2.2) = (e j).1),
            coeff d * (∏ i, (x i) ^ (d i).1.val) * (∏ i, (y i) ^ (d i).2.1.val),
      fun j => Or.inr (Or.inr ⟨_, _, rfl⟩), ?_⟩
    funext x y z
    simp only [T₃, Finset.sum_apply, Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : Deg => fun i => (d i).2.2)
      (t := lowSet) (fun d hd => mem_filter.mpr ⟨mem_univ _, hD3_low d hd⟩)]
    rw [← Finset.sum_coe_sort lowSet]
    refine Fintype.sum_equiv e.symm _ _ fun a => ?_
    simp only [Equiv.apply_symm_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdeq : (fun i => (d i).2.2) = a.1 := (mem_filter.mp hd).2
    rw [← hdeq]
    ring
  change sliceRank T ≤ 3 * lowSet.card
  rw [hT_split]
  have h1 := sliceRank_add_le T₁ (T₂ + T₃)
  have h2 := sliceRank_add_le T₂ T₃
  omega

/-- Exponential-moment upper bound on the number of `a : Fin N → Fin 3` with `∑ a_i ≤ 2N/3`:
`|{a | ∑ a_i ≤ 2N/3}| ≤ ((343 / 16)^(1/3))^N`. -/
theorem card_lowDeg_zmod3_le (N : ℕ) :
    ((Finset.univ.filter fun a : Fin N → Fin 3 => ∑ i, (a i).val ≤ 2 * N / 3).card : ℝ) ≤
      ((343 / 16 : ℝ) ^ (1 / 3 : ℝ)) ^ N := by
  let S := Finset.univ.filter fun a : Fin N → Fin 3 => ∑ i, (a i).val ≤ 2 * N / 3
  have hbound : (S.card : ℝ) * ((1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3)) ≤ (7 / 4 : ℝ) ^ N := by
    have hsum : ∑ a : Fin N → Fin 3, ∏ i : Fin N, (1 / 2 : ℝ) ^ (a i).val = (7 / 4 : ℝ) ^ N := by
      rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Fin 3) => (1 / 2 : ℝ) ^ x.val)]
      have h1 : (∑ x : Fin 3, (1 / 2 : ℝ) ^ x.val) = 7 / 4 := by
        rw [Fin.sum_univ_three]; norm_num
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, h1]
    rw [← hsum]
    calc (S.card : ℝ) * ((1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3))
        = ∑ _a ∈ S, (1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3) := by simp [nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, ∏ i : Fin N, (1 / 2 : ℝ) ^ (a i).val := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [Finset.prod_pow_eq_pow_sum]
          have hle : ((∑ i : Fin N, (a i).val : ℕ) : ℝ) ≤ (2 : ℝ) * N / 3 := by
            have hnat : 3 * ∑ i : Fin N, (a i).val ≤ 2 * N := by
              have := (mem_filter.mp ha).2; omega
            have hR : 3 * ((∑ i : Fin N, (a i).val : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast hnat
            linarith
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hle
      _ ≤ ∑ a : Fin N → Fin 3, ∏ i : Fin N, (1 / 2 : ℝ) ^ (a i).val :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hdiv : (S.card : ℝ) ≤ (7 / 4 : ℝ) ^ N / (1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3) :=
    (le_div_iff₀ hpos).mpr hbound
  refine hdiv.trans_eq ?_
  have hbase : ((343 / 16 : ℝ) ^ (1 / 3 : ℝ)) ^ N =
      (7 / 4 : ℝ) ^ N / (1 / 2 : ℝ) ^ ((2 : ℝ) * N / 3) := by
    rw [eq_div_iff hpos.ne', ← Real.rpow_natCast ((343 / 16 : ℝ) ^ (1 / 3 : ℝ)) N,
      ← Real.rpow_mul (by norm_num),
      show (1 / 3 : ℝ) * N = (N : ℝ) / 3 by ring,
      show (2 : ℝ) * N / 3 = (2 : ℝ) * ((N : ℝ) / 3) by ring,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) ^ (2 : ℝ) = 1 / 4 by norm_num,
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 343 / 16) (by norm_num : (0 : ℝ) ≤ 1 / 4),
      show (343 / 16 : ℝ) * (1 / 4 : ℝ) = (7 / 4 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast (7 / 4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
    push_cast
    rw [show (3 : ℝ) * ((N : ℝ) / 3) = (N : ℝ) by ring, Real.rpow_natCast]
  exact hbase.symm

/-- **Quantitative Cap-Set / Zeroing-Out Subrank Bound for `𝔽₃^N` (`math.tex:452-456`)**:
`Q_zo(T_{𝔽₃^N}) ≤ 3 · ((343 / 16)^(1/3))^N`, with `(343 / 16)^(1/3) < 3`. -/
theorem zeroOutSubrank_evalNOF_zmod3_le (N : ℕ) :
    (zeroOutSubrank (evalNOF (Fin N → ZMod 3)) : ℝ) ≤
      3 * ((343 / 16 : ℝ) ^ (1 / 3 : ℝ)) ^ N := by
  have h1 : (zeroOutSubrank (evalNOF (Fin N → ZMod 3)) : ℝ) ≤
      sliceRank (Tensor.indicatorThreeTensor (ZMod 3)
        (evalNOF (Fin N → ZMod 3) :
          Set ((Fin N → ZMod 3) × (Fin N → ZMod 3) × (Fin N → ZMod 3)))) := by
    exact_mod_cast @zeroOutSubrank_le_sliceRank (ZMod 3) (@ZMod.instField 3 ⟨Nat.prime_three⟩)
      _ _ _ _ (evalNOF (Fin N → ZMod 3))
  have h2 : (sliceRank (Tensor.indicatorThreeTensor (ZMod 3)
      (evalNOF (Fin N → ZMod 3) :
        Set ((Fin N → ZMod 3) × (Fin N → ZMod 3) × (Fin N → ZMod 3)))) : ℝ) ≤
      3 * ((Finset.univ.filter fun a : Fin N → Fin 3 => ∑ i, (a i).val ≤ 2 * N / 3).card : ℝ) := by
    exact_mod_cast sliceRank_evalNOF_zmod3_le_card N
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (card_lowDeg_zmod3_le N) (by norm_num))

end CapSet

/-! ### Group Promise Problems (`fct:group-promise-hard`, Corollary, Fact, `math.tex:439-475`) -/

section GroupPromiseProblems

/-- **Fact (`fct:group-promise-hard`, `math.tex:439-449`)**:
If a promise tensor `P` over `α × α × α` has non-maximal asymptotic zeroing-out subrank, i.e.,
`Q_zo(P^{⊗ N}) ≤ C · c^N` eventually for some `0 < c < |α|`, then for every permutation problem
`T = (I, P)` over `α`, `CC(T^{⊗ N}) ≥ Ω(N)`. -/
theorem commComplexity_kroneckerPow_linear_of_submaximal_subrank {α : Type*} [Fintype α]
    {T : PromiseProblem α α α} (hperm : IsPermutationProblem T)
    {c C : ℝ} (hcpos : 0 < c) (hclt : c < Fintype.card α) (hCpos : 0 < C)
    (hsub : ∀ᶠ N : ℕ in atTop,
      (zeroOutSubrank ((T.kroneckerPow N).promise) : ℝ) ≤ C * c ^ N) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ N : ℕ in atTop, δ * (N : ℝ) ≤ (commComplexity (T.kroneckerPow N) : ℝ) := by
  have hαpos : (0 : ℝ) < Fintype.card α := lt_trans hcpos hclt
  have hlog_pos : 0 < Real.logb 2 ((Fintype.card α : ℝ) / c) :=
    Real.logb_pos (by norm_num) ((one_lt_div hcpos).mpr hclt)
  refine ⟨Real.logb 2 ((Fintype.card α : ℝ) / c) / 2, by linarith, ?_⟩
  have hlarge : ∀ᶠ N : ℕ in atTop,
      Real.logb 2 C ≤ (Real.logb 2 ((Fintype.card α : ℝ) / c) / 2) * N := by
    have hlim : Tendsto (fun N : ℕ => (Real.logb 2 ((Fintype.card α : ℝ) / c) / 2) * (N : ℝ))
        atTop atTop := Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
    exact hlim.eventually (eventually_ge_atTop (Real.logb 2 C))
  filter_upwards [hsub, hlarge, eventually_ge_atTop 1] with N hsubN hlargeN hN1
  -- `T.kroneckerPow N` is an injection problem of size `|α|^N`.
  have hinjN : IsInjectionProblem (T.kroneckerPow N) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ hEq
      rw [PromiseProblem.kroneckerPow_accept, PromiseProblem.mem_kroneckerPowFinset] at h₁ h₂
      refine Prod.ext hEq (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · have := hperm.1.1 _ (h₁ i) _ (h₂ i) (congrFun hEq i)
        exact congrArg (fun t => t.2.1) this
      · have := hperm.1.1 _ (h₁ i) _ (h₂ i) (congrFun hEq i)
        exact congrArg (fun t => t.2.2) this
    · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ hEq
      rw [PromiseProblem.kroneckerPow_accept, PromiseProblem.mem_kroneckerPowFinset] at h₁ h₂
      refine Prod.ext (funext fun i => ?_) (Prod.ext hEq (funext fun i => ?_))
      · have := hperm.1.2.1 _ (h₁ i) _ (h₂ i) (congrFun hEq i)
        exact congrArg Prod.fst this
      · have := hperm.1.2.1 _ (h₁ i) _ (h₂ i) (congrFun hEq i)
        exact congrArg (fun t => t.2.2) this
    · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ hEq
      rw [PromiseProblem.kroneckerPow_accept, PromiseProblem.mem_kroneckerPowFinset] at h₁ h₂
      refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) hEq)
      · have := hperm.1.2.2 _ (h₁ i) _ (h₂ i) (congrFun hEq i)
        exact congrArg Prod.fst this
      · have := hperm.1.2.2 _ (h₁ i) _ (h₂ i) (congrFun hEq i)
        exact congrArg (fun t => t.2.1) this
  have hcardN : (T.kroneckerPow N).accept.card = Fintype.card α ^ N := by
    rw [PromiseProblem.kroneckerPow_accept, PromiseProblem.card_kroneckerPowFinset, hperm.2]
  have hchi : chromaticNum (T.kroneckerPow N) ≤ 2 ^ commComplexity (T.kroneckerPow N) :=
    chromaticNum_le_two_pow_commComplexity hinjN
  have hpig : Fintype.card α ^ N ≤
      2 ^ commComplexity (T.kroneckerPow N) * zeroOutSubrank (T.kroneckerPow N).promise := by
    calc Fintype.card α ^ N = (T.kroneckerPow N).accept.card := hcardN.symm
      _ ≤ chromaticNum (T.kroneckerPow N) * indepNum (T.kroneckerPow N) :=
          card_accept_le_chromaticNum_mul_indepNum _
      _ ≤ 2 ^ commComplexity (T.kroneckerPow N) * zeroOutSubrank (T.kroneckerPow N).promise :=
          Nat.mul_le_mul hchi (indepNum_le_zeroOutSubrank _)
  have hreal : (Fintype.card α : ℝ) ^ N ≤
      (2 : ℝ) ^ commComplexity (T.kroneckerPow N) * (C * c ^ N) := by
    calc (Fintype.card α : ℝ) ^ N
        ≤ (2 : ℝ) ^ commComplexity (T.kroneckerPow N) *
            zeroOutSubrank (T.kroneckerPow N).promise := by exact_mod_cast hpig
      _ ≤ (2 : ℝ) ^ commComplexity (T.kroneckerPow N) * (C * c ^ N) :=
          mul_le_mul_of_nonneg_left hsubN (by positivity)
  have hratio : ((Fintype.card α : ℝ) / c) ^ N / C ≤
      (2 : ℝ) ^ commComplexity (T.kroneckerPow N) := by
    rw [div_pow, div_div, div_le_iff₀ (by positivity)]
    linarith
  have hlog2 : Real.logb 2 (((Fintype.card α : ℝ) / c) ^ N / C) ≤
      commComplexity (T.kroneckerPow N) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hratio
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
  rw [Real.logb_div (by positivity) hCpos.ne', Real.logb_pow] at hlog2
  linarith

/-- The group equality promise problem `Eq_G` (`math.tex:457-469`): players receive `(x, y, z)`
with the promise `x + y + z = 0` in `G` and accept iff `x = y`. -/
def eqGroupProblem (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    PromiseProblem G G G where
  accept := Finset.univ.image fun x : G => (x, x, -(x + x))
  promise := evalNOF G
  accept_subset := by
    intro t ht
    rw [mem_image] at ht
    obtain ⟨x, -, rfl⟩ := ht
    simp [mem_evalNOF]

@[simp] theorem mem_eqGroupProblem_accept {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {x y z : G} :
    (x, y, z) ∈ (eqGroupProblem G).accept ↔ x = y ∧ z = -(x + x) := by
  simp only [eqGroupProblem, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨w, rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨x, rfl, rfl, rfl⟩

@[simp] theorem eqGroupProblem_promise (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (eqGroupProblem G).promise = evalNOF G := by rfl

/-- **Corollary (`math.tex:457-459`)**: The promise problem `Eq_{𝔽₃^N}` (decide `x = y` given
`x + y + z = 0` in `𝔽₃^N`) requires `Ω(N)` deterministic communication. -/
theorem commComplexity_eqGroup_zmod3_linear :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ N : ℕ in atTop, δ * (N : ℝ) ≤ (commComplexity (eqGroupProblem (Fin N → ZMod 3)) : ℝ) := by
  have hperm : IsPermutationProblem (eqGroupProblem (ZMod 3)) := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ hEq
      rw [mem_eqGroupProblem_accept] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
      subst hEq; rfl
    · rintro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ hEq
      rw [mem_eqGroupProblem_accept] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
      subst hEq; rfl
    · rintro ⟨x₁, y₁, z₁⟩ h₁ ⟨x₂, y₂, z₂⟩ h₂ hEq
      rw [mem_eqGroupProblem_accept] at h₁ h₂
      rcases h₁ with ⟨rfl, rfl⟩; rcases h₂ with ⟨rfl, rfl⟩
      have hneg : -(x₁ + x₁) = -(x₂ + x₂) := hEq
      have hneg_self : ∀ x : ZMod 3, -(x + x) = x := by decide
      have hx : x₁ = x₂ := by rw [hneg_self, hneg_self] at hneg; exact hneg
      subst hx; rfl
    · have hinj : Function.Injective (fun x : ZMod 3 => (x, x, -(x + x))) :=
        fun _ _ h => (Prod.mk.injEq .. ▸ h).1
      rw [eqGroupProblem, Finset.card_image_of_injective _ hinj, card_univ]
  have heq_pow : ∀ N : ℕ,
      (eqGroupProblem (ZMod 3)).kroneckerPow N = eqGroupProblem (Fin N → ZMod 3) := by
    intro N
    ext ⟨x, y, z⟩
    · simp only [PromiseProblem.kroneckerPow_accept, PromiseProblem.mem_kroneckerPowFinset,
        mem_eqGroupProblem_accept, funext_iff, Pi.neg_apply, Pi.add_apply, forall_and]
    · simp only [PromiseProblem.kroneckerPow_promise, PromiseProblem.mem_kroneckerPowFinset,
        eqGroupProblem_promise, mem_evalNOF, funext_iff, Pi.add_apply, Pi.zero_apply]
  have hclt : (343 / 16 : ℝ) ^ (1 / 3 : ℝ) < Fintype.card (ZMod 3) := by
    rw [ZMod.card, Nat.cast_ofNat]
    have hlt : (343 / 16 : ℝ) < 3 ^ (3 : ℕ) := by norm_num
    have h1 := Real.rpow_lt_rpow (by norm_num) hlt (by norm_num : (0 : ℝ) < 1 / 3)
    have h2 : ((3 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  obtain ⟨δ, hδ, hev⟩ := commComplexity_kroneckerPow_linear_of_submaximal_subrank hperm
    (c := (343 / 16 : ℝ) ^ (1 / 3 : ℝ)) (C := 3) (by positivity) hclt (by norm_num)
    (Eventually.of_forall fun N => by
      rw [heq_pow N, eqGroupProblem_promise]
      exact zeroOutSubrank_evalNOF_zmod3_le N)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with N hN
  rwa [heq_pow N] at hN

/-- **Fact (`math.tex:465-474`)**: For any finite abelian group `G` (`|G| ≥ 2`) and any 3-AP-free
subset `S ⊆ G` of size `|S| ≥ |G|^(1 - δ)` (`δ ≥ 0`),
`CC(Eq_G) ≤ ⌈log₂ (|G|^δ · log₂ |G|)⌉` (and hence `≤ δ log₂ |G| + log₂ (log₂ |G|) + 1`). -/
theorem commComplexity_eqGroup_le_of_threeAPFree {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hG : 2 ≤ Fintype.card G) {S : Finset G} (hS : ThreeAPFree (S : Set G))
    {δ : ℝ} (hδ : 0 ≤ δ) (hcard : (Fintype.card G : ℝ) ^ (1 - δ) ≤ S.card) :
    (commComplexity (eqGroupProblem G) : ℝ) ≤
      δ * Real.logb 2 (Fintype.card G) + Real.logb 2 (Real.logb 2 (Fintype.card G)) + 1 := by
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 0 < Fintype.card G)
  have hGgt1 : (1 : ℝ) < Fintype.card G := by exact_mod_cast (by omega : 1 < Fintype.card G)
  have hlogG_ge1 : 1 ≤ Real.logb 2 (Fintype.card G) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hGpos, Real.rpow_one]
    exact_mod_cast hG
  have hSpos : (0 : ℝ) < S.card :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hGpos _) hcard
  -- Step 1: `S' = {(x, x, -2x) | x ∈ S}` is an independent set of size `|S|`.
  let emb : G ↪ G × G × G := ⟨fun x => (x, x, -(x + x)), fun _ _ h => (Prod.mk.injEq .. ▸ h).1⟩
  let S' : Finset (G × G × G) := S.map emb
  have hS'ind : IsIndependentSet (eqGroupProblem G) S' := by
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t ht
      rw [Finset.mem_map] at ht
      obtain ⟨x, -, rfl⟩ := ht
      simp [emb]
    · intro u hu v hv h1
      rw [Finset.mem_map] at hu hv
      obtain ⟨x, -, rfl⟩ := hu; obtain ⟨y, -, rfl⟩ := hv
      have hxy : x = y := h1
      rw [hxy]
    · intro u hu v hv h2
      rw [Finset.mem_map] at hu hv
      obtain ⟨x, -, rfl⟩ := hu; obtain ⟨y, -, rfl⟩ := hv
      have hxy : x = y := h2
      rw [hxy]
    · intro u hu v hv h3
      rw [Finset.mem_map] at hu hv
      obtain ⟨x, hxS, rfl⟩ := hu; obtain ⟨y, hyS, rfl⟩ := hv
      have h2eq : x + x = y + y := neg_inj.mp h3
      have hxy : x = y := hS hxS hyS hxS h2eq
      rw [hxy]
    · rintro ⟨x, y, z⟩ htP ⟨u, hu, hu1⟩ ⟨v, hv, hv2⟩ ⟨w, hw, hw3⟩
      rw [eqGroupProblem_promise, mem_evalNOF] at htP
      rw [Finset.mem_map] at hu hv hw
      obtain ⟨a, haS, rfl⟩ := hu; obtain ⟨b, hbS, rfl⟩ := hv; obtain ⟨c, hcS, rfl⟩ := hw
      change a = x at hu1; change b = y at hv2; change -(c + c) = z at hw3
      subst hu1; subst hv2; subst hw3
      have hap : a + b = c + c := by
        have h0 : a + b + -(c + c) = 0 := htP
        exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)
      have hac : a = c := hS haS hcS hbS hap
      have hbc : b = c := by
        rw [hac] at hap
        exact add_left_cancel hap
      rw [hac, hbc]
      exact Finset.mem_map.mpr ⟨c, hcS, rfl⟩
  have hα_ge : (S.card : ℝ) ≤ indepNum (eqGroupProblem G) := by
    exact_mod_cast (show S.card ≤ indepNum (eqGroupProblem G) by
      simpa [S'] using card_le_indepNum hS'ind)
  -- Step 2: `eqGroupProblem G` is automorphism-transitive.
  have htrans : ∀ a ∈ (eqGroupProblem G).accept, ∀ b ∈ (eqGroupProblem G).accept,
      ∃ σ : TensorAut (eqGroupProblem G), σ.act a = b := by
    rintro ⟨x₁, y₁, z₁⟩ ha ⟨x₂, y₂, z₂⟩ hb
    rw [mem_eqGroupProblem_accept] at ha hb
    rcases ha with ⟨rfl, rfl⟩; rcases hb with ⟨rfl, rfl⟩
    let d := x₂ - x₁
    refine ⟨{
      σ₁ := Equiv.addRight d
      σ₂ := Equiv.addRight d
      σ₃ := Equiv.addRight (-(d + d))
      map_accept := fun ⟨u, v, w⟩ => by
        simp only [mem_eqGroupProblem_accept, Equiv.coe_addRight, add_left_inj]
        constructor <;> rintro ⟨rfl, hw⟩ <;> refine ⟨rfl, ?_⟩
        · have : w = -(u + d + (u + d)) - -(d + d) := eq_sub_of_add_eq hw
          rw [this]; abel
        · rw [hw]; abel
      map_promise := fun ⟨u, v, w⟩ => by
        simp only [eqGroupProblem_promise, mem_evalNOF, Equiv.coe_addRight]
        have hsum : u + d + (v + d) + (w + -(d + d)) = u + v + w := by abel
        rw [hsum]
    }, ?_⟩
    simp only [TensorAut.act_mk, Equiv.coe_addRight, d, Prod.mk.injEq]
    refine ⟨by abel, by abel, by abel⟩
  have hacc_card : (eqGroupProblem G).accept.card = Fintype.card G := by
    have hinj : Function.Injective (fun x : G => (x, x, -(x + x))) :=
      fun _ _ h => (Prod.mk.injEq .. ▸ h).1
    rw [eqGroupProblem, Finset.card_image_of_injective _ hinj, card_univ]
  have hchi : (chromaticNum (eqGroupProblem G) : ℝ) ≤
      (Fintype.card G : ℝ) ^ δ * Real.logb 2 (Fintype.card G) := by
    have hsym := chromaticNum_le_logb_of_transitive (hacc_card.symm ▸ hG) htrans
    rw [hacc_card] at hsym
    have hαpos : (0 : ℝ) < indepNum (eqGroupProblem G) := lt_of_lt_of_le hSpos hα_ge
    have hdiv : (Fintype.card G : ℝ) / indepNum (eqGroupProblem G) ≤
        (Fintype.card G : ℝ) ^ δ := by
      calc (Fintype.card G : ℝ) / indepNum (eqGroupProblem G)
          ≤ (Fintype.card G : ℝ) / (Fintype.card G : ℝ) ^ (1 - δ) :=
            div_le_div_of_nonneg_left hGpos.le (Real.rpow_pos_of_pos hGpos _)
              (hcard.trans hα_ge)
        _ = (Fintype.card G : ℝ) ^ δ := by
            rw [Real.rpow_sub hGpos, Real.rpow_one, div_div_eq_mul_div,
              mul_div_cancel_left₀ _ hGpos.ne']
    exact hsym.trans (mul_le_mul_of_nonneg_right hdiv (by linarith))
  -- Step 3: `π₁` is injective on `(eqGroupProblem G).accept`, so `CC ≤ ⌈log₂ χ⌉`.
  have hinj₁ : ∀ x ∈ (eqGroupProblem G).accept, ∀ y ∈ (eqGroupProblem G).accept,
      x.1 = y.1 → x = y := by
    rintro ⟨x₁, y₁, z₁⟩ hx ⟨x₂, y₂, z₂⟩ hy hEq
    rw [mem_eqGroupProblem_accept] at hx hy
    rcases hx with ⟨rfl, rfl⟩; rcases hy with ⟨rfl, rfl⟩
    change x₁ = x₂ at hEq; subst hEq; rfl
  have hcc : commComplexity (eqGroupProblem G) ≤ Nat.clog 2 (chromaticNum (eqGroupProblem G)) :=
    commComplexity_le_clog_chromaticNum hinj₁
  have hBpos : 0 < (Fintype.card G : ℝ) ^ δ * Real.logb 2 (Fintype.card G) := by positivity
  have hlogB_nonneg : 0 ≤ Real.logb 2 ((Fintype.card G : ℝ) ^ δ * Real.logb 2 (Fintype.card G)) :=
    Real.logb_nonneg (by norm_num)
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hGgt1.le hδ) hlogG_ge1)
  have hclog_le : Nat.clog 2 (chromaticNum (eqGroupProblem G)) ≤
      Nat.ceil (Real.logb 2 ((Fintype.card G : ℝ) ^ δ * Real.logb 2 (Fintype.card G))) := by
    rw [Nat.clog_le_iff_le_pow Nat.one_lt_two]
    have hpow : (chromaticNum (eqGroupProblem G) : ℝ) ≤
        (2 : ℝ) ^ (Nat.ceil (Real.logb 2 ((Fintype.card G : ℝ) ^ δ *
          Real.logb 2 (Fintype.card G))) : ℕ) := by
      calc (chromaticNum (eqGroupProblem G) : ℝ)
          ≤ (Fintype.card G : ℝ) ^ δ * Real.logb 2 (Fintype.card G) := hchi
        _ = (2 : ℝ) ^ Real.logb 2 ((Fintype.card G : ℝ) ^ δ * Real.logb 2 (Fintype.card G)) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hBpos).symm
        _ ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 ((Fintype.card G : ℝ) ^ δ *
              Real.logb 2 (Fintype.card G))) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = _ := Real.rpow_natCast _ _
    exact_mod_cast hpow
  have hceil_lt := Nat.ceil_lt_add_one hlogB_nonneg
  have hlog_eq : Real.logb 2 ((Fintype.card G : ℝ) ^ δ * Real.logb 2 (Fintype.card G)) =
      δ * Real.logb 2 (Fintype.card G) + Real.logb 2 (Real.logb 2 (Fintype.card G)) := by
    rw [Real.logb_mul (Real.rpow_pos_of_pos hGpos _).ne' (by linarith),
      Real.logb_rpow_eq_mul_logb_of_pos hGpos]
  calc (commComplexity (eqGroupProblem G) : ℝ)
      ≤ (Nat.clog 2 (chromaticNum (eqGroupProblem G)) : ℝ) := by exact_mod_cast hcc
    _ ≤ (Nat.ceil (Real.logb 2 ((Fintype.card G : ℝ) ^ δ *
          Real.logb 2 (Fintype.card G))) : ℝ) := by exact_mod_cast hclog_le
    _ ≤ Real.logb 2 ((Fintype.card G : ℝ) ^ δ * Real.logb 2 (Fintype.card G)) + 1 := hceil_lt.le
    _ = δ * Real.logb 2 (Fintype.card G) + Real.logb 2 (Real.logb 2 (Fintype.card G)) + 1 := by
        rw [hlog_eq]

end GroupPromiseProblems

end Papers.arxiv_2302_11476
