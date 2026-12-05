module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueliang Li, Yuan Si, "Rainbow and
   Gallai-Rado numbers involving binary function equations", arXiv:2311.11005,
   https://arxiv.org/abs/2311.11005. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.PNat.Basic

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Positive Integer Intervals, Exact Colorings, and Equation Solution Predicates

This module sets up the core combinatorial primitives from the introduction of Xueliang Li and
Yuan Si, *Rainbow and Gallai--Rado numbers involving binary function equations*
(`arXiv:2311.11005`, `main.tex`, Section 1): positive integer
intervals `[n] = {1, ..., n}`, exact (surjective) coloring refinements, and monochromatic and
rainbow solution predicates for equations over `ℕ+`.

## Main declarations

- `Papers.arxiv_2311_11005.IccOne`, `iccOneEquivFin`, `iccOneCastLE`,
  `exists_exact_coloring_of_le`, `exists_refine_exact_coloring`,
  `exists_refine_exact_coloring_pnat`: positive integer intervals `[n]` and exact colorings.
- `Papers.arxiv_2311_11005.HasMonoSol`, `HasRainbowSol`, `HasMonoSolInf`, `HasRainbowSolInf`:
  monochromatic and rainbow solution predicates on `[n]` and `ℕ+`.
- `Papers.arxiv_2311_11005.binFunEq`, `linearBinFun`, `linearBinEq`, `shiftFun`, `shiftEq`,
  `powerBinFun`, `powerBinEq`, `linearSumEq`, `linearSumDistinctEq`, `schurEq`, `homLinearEq`:
  canonical equation families studied in the paper.

## Source correspondence

Corresponds to the setup in Section 1 of `main.tex` (`lines 63–65`,
`72`, `82`, `365`, `423`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2311_11005

/-! ### 1. Positive integer intervals `[n]` and exact coloring refinements -/

section IntervalsAndRefinement

/-- The positive integer interval `[n] = {1, 2, ..., n}` realized as a positive integer `val : ℕ+`
satisfying `(val : ℕ) ≤ n`. -/
@[ext]
structure IccOne (n : ℕ) : Type where
  /-- The underlying positive integer. -/
  val : ℕ+
  /-- Upper bound `(val : ℕ) ≤ n`. -/
  le : (val : ℕ) ≤ n
  deriving DecidableEq

/-- Order-preserving bijection between `IccOne n` and `Fin n`. -/
def iccOneEquivFin (n : ℕ) : IccOne n ≃ Fin n where
  toFun x := ⟨(x.val : ℕ) - 1, by have := x.val.pos; have := x.le; omega⟩
  invFun i := ⟨⟨i.1 + 1, Nat.succ_pos i.1⟩, by change i.1 + 1 ≤ n; omega⟩
  left_inv x := IccOne.ext (PNat.eq (by
    have hpos : 0 < (x.val : ℕ) := x.val.pos
    change (x.val : ℕ) - 1 + 1 = (x.val : ℕ)
    omega))
  right_inv i := Fin.ext (by simp)

@[simp, grind =] theorem iccOneEquivFin_apply (n : ℕ) (x : IccOne n) :
    (iccOneEquivFin n x : ℕ) = (x.val : ℕ) - 1 := by rfl

@[simp, grind =] theorem iccOneEquivFin_symm_apply (n : ℕ) (i : Fin n) :
    (((iccOneEquivFin n).symm i).val : ℕ) = i.1 + 1 := by rfl

/-- Finite type instance on `IccOne n`. -/
instance instFintypeIccOne (n : ℕ) : Fintype (IccOne n) := by
  exact Fintype.ofEquiv (Fin n) (iccOneEquivFin n).symm

/-- Cardinality of `IccOne n` equals `n`. -/
@[simp] theorem card_iccOne (n : ℕ) : Fintype.card (IccOne n) = n := by
  rw [Fintype.card_congr (iccOneEquivFin n), Fintype.card_fin]

/-- Upward inclusion of `IccOne m` into `IccOne n` for `m ≤ n`. -/
def iccOneCastLE {m n : ℕ} (hmn : m ≤ n) (x : IccOne m) : IccOne n :=
  ⟨x.val, le_trans x.le hmn⟩

@[simp, grind =] theorem val_iccOneCastLE {m n : ℕ} (hmn : m ≤ n) (x : IccOne m) :
    (iccOneCastLE hmn x).val = x.val := by rfl

/-- Injective map from `IccOne m` into `IccOne n` for `m ≤ n`. -/
theorem iccOneCastLE_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (iccOneCastLE hmn) := fun x y h ↦ by
  have hv : (iccOneCastLE hmn x).val = (iccOneCastLE hmn y).val := congrArg IccOne.val h
  rw [val_iccOneCastLE, val_iccOneCastLE] at hv
  exact IccOne.ext hv

/-- Every exact `k`-coloring `IccOne n → Fin k` forces `k ≤ n`. -/
theorem le_of_surjective_iccOne {n k : ℕ} {χ : IccOne n → Fin k} (hχ : Function.Surjective χ) :
    k ≤ n := by
  simpa using Fintype.card_le_of_surjective χ hχ

/-- Whenever `1 ≤ k ≤ n`, there exists an exact `k`-coloring of `IccOne n`. -/
theorem exists_exact_coloring_of_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ χ : IccOne n → Fin k, Function.Surjective χ := by
  refine ⟨fun x ↦ ⟨min ((x.val : ℕ) - 1) (k - 1), by omega⟩, fun c ↦ ?_⟩
  refine ⟨⟨⟨c.1 + 1, Nat.succ_pos c.1⟩, by change c.1 + 1 ≤ n; omega⟩, Fin.ext ?_⟩
  have hc : c.1 < k := c.2
  change min (c.1 + 1 - 1) (k - 1) = c.1
  omega

/-- Whenever `1 ≤ r ≤ k`, there exists a surjection `Fin k → Fin r`. -/
theorem exists_surj_fin_of_le {k r : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    ∃ g : Fin k → Fin r, Function.Surjective g := by
  refine ⟨fun c ↦ ⟨min c.1 (r - 1), by omega⟩, fun c ↦ ?_⟩
  refine ⟨⟨c.1, lt_of_lt_of_le c.2 hrk⟩, Fin.ext ?_⟩
  have hc : c.1 < r := c.2
  simp only
  omega

private lemma exists_pair_eq_of_card_lt {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hcard : (Finset.univ.image f).card < Fintype.card α) :
    ∃ x y : α, x ≠ y ∧ f x = f y := by
  by_contra hno
  push Not at hno
  have hinj : Function.Injective f := fun x y hxy ↦ by
    by_contra hne
    exact hno x y hne hxy
  have heq : (Finset.univ.image f).card = Fintype.card α := by
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ]
  omega

/-- Any `k`-coloring `χ : IccOne n → Fin k` with `k ≤ n` can be refined to an exact `k`-coloring
`χ' : IccOne n → Fin k` whose monochromatic pairs are either equal or already monochromatic under
`χ`. -/
theorem exists_refine_exact_coloring {n k : ℕ} (hkn : k ≤ n) (χ : IccOne n → Fin k) :
    ∃ χ' : IccOne n → Fin k, Function.Surjective χ' ∧
      ∀ x y : IccOne n, χ' x = χ' y → x = y ∨ χ x = χ y := by
  classical
  have hstep : ∀ (m : ℕ) (ψ : IccOne n → Fin k),
      k - (Finset.univ.image ψ).card ≤ m →
      (∀ x y : IccOne n, ψ x = ψ y → x = y ∨ χ x = χ y) →
      ∃ χ' : IccOne n → Fin k, Function.Surjective χ' ∧
        ∀ x y : IccOne n, χ' x = χ' y → x = y ∨ χ x = χ y := by
    intro m
    induction m with
    | zero =>
      intro ψ hm hrel
      refine ⟨ψ, ?_, hrel⟩
      have himg : (Finset.univ.image ψ).card = k := by
        have hle : (Finset.univ.image ψ).card ≤ k := by
          simpa using Finset.card_le_univ (Finset.univ.image ψ)
        omega
      have huniv : Finset.univ.image ψ = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using himg)
      intro c
      have hc : c ∈ Finset.univ.image ψ := huniv ▸ Finset.mem_univ c
      obtain ⟨x, _, hxc⟩ := Finset.mem_image.mp hc
      exact ⟨x, hxc⟩
    | succ m ih =>
      intro ψ hm hrel
      by_cases hfull : (Finset.univ.image ψ).card = k
      · refine ⟨ψ, ?_, hrel⟩
        have huniv : Finset.univ.image ψ = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hfull)
        intro c
        have hc : c ∈ Finset.univ.image ψ := huniv ▸ Finset.mem_univ c
        obtain ⟨x, _, hxc⟩ := Finset.mem_image.mp hc
        exact ⟨x, hxc⟩
      · have hlt_k : (Finset.univ.image ψ).card < k := by
          have hle : (Finset.univ.image ψ).card ≤ k := by
            simpa using Finset.card_le_univ (Finset.univ.image ψ)
          omega
        have hne_univ : Finset.univ.image ψ ≠ Finset.univ := by
          intro heq
          have := congrArg Finset.card heq
          simp at this
          omega
        obtain ⟨c, hc_not⟩ : ∃ c : Fin k, c ∉ Finset.univ.image ψ := by
          by_contra hno
          push Not at hno
          apply hne_univ
          ext c
          simp [hno c]
        have hlt_card : (Finset.univ.image ψ).card < Fintype.card (IccOne n) := by
          rw [card_iccOne]
          exact lt_of_lt_of_le hlt_k hkn
        obtain ⟨x₀, y₀, hxy_ne, hxy_eq⟩ := exists_pair_eq_of_card_lt hlt_card
        let ψ' : IccOne n → Fin k := fun z ↦ if z = x₀ then c else ψ z
        have hsub : insert c (Finset.univ.image ψ) ⊆ Finset.univ.image ψ' := by
          intro d hd
          rcases Finset.mem_insert.mp hd with rfl | hd_img
          · exact Finset.mem_image.mpr ⟨x₀, Finset.mem_univ x₀, by simp [ψ']⟩
          · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hd_img
            by_cases hzx : z = x₀
            · have hyx : y₀ ≠ x₀ := hxy_ne.symm
              refine Finset.mem_image.mpr ⟨y₀, Finset.mem_univ y₀, ?_⟩
              simp [ψ', hyx, hzx, hxy_eq]
            · exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, by simp [ψ', hzx]⟩
        have hcard_gt : (Finset.univ.image ψ).card < (Finset.univ.image ψ').card := by
          have h1 : (Finset.univ.image ψ).card + 1 = (insert c (Finset.univ.image ψ)).card :=
            (Finset.card_insert_of_notMem hc_not).symm
          have h2 := Finset.card_le_card hsub
          omega
        have hrel' : ∀ x y : IccOne n, ψ' x = ψ' y → x = y ∨ χ x = χ y := by
          intro x y hxy
          by_cases hx : x = x₀ <;> by_cases hy : y = x₀
          · exact Or.inl (hx.trans hy.symm)
          · exfalso
            have hψy : ψ y = c := by simpa [ψ', hx, hy] using hxy.symm
            exact hc_not (hψy ▸ Finset.mem_image_of_mem ψ (Finset.mem_univ y))
          · exfalso
            have hψx : ψ x = c := by simpa [ψ', hx, hy] using hxy
            exact hc_not (hψx ▸ Finset.mem_image_of_mem ψ (Finset.mem_univ x))
          · exact hrel x y (by simpa [ψ', hx, hy] using hxy)
        exact ih ψ' (by omega) hrel'
  exact hstep k χ (Nat.sub_le k _) (fun _ _ hxy ↦ Or.inr hxy)

/-- Any `k`-coloring `χ : ℕ+ → Fin k` can be refined to an exact `k`-coloring `χ' : ℕ+ → Fin k`
whose monochromatic pairs are either equal or already monochromatic under `χ`. -/
theorem exists_refine_exact_coloring_pnat {k : ℕ} (χ : ℕ+ → Fin k) :
    ∃ χ' : ℕ+ → Fin k, Function.Surjective χ' ∧
      ∀ x y : ℕ+, χ' x = χ' y → x = y ∨ χ x = χ y := by
  classical
  let missingCount : (ℕ+ → Fin k) → ℕ :=
    fun ψ ↦ (Finset.univ.filter (fun c : Fin k ↦ ∀ x : ℕ+, ψ x ≠ c)).card
  have hstep : ∀ (m : ℕ) (ψ : ℕ+ → Fin k),
      missingCount ψ ≤ m →
      (∀ x y : ℕ+, ψ x = ψ y → x = y ∨ χ x = χ y) →
      ∃ χ' : ℕ+ → Fin k, Function.Surjective χ' ∧
        ∀ x y : ℕ+, χ' x = χ' y → x = y ∨ χ x = χ y := by
    intro m
    induction m with
    | zero =>
      intro ψ hm hrel
      refine ⟨ψ, fun c ↦ ?_, hrel⟩
      have hzero : missingCount ψ = 0 := Nat.eq_zero_of_le_zero hm
      have hnot_mem : c ∉ Finset.univ.filter (fun d : Fin k ↦ ∀ x : ℕ+, ψ x ≠ d) := by
        rw [Finset.card_eq_zero.mp hzero]
        exact Finset.notMem_empty c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot_mem
      push Not at hnot_mem
      exact hnot_mem
    | succ m ih =>
      intro ψ hm hrel
      by_cases hsurj : Function.Surjective ψ
      · exact ⟨ψ, hsurj, hrel⟩
      · obtain ⟨c, hc_not⟩ : ∃ c : Fin k, ∀ x : ℕ+, ψ x ≠ c := by
          simpa [Function.Surjective] using hsurj
        let f : Fin (k + 1) → ℕ+ := fun i ↦ ⟨i.1 + 1, Nat.succ_pos i.1⟩
        have hcard_lt : (Finset.univ.image (ψ ∘ f)).card < Fintype.card (Fin (k + 1)) := by
          have hle : (Finset.univ.image (ψ ∘ f)).card ≤ k := by
            simpa using Finset.card_le_univ (Finset.univ.image (ψ ∘ f))
          simp only [Fintype.card_fin]
          omega
        obtain ⟨i₀, j₀, hij_ne, hij_eq⟩ := exists_pair_eq_of_card_lt hcard_lt
        let x₀ : ℕ+ := f i₀
        let y₀ : ℕ+ := f j₀
        have hxy_ne : x₀ ≠ y₀ := fun h ↦ hij_ne <| Fin.ext <| by
          have := congrArg PNat.val h
          dsimp [x₀, y₀, f] at this
          omega
        let ψ' : ℕ+ → Fin k := fun z ↦ if z = x₀ then c else ψ z
        have hrel' : ∀ x y : ℕ+, ψ' x = ψ' y → x = y ∨ χ x = χ y := by
          intro x y hxy
          by_cases hx : x = x₀ <;> by_cases hy : y = x₀
          · exact Or.inl (hx.trans hy.symm)
          · exfalso
            have hψy : ψ y = c := by simpa [ψ', hx, hy] using hxy.symm
            exact hc_not y hψy
          · exfalso
            have hψx : ψ x = c := by simpa [ψ', hx, hy] using hxy
            exact hc_not x hψx
          · exact hrel x y (by simpa [ψ', hx, hy] using hxy)
        have hmiss_sub :
            Finset.univ.filter (fun d : Fin k ↦ ∀ x : ℕ+, ψ' x ≠ d) ⊆
              (Finset.univ.filter (fun d : Fin k ↦ ∀ x : ℕ+, ψ x ≠ d)).erase c := by
          intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
          refine Finset.mem_erase.mpr
            ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ d, fun x hx ↦ ?_⟩⟩
          · intro hdc
            apply hd x₀
            simp [ψ', hdc]
          · by_cases hxx₀ : x = x₀
            · subst hxx₀
              have hxy_val : ψ x₀ = ψ y₀ := hij_eq
              rw [hxy_val] at hx
              exact hd y₀ (by simpa [ψ', hxy_ne.symm] using hx)
            · exact hd x (by simpa [ψ', hxx₀] using hx)
        have hc_mem : c ∈ Finset.univ.filter (fun d : Fin k ↦ ∀ x : ℕ+, ψ x ≠ d) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_not⟩
        have hmiss_lt : missingCount ψ' < missingCount ψ := by
          dsimp only [missingCount]
          have hcard_le := Finset.card_le_card hmiss_sub
          have hcard_erase := Finset.card_erase_add_one hc_mem
          omega
        exact ih ψ' (by omega) hrel'
  exact hstep (missingCount χ) χ le_rfl (fun _ _ hxy ↦ Or.inr hxy)

end IntervalsAndRefinement

/-! ### 2. Equations, monochromatic/rainbow solutions, and standard equation families -/

section Equations

/-- A coloring `χ : IccOne n → κ` has a monochromatic solution of equation `E` in `IccOne n` if
there exists an assignment `x : Fin t → IccOne n` whose lifted `ℕ+`-tuple satisfies `E` and whose
entries all receive the same color under `χ`. -/
def HasMonoSol {t : ℕ} {κ : Type*} (n : ℕ) (E : (Fin t → ℕ+) → Prop)
    (χ : IccOne n → κ) : Prop :=
  ∃ x : Fin t → IccOne n, E (fun i ↦ (x i).val) ∧ ∃ c : κ, ∀ i : Fin t, χ (x i) = c

/-- Definitional unfolding of `HasMonoSol`. -/
theorem hasMonoSol_def {t : ℕ} {κ : Type*} (n : ℕ) (E : (Fin t → ℕ+) → Prop)
    (χ : IccOne n → κ) :
    HasMonoSol n E χ =
      (∃ x : Fin t → IccOne n, E (fun i ↦ (x i).val) ∧ ∃ c : κ, ∀ i : Fin t, χ (x i) = c) :=
  by rfl

@[simp, grind =] theorem hasMonoSol_iff {t : ℕ} {κ : Type*} {n : ℕ}
    {E : (Fin t → ℕ+) → Prop} {χ : IccOne n → κ} :
    HasMonoSol n E χ ↔
      ∃ x : Fin t → IccOne n, E (fun i ↦ (x i).val) ∧ ∃ c : κ, ∀ i : Fin t, χ (x i) = c :=
  by rfl

/-- A coloring `χ : IccOne n → κ` has a rainbow solution of equation `E` in `IccOne n` if there
exists an assignment `x : Fin t → IccOne n` whose lifted `ℕ+`-tuple satisfies `E` and whose
entries receive pairwise distinct colors under `χ`. -/
def HasRainbowSol {t : ℕ} {κ : Type*} (n : ℕ) (E : (Fin t → ℕ+) → Prop)
    (χ : IccOne n → κ) : Prop :=
  ∃ x : Fin t → IccOne n, E (fun i ↦ (x i).val) ∧ Function.Injective (fun i ↦ χ (x i))

/-- Definitional unfolding of `HasRainbowSol`. -/
theorem hasRainbowSol_def {t : ℕ} {κ : Type*} (n : ℕ) (E : (Fin t → ℕ+) → Prop)
    (χ : IccOne n → κ) :
    HasRainbowSol n E χ =
      (∃ x : Fin t → IccOne n,
        E (fun i ↦ (x i).val) ∧ Function.Injective (fun i ↦ χ (x i))) :=
  by rfl

@[simp, grind =] theorem hasRainbowSol_iff {t : ℕ} {κ : Type*} {n : ℕ}
    {E : (Fin t → ℕ+) → Prop} {χ : IccOne n → κ} :
    HasRainbowSol n E χ ↔
      ∃ x : Fin t → IccOne n, E (fun i ↦ (x i).val) ∧ Function.Injective (fun i ↦ χ (x i)) :=
  by rfl

/-- A coloring `χ : ℕ+ → κ` has a monochromatic solution of equation `E` in `ℕ+` if there exists
`x : Fin t → ℕ+` satisfying `E x` on which `χ ∘ x` is constant. -/
def HasMonoSolInf {t : ℕ} {κ : Type*} (E : (Fin t → ℕ+) → Prop) (χ : ℕ+ → κ) : Prop :=
  ∃ x : Fin t → ℕ+, E x ∧ ∃ c : κ, ∀ i : Fin t, χ (x i) = c

/-- Definitional unfolding of `HasMonoSolInf`. -/
theorem hasMonoSolInf_def {t : ℕ} {κ : Type*} (E : (Fin t → ℕ+) → Prop) (χ : ℕ+ → κ) :
    HasMonoSolInf E χ = (∃ x : Fin t → ℕ+, E x ∧ ∃ c : κ, ∀ i : Fin t, χ (x i) = c) := by rfl

@[simp, grind =] theorem hasMonoSolInf_iff {t : ℕ} {κ : Type*} {E : (Fin t → ℕ+) → Prop}
    {χ : ℕ+ → κ} :
    HasMonoSolInf E χ ↔ ∃ x : Fin t → ℕ+, E x ∧ ∃ c : κ, ∀ i : Fin t, χ (x i) = c := by rfl

/-- A coloring `χ : ℕ+ → κ` has a rainbow solution of equation `E` in `ℕ+` if there exists
`x : Fin t → ℕ+` satisfying `E x` on which `χ ∘ x` is injective. -/
def HasRainbowSolInf {t : ℕ} {κ : Type*} (E : (Fin t → ℕ+) → Prop) (χ : ℕ+ → κ) : Prop :=
  ∃ x : Fin t → ℕ+, E x ∧ Function.Injective (fun i ↦ χ (x i))

/-- Definitional unfolding of `HasRainbowSolInf`. -/
theorem hasRainbowSolInf_def {t : ℕ} {κ : Type*} (E : (Fin t → ℕ+) → Prop) (χ : ℕ+ → κ) :
    HasRainbowSolInf E χ = (∃ x : Fin t → ℕ+, E x ∧ Function.Injective (fun i ↦ χ (x i))) :=
  by rfl

@[simp, grind =] theorem hasRainbowSolInf_iff {t : ℕ} {κ : Type*} {E : (Fin t → ℕ+) → Prop}
    {χ : ℕ+ → κ} :
    HasRainbowSolInf E χ ↔ ∃ x : Fin t → ℕ+, E x ∧ Function.Injective (fun i ↦ χ (x i)) :=
  by rfl

/-- Monotonicity of `HasMonoSol` in the interval endpoint `m ≤ n`. -/
theorem HasMonoSol.mono_le {t : ℕ} {κ : Type*} {m n : ℕ} (hmn : m ≤ n)
    {E : (Fin t → ℕ+) → Prop} {χ : IccOne n → κ}
    (h : HasMonoSol m E (fun z ↦ χ (iccOneCastLE hmn z))) : HasMonoSol n E χ := by
  rcases hasMonoSol_iff.mp h with ⟨x, hx, c, hc⟩
  exact hasMonoSol_iff.mpr ⟨fun i ↦ iccOneCastLE hmn (x i), hx, c, hc⟩

/-- Monotonicity of `HasRainbowSol` in the interval endpoint `m ≤ n`. -/
theorem HasRainbowSol.mono_le {t : ℕ} {κ : Type*} {m n : ℕ} (hmn : m ≤ n)
    {E : (Fin t → ℕ+) → Prop} {χ : IccOne n → κ}
    (h : HasRainbowSol m E (fun z ↦ χ (iccOneCastLE hmn z))) : HasRainbowSol n E χ := by
  rcases hasRainbowSol_iff.mp h with ⟨x, hx, hinj⟩
  exact hasRainbowSol_iff.mpr ⟨fun i ↦ iccOneCastLE hmn (x i), hx, hinj⟩

/-- Lifting a finite-interval monochromatic solution to `ℕ+`. -/
theorem HasMonoSol.to_inf {t : ℕ} {κ : Type*} {n : ℕ} {E : (Fin t → ℕ+) → Prop}
    {χ : ℕ+ → κ} (h : HasMonoSol n E (fun z ↦ χ z.val)) : HasMonoSolInf E χ := by
  rcases hasMonoSol_iff.mp h with ⟨x, hx, c, hc⟩
  exact hasMonoSolInf_iff.mpr ⟨fun i ↦ (x i).val, hx, c, hc⟩

/-- Lifting a finite-interval rainbow solution to `ℕ+`. -/
theorem HasRainbowSol.to_inf {t : ℕ} {κ : Type*} {n : ℕ} {E : (Fin t → ℕ+) → Prop}
    {χ : ℕ+ → κ} (h : HasRainbowSol n E (fun z ↦ χ z.val)) : HasRainbowSolInf E χ := by
  rcases hasRainbowSol_iff.mp h with ⟨x, hx, hinj⟩
  exact hasRainbowSolInf_iff.mpr ⟨fun i ↦ (x i).val, hx, hinj⟩

/-- Palette post-composition along any map preserves `HasMonoSol`. -/
theorem HasMonoSol.comp_left {t : ℕ} {κ κ' : Type*} {n : ℕ} {E : (Fin t → ℕ+) → Prop}
    {χ : IccOne n → κ} (g : κ → κ') (h : HasMonoSol n E χ) :
    HasMonoSol n E (g ∘ χ) := by
  rcases hasMonoSol_iff.mp h with ⟨x, hx, c, hc⟩
  exact hasMonoSol_iff.mpr ⟨x, hx, g c, fun i ↦ congrArg g (hc i)⟩

/-- Palette post-composition along an injective map reflects and preserves `HasMonoSol`
whenever `[Nonempty κ]`. -/
theorem hasMonoSol_comp_injective_iff {t : ℕ} {κ κ' : Type*} [Nonempty κ] {n : ℕ}
    {E : (Fin t → ℕ+) → Prop} {χ : IccOne n → κ} {g : κ → κ'} (hg : Function.Injective g) :
    HasMonoSol n E (g ∘ χ) ↔ HasMonoSol n E χ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_left g⟩
  rcases hasMonoSol_iff.mp h with ⟨x, hx, c', hc'⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact hasMonoSol_iff.mpr ⟨x, hx, Classical.arbitrary κ, fun i ↦ Fin.elim0 i⟩
  · refine hasMonoSol_iff.mpr ⟨x, hx, χ (x ⟨0, ht⟩), fun i ↦ hg ?_⟩
    exact (hc' i).trans (hc' ⟨0, ht⟩).symm

/-- Palette post-composition along an injective map preserves and reflects `HasRainbowSol`. -/
theorem hasRainbowSol_comp_injective_iff {t : ℕ} {κ κ' : Type*} {n : ℕ}
    {E : (Fin t → ℕ+) → Prop} {χ : IccOne n → κ} {g : κ → κ'} (hg : Function.Injective g) :
    HasRainbowSol n E (g ∘ χ) ↔ HasRainbowSol n E χ := by
  simp only [hasRainbowSol_iff]
  refine ⟨fun ⟨x, hx, hinj⟩ ↦ ⟨x, hx, fun i j hij ↦ hinj (congrArg g hij)⟩,
    fun ⟨x, hx, hinj⟩ ↦ ⟨x, hx, fun i j hij ↦ hinj (hg hij)⟩⟩

/-- Binary function equation `y = f(x)` represented as a `2`-variable predicate requiring
`x 1 = f (x 0)`. -/
def binFunEq (f : ℕ+ → ℕ+) : (Fin 2 → ℕ+) → Prop := fun x ↦ x 1 = f (x 0)

/-- Definitional unfolding of `binFunEq`. -/
theorem binFunEq_def (f : ℕ+ → ℕ+) (x : Fin 2 → ℕ+) : binFunEq f x = (x 1 = f (x 0)) := by rfl

@[simp, grind =] theorem binFunEq_iff {f : ℕ+ → ℕ+} {x : Fin 2 → ℕ+} :
    binFunEq f x ↔ x 1 = f (x 0) := by rfl

/-- Characterization of `HasMonoSol` for a binary function equation `y = f(x)`. -/
theorem hasMonoSol_binFunEq_iff {κ : Type*} {n : ℕ} {f : ℕ+ → ℕ+} {χ : IccOne n → κ} :
    HasMonoSol n (binFunEq f) χ ↔
      ∃ x y : IccOne n, y.val = f x.val ∧ χ x = χ y := by
  rw [hasMonoSol_iff]
  constructor
  · rintro ⟨v, hv, c, hc⟩
    exact ⟨v 0, v 1, binFunEq_iff.mp hv, (hc 0).trans (hc 1).symm⟩
  · rintro ⟨x, y, hxy, hcol⟩
    refine ⟨![x, y], binFunEq_iff.mpr hxy, χ x, fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · exact hcol.symm

/-- Characterization of `HasRainbowSol` for a binary function equation `y = f(x)`. -/
theorem hasRainbowSol_binFunEq_iff {κ : Type*} {n : ℕ} {f : ℕ+ → ℕ+} {χ : IccOne n → κ} :
    HasRainbowSol n (binFunEq f) χ ↔
      ∃ x y : IccOne n, y.val = f x.val ∧ χ x ≠ χ y := by
  rw [hasRainbowSol_iff]
  constructor
  · rintro ⟨v, hv, hinj⟩
    refine ⟨v 0, v 1, binFunEq_iff.mp hv, fun hcol ↦ ?_⟩
    exact absurd (hinj hcol) (by decide)
  · rintro ⟨x, y, hxy, hne⟩
    refine ⟨![x, y], binFunEq_iff.mpr hxy, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl

/-- Characterization of `HasMonoSolInf` for a binary function equation `y = f(x)`. -/
theorem hasMonoSolInf_binFunEq_iff {κ : Type*} {f : ℕ+ → ℕ+} {χ : ℕ+ → κ} :
    HasMonoSolInf (binFunEq f) χ ↔ ∃ x : ℕ+, χ x = χ (f x) := by
  rw [hasMonoSolInf_iff]
  constructor
  · rintro ⟨v, hv, c, hc⟩
    have hv' := binFunEq_iff.mp hv
    exact ⟨v 0, by rw [← hv']; exact (hc 0).trans (hc 1).symm⟩
  · rintro ⟨x, hcol⟩
    refine ⟨![x, f x], binFunEq_iff.mpr rfl, χ x, fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · exact hcol.symm

/-- Characterization of `HasRainbowSolInf` for a binary function equation `y = f(x)`. -/
theorem hasRainbowSolInf_binFunEq_iff {κ : Type*} {f : ℕ+ → ℕ+} {χ : ℕ+ → κ} :
    HasRainbowSolInf (binFunEq f) χ ↔ ∃ x : ℕ+, χ x ≠ χ (f x) := by
  rw [hasRainbowSolInf_iff]
  constructor
  · rintro ⟨v, hv, hinj⟩
    refine ⟨v 0, fun hcol ↦ ?_⟩
    have hv1 : v 1 = f (v 0) := binFunEq_iff.mp hv
    have h01 : χ (v 0) = χ (v 1) := by rw [hv1]; exact hcol
    exact absurd (hinj h01) (by decide)
  · rintro ⟨x, hne⟩
    refine ⟨![x, f x], binFunEq_iff.mpr rfl, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl

/-- Linear binary map `x ↦ a * x + b` on `ℕ+` for `a ≥ 1`, `b ≥ 0`. -/
def linearBinFun (a : ℕ+) (b : ℕ) : ℕ+ → ℕ+ :=
  fun x ↦ ⟨(a : ℕ) * (x : ℕ) + b, Nat.add_pos_left (Nat.mul_pos a.pos x.pos) b⟩

@[simp, grind =] theorem coe_linearBinFun (a : ℕ+) (b : ℕ) (x : ℕ+) :
    (linearBinFun a b x : ℕ) = (a : ℕ) * (x : ℕ) + b := by rfl

/-- Binary linear equation `y = a * x + b` (`a ≥ 1`, `b ≥ 0`). -/
def linearBinEq (a : ℕ+) (b : ℕ) : (Fin 2 → ℕ+) → Prop := binFunEq (linearBinFun a b)

@[simp, grind =] theorem linearBinEq_iff {a : ℕ+} {b : ℕ} {x : Fin 2 → ℕ+} :
    linearBinEq a b x ↔ x 1 = linearBinFun a b (x 0) := by rfl

/-- Shift map `x ↦ x + b` on `ℕ+`. -/
def shiftFun (b : ℕ) : ℕ+ → ℕ+ := linearBinFun 1 b

@[simp, grind =] theorem coe_shiftFun (b : ℕ) (x : ℕ+) :
    (shiftFun b x : ℕ) = (x : ℕ) + b := by
  simp [shiftFun]

/-- Binary shift equation `y = x + b`. -/
def shiftEq (b : ℕ) : (Fin 2 → ℕ+) → Prop := binFunEq (shiftFun b)

@[simp, grind =] theorem shiftEq_iff {b : ℕ} {x : Fin 2 → ℕ+} :
    shiftEq b x ↔ x 1 = shiftFun b (x 0) := by rfl

/-- Power map `x ↦ a * x ^ c + b` on `ℕ+` (`a ≥ 1`, `b ≥ 0`). -/
def powerBinFun (a : ℕ+) (c b : ℕ) : ℕ+ → ℕ+ :=
  fun x ↦ ⟨(a : ℕ) * (x : ℕ) ^ c + b,
    Nat.add_pos_left (Nat.mul_pos a.pos (pow_pos x.pos c)) b⟩

@[simp, grind =] theorem coe_powerBinFun (a : ℕ+) (c b : ℕ) (x : ℕ+) :
    (powerBinFun a c b x : ℕ) = (a : ℕ) * (x : ℕ) ^ c + b := by rfl

/-- Binary power equation `y = a * x ^ c + b`. -/
def powerBinEq (a : ℕ+) (c b : ℕ) : (Fin 2 → ℕ+) → Prop := binFunEq (powerBinFun a c b)

@[simp, grind =] theorem powerBinEq_iff {a : ℕ+} {c b : ℕ} {x : Fin 2 → ℕ+} :
    powerBinEq a c b x ↔ x 1 = powerBinFun a c b (x 0) := by rfl

/-- Multivariate linear equation `y = ∑ i : Fin t, a i * x i + c` stored as a `(t + 1)`-variable
predicate where `Fin.castSucc i` is `x_i` and `Fin.last t` is `y`. -/
def linearSumEq {t : ℕ} (a : Fin t → ℕ+) (c : ℕ) : (Fin (t + 1) → ℕ+) → Prop :=
  fun v ↦ (v (Fin.last t) : ℕ) = ∑ i : Fin t, (a i : ℕ) * (v i.castSucc : ℕ) + c

/-- Definitional unfolding of `linearSumEq`. -/
theorem linearSumEq_def {t : ℕ} (a : Fin t → ℕ+) (c : ℕ) (v : Fin (t + 1) → ℕ+) :
    linearSumEq a c v =
      ((v (Fin.last t) : ℕ) = ∑ i : Fin t, (a i : ℕ) * (v i.castSucc : ℕ) + c) := by rfl

@[simp, grind =] theorem linearSumEq_iff {t : ℕ} {a : Fin t → ℕ+} {c : ℕ}
    {v : Fin (t + 1) → ℕ+} :
    linearSumEq a c v ↔
      (v (Fin.last t) : ℕ) = ∑ i : Fin t, (a i : ℕ) * (v i.castSucc : ℕ) + c := by rfl

/-- Multivariate linear equation `y = ∑ i : Fin t, a i * x i + c` with pairwise distinct
inputs `x_i`. -/
def linearSumDistinctEq {t : ℕ} (a : Fin t → ℕ+) (c : ℕ) : (Fin (t + 1) → ℕ+) → Prop :=
  fun v ↦ linearSumEq a c v ∧ Function.Injective (fun i : Fin t ↦ v i.castSucc)

@[simp, grind =] theorem linearSumDistinctEq_iff {t : ℕ} {a : Fin t → ℕ+} {c : ℕ}
    {v : Fin (t + 1) → ℕ+} :
    linearSumDistinctEq a c v ↔
      linearSumEq a c v ∧ Function.Injective (fun i : Fin t ↦ v i.castSucc) := by rfl

/-- Schur equation `x + y = z` as a `3`-variable predicate. -/
def schurEq : (Fin 3 → ℕ+) → Prop := fun v ↦ (v 0 : ℕ) + (v 1 : ℕ) = (v 2 : ℕ)

@[simp, grind =] theorem schurEq_iff {v : Fin 3 → ℕ+} :
    schurEq v ↔ (v 0 : ℕ) + (v 1 : ℕ) = (v 2 : ℕ) := by rfl

/-- Homogeneous linear equation `∑ i : Fin n, a i * x i = 0` over `ℤ`. -/
def homLinearEq {n : ℕ} (a : Fin n → ℤ) : (Fin n → ℕ+) → Prop :=
  fun v ↦ ∑ i : Fin n, a i * (v i : ℤ) = 0

@[simp, grind =] theorem homLinearEq_iff {n : ℕ} {a : Fin n → ℤ} {v : Fin n → ℕ+} :
    homLinearEq a v ↔ ∑ i : Fin n, a i * (v i : ℤ) = 0 := by rfl

end Equations

end Papers.arxiv_2311_11005
