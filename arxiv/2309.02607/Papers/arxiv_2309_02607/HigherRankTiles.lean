module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azer Akhmedov, "Big Tiles in Hyperbolic
   Groups", arXiv:2309.02607, https://arxiv.org/abs/2309.02607. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_02607/README.md.
-/

public import PaperLib.GroupTheory.AsymptoticRigidity.Defs
public import Papers.arxiv_2309_02607.AbelianTiles
public import Papers.arxiv_2309_02607.Permanence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher-Rank Abelian Tiles: Boxes, Cayley/Lee Balls, and Golomb–Welch Counterexample

This module formalizes Example 4 ($\mathbb{Z}^d$ boxes and Lee / Cayley balls) from Azer
Akhmedov, *"Big tiles in hyperbolic groups"* (`arXiv:2309.02607`), under standard Lean axioms
inside `Papers.arxiv_2309_02607`:

- **Definitions and Cayley-ball bridge**: boxes `zdBox d n`, $\ell^1$ (Lee) balls `zdLeeBall d n`,
  standard symmetric generating sets `zdStdGenSet d` (`isFiniteSymmGenSet_zdStdGenSet`), and the
  exact bridges `image_zdLeeBall_eq_cayleyBall` and `mem_cayleyBall_zdStdGenSet_iff_wordLength`
  identifying `Multiplicative.ofAdd '' zdLeeBall d n`, `Group.cayleyBall (zdStdGenSet d) n`, and the
  `Group.wordLength` ball over the standard positive basis.
- **Positive tiling results**:
  - `isAddTile_zdBox`: every $d$-dimensional box $[n]^d$ ($d \ge 1, n \ge 2$) tiles $\mathbb{Z}^d$.
  - `isAddTile_zdLeeBall_one`: every radius-$1$ Lee ball ($d \ge 1$, size $2d + 1$) tiles
    $\mathbb{Z}^d$ via the perfect Lee code modulo $2d + 1$.
  - `isAddTile_zdLeeBall_dim_one`: every $1$-dimensional ball ($n \ge 1$) tiles $\mathbb{Z}^1$.
  - `isAddTile_zdLeeBall_dim_two`: every $2$-dimensional Lee ball ($n \ge 1$, size
    $2n^2 + 2n + 1$) tiles $\mathbb{Z}^2$ via the perfect Lee lattice homomorphism modulo
    $2n^2 + 2n + 1$.
- **Golomb–Welch counterexample (source erratum)**: `not_isAddTile_zdLeeBall_three_two`,
  `not_isTile_cayleyBall_zd_three_two`, and `not_isTile_wordLength_ball_zd_three_two` prove that the
  radius-$2$ Lee/Cayley/word-length ball in $\mathbb{Z}^3$ (size $25$) does **not** tile
  $\mathbb{Z}^3$.

## Main declarations

- `Papers.arxiv_2309_02607.zdBox`, `Papers.arxiv_2309_02607.zdLeeBall`,
  `Papers.arxiv_2309_02607.zdStdGenSet`,
  `Papers.arxiv_2309_02607.isFiniteSymmGenSet_zdStdGenSet`,
  `Papers.arxiv_2309_02607.image_zdLeeBall_eq_cayleyBall`,
  `Papers.arxiv_2309_02607.mem_cayleyBall_zdStdGenSet_iff_wordLength`
- `Papers.arxiv_2309_02607.isAddTile_zdBox`,
  `Papers.arxiv_2309_02607.isAddTile_zdLeeBall_one`,
  `Papers.arxiv_2309_02607.isAddTile_zdLeeBall_dim_one`,
  `Papers.arxiv_2309_02607.isAddTile_zdLeeBall_dim_two`,
  `Papers.arxiv_2309_02607.not_isAddTile_zdLeeBall_three_two`,
  `Papers.arxiv_2309_02607.not_isTile_cayleyBall_zd_three_two`,
  `Papers.arxiv_2309_02607.not_isTile_wordLength_ball_zd_three_two`

## Source correspondence

In `Tnew.tex`:
- Line 120 (Example 4: boxes and Cayley/Lee balls in $\mathbb{Z}^d$): `zdBox`, `zdLeeBall`,
  `zdStdGenSet`, `image_zdLeeBall_eq_cayleyBall`, `mem_cayleyBall_zdStdGenSet_iff_wordLength`,
  `isAddTile_zdBox`, `isAddTile_zdLeeBall_one`, `isAddTile_zdLeeBall_dim_one`,
  `isAddTile_zdLeeBall_dim_two`, `not_isAddTile_zdLeeBall_three_two`,
  `not_isTile_cayleyBall_zd_three_two`, `not_isTile_wordLength_ball_zd_three_two`.

## Formalization Notes

In `Tnew.tex`:
- Line 120 (Example 4): the source states that for $\mathbb{Z}^d$ with standard basis
  $\{a_1, \dots, a_d\}$ and any $n \ge 1$, the Cayley ball $B_n$ of radius $n$ is a tile. While
  true for $n = 1$ (`isAddTile_zdLeeBall_one`), $d = 1$ (`isAddTile_zdLeeBall_dim_one`), and
  $d = 2$ (`isAddTile_zdLeeBall_dim_two`), it is false for $(d, n) = (3, 2)$ by the Golomb–Welch
  bound (`not_isAddTile_zdLeeBall_three_two`, `not_isTile_cayleyBall_zd_three_two`,
  `not_isTile_wordLength_ball_zd_three_two`).
-/

@[expose] public section

open Finset Function Set

namespace Papers.arxiv_2309_02607

section ZDBoxesAndLeeBalls

/-- The $d$-dimensional cube / box `[n]^d := {v : Fin d → ℤ | ∀ i, 1 ≤ v i ∧ v i ≤ n}` in `ℤ^d`. -/
def zdBox (d n : ℕ) : Set (Fin d → ℤ) :=
  {v : Fin d → ℤ | ∀ i : Fin d, 1 ≤ v i ∧ v i ≤ (n : ℤ)}

theorem zdBox_def (d n : ℕ) :
    zdBox d n = {v : Fin d → ℤ | ∀ i : Fin d, 1 ≤ v i ∧ v i ≤ (n : ℤ)} :=
  rfl

@[simp, grind =]
theorem mem_zdBox_iff {d n : ℕ} {v : Fin d → ℤ} :
    v ∈ zdBox d n ↔ ∀ i : Fin d, 1 ≤ v i ∧ v i ≤ (n : ℤ) :=
  Iff.rfl

/-- The $d$-dimensional $\ell^1$ (Lee / Manhattan) ball of radius `n` in `ℤ^d`:
`{v : Fin d → ℤ | ∑ i, (v i).natAbs ≤ n}`. -/
def zdLeeBall (d n : ℕ) : Set (Fin d → ℤ) :=
  {v : Fin d → ℤ | ∑ i : Fin d, (v i).natAbs ≤ n}

theorem zdLeeBall_def (d n : ℕ) :
    zdLeeBall d n = {v : Fin d → ℤ | ∑ i : Fin d, (v i).natAbs ≤ n} :=
  rfl

@[simp, grind =]
theorem mem_zdLeeBall_iff {d n : ℕ} {v : Fin d → ℤ} :
    v ∈ zdLeeBall d n ↔ ∑ i : Fin d, (v i).natAbs ≤ n :=
  Iff.rfl

/-- The standard finite symmetric generating set `S = {0, ±e_1, ..., ±e_d}` of
`Multiplicative (Fin d → ℤ)`. -/
def zdStdGenSet (d : ℕ) : Set (Multiplicative (Fin d → ℤ)) :=
  Group.symmUnit (Set.range fun i : Fin d ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ)))

theorem zdStdGenSet_def (d : ℕ) :
    zdStdGenSet d =
      Group.symmUnit (Set.range fun i : Fin d ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))) :=
  rfl

@[simp, grind =]
theorem mem_zdStdGenSet_iff {d : ℕ} {g : Multiplicative (Fin d → ℤ)} :
    g ∈ zdStdGenSet d ↔
      Multiplicative.toAdd g = 0 ∨
        ∃ i : Fin d, Multiplicative.toAdd g = Pi.single i (1 : ℤ) ∨
          Multiplicative.toAdd g = Pi.single i (-1 : ℤ) := by
  rw [zdStdGenSet_def, Group.mem_symmUnit_iff]
  simp only [Set.mem_range]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, hi⟩ | rfl)
    · exact Or.inr ⟨i, Or.inl (by simp)⟩
    · refine Or.inr ⟨i, Or.inr ?_⟩
      have h := congrArg Multiplicative.toAdd hi
      simp only [toAdd_inv, toAdd_ofAdd] at h
      have heq : Multiplicative.toAdd g = -Pi.single i (1 : ℤ) := by
        rw [← neg_neg (Multiplicative.toAdd g), h]
      rw [heq, Pi.single_neg]
    · exact Or.inl rfl
  · rintro (hz | ⟨i, hpos | hneg⟩)
    · exact Or.inr (Or.inr (Multiplicative.toAdd.injective (by simpa using hz)))
    · exact Or.inl ⟨i, Multiplicative.toAdd.injective (by simpa using hpos.symm)⟩
    · refine Or.inr (Or.inl ⟨i, Multiplicative.toAdd.injective ?_⟩)
      simp only [toAdd_inv, toAdd_ofAdd, hneg, Pi.single_neg, neg_neg]

/-- `zdStdGenSet d` is a finite symmetric generating set of `Multiplicative (Fin d → ℤ)`. -/
theorem isFiniteSymmGenSet_zdStdGenSet (d : ℕ) : Group.IsFiniteSymmGenSet (zdStdGenSet d) := by
  refine Group.isFiniteSymmGenSet_symmUnit (Set.finite_range _) ?_
  rw [eq_top_iff]
  intro g _
  have hmem : ∀ i : Fin d,
      Multiplicative.ofAdd (Pi.single i (1 : ℤ)) ∈
        Subgroup.closure (Set.range fun j : Fin d ↦ Multiplicative.ofAdd (Pi.single j (1 : ℤ))) :=
    fun i ↦ Subgroup.subset_closure ⟨i, rfl⟩
  have hprod :
      (∏ i : Fin d, (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ (Multiplicative.toAdd g i)) =
        g := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_prod, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
    ext j
    rw [Finset.sum_apply]
    have hterm : ∀ x : Fin d,
        (((Multiplicative.toAdd g x : ℤ) : Fin d → ℤ) * Pi.single (M := fun _ ↦ ℤ) x (1 : ℤ)) j =
          if x = j then Multiplicative.toAdd g x else 0 := fun x ↦ by
      rw [Pi.mul_apply, Pi.intCast_apply, Int.cast_id]
      by_cases hj : x = j
      · subst hj; rw [Pi.single_eq_same, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      · rw [Pi.single_eq_of_ne (Ne.symm hj), ite_eq_right_iff.mpr (fun h ↦ absurd h hj), mul_zero]
    rw [Finset.sum_congr rfl (fun x _ ↦ hterm x), Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j) h)]
  rw [← hprod]
  exact Subgroup.prod_mem _ fun i _ ↦ Subgroup.zpow_mem _ (hmem i) _

/-- Exact bridge between the additive $\ell^1$ ball `zdLeeBall d n` and the Cayley ball
`Group.cayleyBall (zdStdGenSet d) n` in `Multiplicative (Fin d → ℤ)`. -/
theorem image_zdLeeBall_eq_cayleyBall (d n : ℕ) :
    Multiplicative.ofAdd '' zdLeeBall d n = Group.cayleyBall (zdStdGenSet d) n := by
  ext g
  induction n generalizing g with
  | zero =>
    simp only [Set.mem_image, mem_zdLeeBall_iff, Nat.le_zero, Finset.sum_eq_zero_iff,
      Finset.mem_univ, forall_true_left, Int.natAbs_eq_zero, Group.cayleyBall_zero,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      apply Multiplicative.toAdd.injective
      ext i
      exact hv i
    · rintro rfl
      exact ⟨0, fun _ ↦ rfl, rfl⟩
  | succ n ih =>
    rw [Group.cayleyBall_succ]
    simp only [Set.mem_image, mem_zdLeeBall_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases hle : ∑ i : Fin d, (v i).natAbs ≤ n
      · refine ⟨Multiplicative.ofAdd v, (ih _).mp ⟨v, hle, rfl⟩,
          1, mem_zdStdGenSet_iff.mpr (Or.inl rfl), mul_one _⟩
      · have hpos : ∃ i : Fin d, v i ≠ 0 := by
          by_contra! hall
          apply hle
          simp [hall]
        obtain ⟨i₀, hi₀⟩ := hpos
        let sgn : ℤ := if 0 < v i₀ then 1 else -1
        let w : Fin d → ℤ := v - Pi.single i₀ sgn
        have hw_sum : ∑ i : Fin d, (w i).natAbs ≤ n := by
          have hcoord : (w i₀).natAbs + 1 = (v i₀).natAbs := by
            have hwi : w i₀ = v i₀ - sgn := by simp [w]
            rw [hwi]
            dsimp [sgn]
            split_ifs <;> omega
          have hrest : ∀ i ≠ i₀, (w i).natAbs = (v i).natAbs := fun i hi ↦ by
            have hwi : w i = v i := by simp [w, Pi.single_eq_of_ne hi]
            rw [hwi]
          have hsum_w : ∑ i : Fin d, (w i).natAbs =
              (w i₀).natAbs + ∑ i ∈ Finset.univ.erase i₀, (w i).natAbs := by
            rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (w i).natAbs) (Finset.mem_univ i₀)]
          have hsum_v : ∑ i : Fin d, (v i).natAbs =
              (v i₀).natAbs + ∑ i ∈ Finset.univ.erase i₀, (v i).natAbs := by
            rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (v i).natAbs) (Finset.mem_univ i₀)]
          have hsum_eq : ∑ i ∈ Finset.univ.erase i₀, (w i).natAbs =
              ∑ i ∈ Finset.univ.erase i₀, (v i).natAbs :=
            Finset.sum_congr rfl fun i hi ↦ hrest i (Finset.mem_erase.mp hi).1
          omega
        refine ⟨Multiplicative.ofAdd w, (ih _).mp ⟨w, hw_sum, rfl⟩,
          Multiplicative.ofAdd (Pi.single i₀ sgn), mem_zdStdGenSet_iff.mpr ?_, ?_⟩
        · refine Or.inr ⟨i₀, ?_⟩
          by_cases h0 : 0 < v i₀ <;> simp [sgn, h0]
        · apply Multiplicative.toAdd.injective
          simp [w]
    · rintro ⟨a, ha, s, hs, rfl⟩
      obtain ⟨w, hw, rfl⟩ := (ih a).mpr ha
      rw [mem_zdStdGenSet_iff] at hs
      refine ⟨w + Multiplicative.toAdd s, ?_, by simp⟩
      rcases hs with h0 | ⟨i₀, hpos | hneg⟩
      · simp only [h0, add_zero]
        exact hw.trans (Nat.le_succ n)
      · rw [hpos]
        have htri : ∀ i : Fin d, (w i + Pi.single (M := fun _ ↦ ℤ) i₀ (1 : ℤ) i).natAbs ≤
            (w i).natAbs + if i = i₀ then 1 else 0 := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp only [Pi.single_eq_same, ↓reduceIte]; omega
          · rw [Pi.single_eq_of_ne hi, add_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
            exact Nat.le_add_right _ 0
        calc ∑ i : Fin d, (w i + Pi.single (M := fun _ ↦ ℤ) i₀ (1 : ℤ) i).natAbs
            ≤ ∑ i : Fin d, ((w i).natAbs + if i = i₀ then 1 else 0) :=
              Finset.sum_le_sum fun i _ ↦ htri i
          _ = (∑ i : Fin d, (w i).natAbs) + ∑ i : Fin d, (if i = i₀ then 1 else 0) :=
              Finset.sum_add_distrib
          _ ≤ n + 1 := Nat.add_le_add hw (by simp)
      · rw [hneg]
        have htri : ∀ i : Fin d, (w i + Pi.single (M := fun _ ↦ ℤ) i₀ (-1 : ℤ) i).natAbs ≤
            (w i).natAbs + if i = i₀ then 1 else 0 := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi; simp only [Pi.single_eq_same, ↓reduceIte]; omega
          · rw [Pi.single_eq_of_ne hi, add_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
            exact Nat.le_add_right _ 0
        calc ∑ i : Fin d, (w i + Pi.single (M := fun _ ↦ ℤ) i₀ (-1 : ℤ) i).natAbs
            ≤ ∑ i : Fin d, ((w i).natAbs + if i = i₀ then 1 else 0) :=
              Finset.sum_le_sum fun i _ ↦ htri i
          _ = (∑ i : Fin d, (w i).natAbs) + ∑ i : Fin d, (if i = i₀ then 1 else 0) :=
              Finset.sum_add_distrib
          _ ≤ n + 1 := Nat.add_le_add hw (by simp)

/-- Membership in `Group.cayleyBall (zdStdGenSet d) n` is equivalent to having `Group.wordLength`
at most `n` with respect to the standard positive basis
`{Multiplicative.ofAdd (Pi.single i 1) | i : Fin d}`. -/
theorem mem_cayleyBall_zdStdGenSet_iff_wordLength {d n : ℕ}
    {g : Multiplicative (Fin d → ℤ)} :
    g ∈ Group.cayleyBall (zdStdGenSet d) n ↔
      Group.wordLength
        (Set.range fun i : Fin d ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))) g ≤ n := by
  rw [← (isFiniteSymmGenSet_zdStdGenSet d).cayleyWordLength_le_iff, zdStdGenSet_def,
    Group.cayleyWordLength_eq_setWordLength, ← Group.wordLength_def]

/-- **Example 4 (Boxes `[n]^d`)**: for `d ≥ 1` and `n ≥ 2`, the box `zdBox d n` is an additive
tile of `Fin d → ℤ` (tiled by `(nℤ)^d`). -/
theorem isAddTile_zdBox {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    IsAddTile (zdBox d n) := by
  let Fset : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 (n : ℤ)
  have hF_eq : (Fset : Set (Fin d → ℤ)) = zdBox d n := by
    ext v
    simp only [Fset, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, mem_zdBox_iff]
  have hfin : (zdBox d n).Finite := hF_eq ▸ Fset.finite_toSet
  have hcard_eq : (zdBox d n).ncard = n ^ d := by
    rw [← hF_eq, Set.ncard_coe_finset, Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    rw [h1, Int.toNat_natCast]
  have h2 : 2 ≤ (zdBox d n).ncard := by
    rw [hcard_eq]
    exact hn.trans (Nat.le_self_pow (by omega) n)
  refine ⟨hfin, h2, {c : Fin d → ℤ | ∀ i : Fin d, (n : ℤ) ∣ c i}, ?_⟩
  rw [isAddTilingCenterSet_iff]
  refine ⟨fun v ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
  · let q : Fin d → ℤ := fun i ↦ ((v i - 1) / (n : ℤ)) * (n : ℤ)
    let f : Fin d → ℤ := fun i ↦ (v i - 1) % (n : ℤ) + 1
    refine ⟨q, fun i ↦ dvd_mul_left (n : ℤ) _, f, fun i ↦ ?_, ?_⟩
    · have h0 : 0 ≤ (v i - 1) % (n : ℤ) := Int.emod_nonneg _ (by omega)
      have hlt : (v i - 1) % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
      exact ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
    · ext i
      have hdiv := Int.mul_ediv_add_emod (v i - 1) (n : ℤ)
      dsimp [q, f]
      linarith
  · have hsum_i : ∀ i : Fin d, c₁ i + f₁ i = c₂ i + f₂ i := fun i ↦ congrFun heq i
    have hfi : ∀ i : Fin d, f₁ i = f₂ i := fun i ↦ by
      obtain ⟨k₁, hk₁⟩ := hc₁ i
      obtain ⟨k₂, hk₂⟩ := hc₂ i
      have hb₁ := mem_zdBox_iff.mp hf₁ i
      have hb₂ := mem_zdBox_iff.mp hf₂ i
      have hdiff : f₁ i - f₂ i = (n : ℤ) * (k₂ - k₁) := by linarith [hsum_i i]
      by_contra hne
      have hnz : k₂ - k₁ ≠ 0 := fun hk ↦ hne (by rw [hk, mul_zero] at hdiff; linarith)
      have h1 : (1 : ℤ) ≤ |k₂ - k₁| := Int.one_le_abs hnz
      have habs : |f₁ i - f₂ i| < (n : ℤ) := abs_sub_lt_iff.mpr ⟨by omega, by omega⟩
      have habs2 : (n : ℤ) ≤ |(n : ℤ) * (k₂ - k₁)| := by
        rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < n)]
        nlinarith
      rw [← hdiff] at habs2
      omega
    have hf_eq : f₁ = f₂ := funext hfi
    subst hf_eq
    exact ⟨add_right_cancel heq, rfl⟩

/-- **Example 4 (Radius-1 cross-polytope / Lee ball in `ℤ^d`)**: for every `d ≥ 1`,
`zdLeeBall d 1` (size `2d + 1`) tiles `Fin d → ℤ` via the perfect Lee code kernel of
`φ(v) = ∑ i, (i.1 + 1) * v i (mod (2d + 1))`. -/
theorem isAddTile_zdLeeBall_one {d : ℕ} (hd : 1 ≤ d) :
    IsAddTile (zdLeeBall d 1) := by
  let M : ℕ := 2 * d + 1
  have : NeZero M := ⟨by omega⟩
  let φ : (Fin d → ℤ) →+ ZMod M :=
    { toFun := fun v ↦ ∑ i : Fin d, ((i.1 + 1 : ℕ) : ZMod M) * (v i : ZMod M),
      map_zero' := by simp,
      map_add' := fun u v ↦ by simp [mul_add, Finset.sum_add_distrib] }
  let B : Set (Fin d → ℤ) := zdLeeBall d 1
  have hfin : B.Finite := by
    refine (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-1 : ℤ) 1).finite_toSet.subset ?_
    intro v hv
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hi : (v i).natAbs ≤ (1 : ℕ) :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hv
    omega
  have hbij : Set.BijOn φ B (Set.univ : Set (ZMod M)) := by
    refine ⟨fun _ _ ↦ Set.mem_univ _, fun v₁ hv₁ v₂ hv₂ hφ ↦ ?_, fun y _ ↦ ?_⟩
    · have hball1 : ∀ v ∈ B, v = 0 ∨
          ∃ i : Fin d, v = Pi.single i (1 : ℤ) ∨ v = Pi.single i (-1 : ℤ) := by
        intro v hv
        by_cases hz : v = 0
        · exact Or.inl hz
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
          have hle1 : (v i₀).natAbs ≤ 1 :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)).trans hv
          have h1 : (v i₀).natAbs = 1 := by
            have hne0 : (0 : ℤ) ≠ v i₀ := hi₀.symm
            omega
          have hrest0 : ∀ j ≠ i₀, v j = 0 := fun j hj ↦ by
            have hsum_ge : (v i₀).natAbs + (v j).natAbs ≤ ∑ k : Fin d, (v k).natAbs := by
              rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (v k).natAbs) (Finset.mem_univ i₀)]
              exact Nat.add_le_add_left
                (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (v k).natAbs)
                  (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)) (v i₀).natAbs
            have hv' : ∑ k : Fin d, (v k).natAbs ≤ 1 := hv
            omega
          rcases Int.natAbs_eq (v i₀) with hp | hn
          · refine Or.inr ⟨i₀, Or.inl ?_⟩
            ext j
            by_cases hj : j = i₀
            · subst hj; rw [Pi.single_eq_same]; omega
            · rw [Pi.single_eq_of_ne hj, hrest0 j hj]
          · refine Or.inr ⟨i₀, Or.inr ?_⟩
            ext j
            by_cases hj : j = i₀
            · subst hj; rw [Pi.single_eq_same]; omega
            · rw [Pi.single_eq_of_ne hj, hrest0 j hj]
      have hφ_eval : ∀ (i : Fin d) (s : ℤ),
          φ (Pi.single i s) = ((i.1 + 1 : ℕ) : ZMod M) * (s : ZMod M) := fun i s ↦ by
        dsimp [φ]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
        simp
      have hneg_ne_zero : ∀ i : Fin d, ((i.1 + 1 : ℕ) : ZMod M) ≠ 0 := fun i h ↦ by
        have hdvd := (ZMod.natCast_eq_zero_iff (i.1 + 1) M).mp h
        have hle := Nat.le_of_dvd (Nat.succ_pos _) hdvd
        have hi := i.isLt
        omega
      have hsum_ne_zero :
          ∀ i j : Fin d, ((i.1 + 1 : ℕ) : ZMod M) + ((j.1 + 1 : ℕ) : ZMod M) ≠ 0 :=
        fun i j h ↦ by
          rw [← Nat.cast_add] at h
          have hdvd := (ZMod.natCast_eq_zero_iff (i.1 + 1 + (j.1 + 1)) M).mp h
          have hle := Nat.le_of_dvd (by omega) hdvd
          have hi := i.isLt; have hj := j.isLt
          omega
      have hsub_ne_zero :
          ∀ i j : Fin d, i ≠ j → ((i.1 + 1 : ℕ) : ZMod M) ≠ ((j.1 + 1 : ℕ) : ZMod M) :=
        fun i j hij h ↦ by
          have hv1 := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt (by have := i.isLt; omega),
            ZMod.val_natCast_of_lt (by have := j.isLt; omega)] at hv1
          exact hij (Fin.ext (by omega))
      rcases hball1 v₁ hv₁ with rfl | ⟨i₁, rfl | rfl⟩ <;>
        rcases hball1 v₂ hv₂ with rfl | ⟨i₂, rfl | rfl⟩
      · rfl
      · rw [map_zero, hφ_eval, Int.cast_one, mul_one] at hφ
        exact absurd hφ.symm (hneg_ne_zero i₂)
      · rw [map_zero, hφ_eval, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hφ
        exact absurd hφ.symm (neg_ne_zero.mpr (hneg_ne_zero i₂))
      · rw [map_zero, hφ_eval, Int.cast_one, mul_one] at hφ
        exact absurd hφ (hneg_ne_zero i₁)
      · rw [hφ_eval, hφ_eval, Int.cast_one, mul_one, mul_one] at hφ
        by_cases hij : i₁ = i₂
        · subst hij; rfl
        · exact absurd hφ (hsub_ne_zero i₁ i₂ hij)
      · rw [hφ_eval, hφ_eval, Int.cast_one, Int.cast_neg, Int.cast_one, mul_one, mul_neg,
          mul_one] at hφ
        exact absurd (eq_neg_iff_add_eq_zero.mp hφ) (hsum_ne_zero i₁ i₂)
      · rw [map_zero, hφ_eval, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hφ
        exact absurd hφ (neg_ne_zero.mpr (hneg_ne_zero i₁))
      · rw [hφ_eval, hφ_eval, Int.cast_neg, Int.cast_one, mul_neg, mul_one, mul_one] at hφ
        exact absurd (eq_neg_iff_add_eq_zero.mp hφ.symm) (hsum_ne_zero i₂ i₁)
      · rw [hφ_eval, hφ_eval, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hφ
        by_cases hij : i₁ = i₂
        · subst hij; rfl
        · have hφ' : -((i₁.1 + 1 : ℕ) : ZMod M) = -((i₂.1 + 1 : ℕ) : ZMod M) := by
            linear_combination hφ
          exact absurd (neg_inj.mp hφ') (hsub_ne_zero i₁ i₂ hij)
    · by_cases hy0 : y = 0
      · subst hy0; exact ⟨0, by simp [B], map_zero φ⟩
      · by_cases hle : y.val ≤ d
        · have hy_pos : 1 ≤ y.val := Nat.pos_of_ne_zero fun h0 ↦ hy0 (by
            rw [← ZMod.natCast_zmod_val y, h0]; simp)
          let i₀ : Fin d := ⟨y.val - 1, by omega⟩
          refine ⟨Pi.single i₀ (1 : ℤ), ?_, ?_⟩
          · dsimp [B]; rw [mem_zdLeeBall_iff]
            have : (∑ i : Fin d, (Pi.single (M := fun _ ↦ ℤ) i₀ (1 : ℤ) i).natAbs) = 1 := by
              rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
                (fun h ↦ absurd (Finset.mem_univ i₀) h)]
              simp
            omega
          · dsimp [φ]
            rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
              (fun h ↦ absurd (Finset.mem_univ i₀) h)]
            simp only [Pi.single_eq_same, Int.cast_one, mul_one, i₀]
            rw [Nat.sub_add_cancel hy_pos, ZMod.natCast_zmod_val]
        · have hy_gt : d < y.val := lt_of_not_ge hle
          have hy_lt : y.val < 2 * d + 1 := y.val_lt
          let i₀ : Fin d := ⟨2 * d - y.val, by omega⟩
          refine ⟨Pi.single i₀ (-1 : ℤ), ?_, ?_⟩
          · dsimp [B]; rw [mem_zdLeeBall_iff]
            have : (∑ i : Fin d, (Pi.single (M := fun _ ↦ ℤ) i₀ (-1 : ℤ) i).natAbs) = 1 := by
              rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
                (fun h ↦ absurd (Finset.mem_univ i₀) h)]
              simp
            omega
          · dsimp [φ]
            rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
              (fun h ↦ absurd (Finset.mem_univ i₀) h)]
            simp only [Pi.single_eq_same, Int.cast_neg, Int.cast_one, mul_neg, mul_one, i₀]
            have hadd : (2 * d - y.val + 1) + y.val = M := by omega
            have hz : y + ((2 * d - y.val + 1 : ℕ) : ZMod M) = 0 := by
              calc y + ((2 * d - y.val + 1 : ℕ) : ZMod M)
                  = ((y.val : ℕ) : ZMod M) + ((2 * d - y.val + 1 : ℕ) : ZMod M) := by
                      rw [ZMod.natCast_zmod_val]
                _ = (((y.val + (2 * d - y.val + 1)) : ℕ) : ZMod M) := by push_cast; rfl
                _ = (M : ZMod M) := by rw [show y.val + (2 * d - y.val + 1) = M by omega]
                _ = 0 := ZMod.natCast_self M
            exact (neg_eq_iff_add_eq_zero.mpr (by simpa [add_comm] using hz))
  have hcard : 2 ≤ B.ncard := by
    have h0 : (0 : Fin d → ℤ) ∈ B := by simp [B]
    let e0 : Fin d := ⟨0, hd⟩
    have he : Pi.single e0 (1 : ℤ) ∈ B := by
      dsimp [B]; rw [mem_zdLeeBall_iff]
      have : (∑ i : Fin d, (Pi.single (M := fun _ ↦ ℤ) e0 (1 : ℤ) i).natAbs) = 1 := by
        rw [Finset.sum_eq_single e0 (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
          (fun h ↦ absurd (Finset.mem_univ e0) h)]
        simp
      omega
    have hne : (0 : Fin d → ℤ) ≠ Pi.single e0 (1 : ℤ) := fun h ↦ by
      have := congrFun h e0
      simp at this
    exact Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨h0, Set.singleton_subset_iff.mpr he⟩) hfin
      |>.trans' (by rw [Set.ncard_pair hne])
  have huniv_tile : IsAddTilingCenterSet (Set.univ : Set (ZMod M)) ({0} : Set (ZMod M)) := by
    rw [isAddTilingCenterSet_iff]
    exact ⟨fun z ↦ ⟨0, rfl, z, trivial, zero_add z⟩,
      fun _ hc₁ _ _ _ hc₂ _ _ heq ↦ by
        rw [Set.mem_singleton_iff] at hc₁ hc₂; subst hc₁ hc₂; exact ⟨rfl, by simpa using heq⟩⟩
  exact ⟨hfin, hcard, φ ⁻¹' {0}, isAddTilingCenterSet_preimage_of_bijOn φ hbij huniv_tile⟩

/-- **Example 4 ($d = 1$ balls)**: for every `n ≥ 1`, the $1$-dimensional ball `zdLeeBall 1 n`
is an additive tile of `Fin 1 → ℤ`. -/
theorem isAddTile_zdLeeBall_dim_one {n : ℕ} (hn : 1 ≤ n) :
    IsAddTile (zdLeeBall 1 n) := by
  let e : (Fin 1 → ℤ) ≃+ ℤ :=
    { toFun := fun v ↦ v 0,
      invFun := fun k _ ↦ k,
      left_inv := fun v ↦ by ext i; fin_cases i; rfl,
      right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl }
  let S : Set ℤ := ((Finset.image (fun i : ℕ ↦ -(n : ℤ) + (i : ℤ) * 1)
    (Finset.range (2 * n + 1)) : Finset ℤ) : Set ℤ)
  have hS : IsAddTile S := isAddTile_arithProg (by omega) (-(n : ℤ)) 1 (by decide)
  have himg : e '' zdLeeBall 1 n = S := by
    ext k
    simp only [Set.mem_image, mem_zdLeeBall_iff, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, S, Finset.mem_coe, Finset.mem_image, Finset.mem_range, e,
      AddEquiv.coe_mk, Equiv.coe_fn_mk, mul_one]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(v 0 + (n : ℤ)).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨fun _ ↦ -(n : ℤ) + (i : ℤ), ?_, rfl⟩
      dsimp
      omega
  rw [← himg] at hS
  obtain ⟨hfin, hcard, C, hC⟩ := hS
  refine ⟨hfin.preimage (e.injective.injOn) |>.subset fun v hv ↦ Set.mem_image_of_mem e hv, ?_,
    e.symm '' C, ?_⟩
  · have hnc := Set.ncard_image_of_injective (zdLeeBall 1 n) e.injective
    omega
  · rw [isAddTilingCenterSet_iff] at hC ⊢
    refine ⟨fun v ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
    · obtain ⟨c, hc, f, hf, hcf⟩ := hC.1 (e v)
      obtain ⟨w, hw, rfl⟩ := hf
      refine ⟨e.symm c, Set.mem_image_of_mem _ hc, w, hw, ?_⟩
      apply e.injective
      rw [map_add, e.apply_symm_apply, hcf]
    · obtain ⟨c₁', hc₁', rfl⟩ := hc₁
      obtain ⟨c₂', hc₂', rfl⟩ := hc₂
      have hev := congrArg e heq
      rw [map_add, map_add, e.apply_symm_apply, e.apply_symm_apply] at hev
      obtain ⟨rfl, hf_eq⟩ := hC.2 hc₁' (Set.mem_image_of_mem e hf₁) hc₂'
        (Set.mem_image_of_mem e hf₂) hev
      exact ⟨rfl, e.injective hf_eq⟩

private lemma two_dim_lee_inj {n : ℕ} :
    let M : ℕ := 2 * n ^ 2 + 2 * n + 1
    let φ : (Fin 2 → ℤ) →+ ZMod M :=
      { toFun := fun v ↦ (v 0 : ZMod M) + ((2 * n + 1 : ℤ) : ZMod M) * (v 1 : ZMod M),
        map_zero' := by simp,
        map_add' := fun u v ↦ by simp only [Pi.add_apply, Int.cast_add]; ring }
    Set.InjOn φ (zdLeeBall 2 n) := by
  intro M φ u hu v hv hφ
  rw [mem_zdLeeBall_iff, Fin.sum_univ_two] at hu hv
  set dx : ℤ := u 0 - v 0
  set dy : ℤ := u 1 - v 1
  have hdx_abs : dx.natAbs ≤ (u 0).natAbs + (v 0).natAbs := by omega
  have hdy_abs : dy.natAbs ≤ (u 1).natAbs + (v 1).natAbs := by omega
  have hd_sum : dx.natAbs + dy.natAbs ≤ 2 * n := by omega
  have h0_mod : ((dx + (2 * (n : ℤ) + 1) * dy : ℤ) : ZMod M) = 0 := by
    have hsub := sub_eq_zero.mpr hφ
    dsimp [φ] at hsub
    dsimp [dx, dy]
    push_cast at hsub ⊢
    calc ((u 0 : ZMod M) - (v 0 : ZMod M)) +
            (2 * (n : ZMod M) + 1) * ((u 1 : ZMod M) - (v 1 : ZMod M))
        = (u 0 : ZMod M) + (2 * (n : ZMod M) + 1) * (u 1 : ZMod M) -
            ((v 0 : ZMod M) + (2 * (n : ZMod M) + 1) * (v 1 : ZMod M)) := by ring
      _ = 0 := hsub
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (dx + (2 * (n : ℤ) + 1) * dy) M).mp h0_mod
  have hk_eq : dx + (2 * (n : ℤ) + 1) * dy = (M : ℤ) * k := hk
  have hM_def : (M : ℤ) = 2 * (n : ℤ) ^ 2 + 2 * (n : ℤ) + 1 := by push_cast [M]; rfl
  set m : ℤ := (2 * (n : ℤ) + 1) * k - 2 * dy
  have hm_eq : (2 * (n : ℤ) + 1) * dx - dy = (M : ℤ) * m := by
    have h1 : (2 * (n : ℤ) + 1) * (dx + (2 * (n : ℤ) + 1) * dy) - 2 * (M : ℤ) * dy =
        (M : ℤ) * m := by
      dsimp [m]; rw [hk_eq]; ring
    have h2 : (2 * (n : ℤ) + 1) * (dx + (2 * (n : ℤ) + 1) * dy) - 2 * (M : ℤ) * dy =
        (2 * (n : ℤ) + 1) * dx - dy := by
      rw [hM_def]; ring
    rw [← h2]; exact h1
  have hnorm : (k ^ 2 + m ^ 2) * (M : ℤ) ^ 2 = 2 * (M : ℤ) * (dx ^ 2 + dy ^ 2) := by
    have hsq1 : ((M : ℤ) * k) ^ 2 + ((M : ℤ) * m) ^ 2 =
        (dx + (2 * (n : ℤ) + 1) * dy) ^ 2 + ((2 * (n : ℤ) + 1) * dx - dy) ^ 2 := by
      rw [hk_eq, hm_eq]
    have hsq2 : (dx + (2 * (n : ℤ) + 1) * dy) ^ 2 + ((2 * (n : ℤ) + 1) * dx - dy) ^ 2 =
        ((2 * (n : ℤ) + 1) ^ 2 + 1) * (dx ^ 2 + dy ^ 2) := by ring
    have hsq3 : (2 * (n : ℤ) + 1) ^ 2 + 1 = 2 * (M : ℤ) := by rw [hM_def]; ring
    rw [hsq3] at hsq2
    linear_combination hsq1 + hsq2
  have hM_pos : (0 : ℤ) < (M : ℤ) := by dsimp [M]; positivity
  have hkm_M : (k ^ 2 + m ^ 2) * (M : ℤ) = 2 * (dx ^ 2 + dy ^ 2) :=
    mul_right_cancel₀ hM_pos.ne' (by linear_combination hnorm)
  have h1_abs : |dx| + |dy| ≤ 2 * (n : ℤ) := by
    have ha : |dx| = (dx.natAbs : ℤ) := Int.abs_eq_natAbs dx
    have hb : |dy| = (dy.natAbs : ℤ) := Int.abs_eq_natAbs dy
    omega
  have hdx_sq : dx ^ 2 + dy ^ 2 ≤ 4 * (n : ℤ) ^ 2 := by
    have h2 : dx ^ 2 + dy ^ 2 ≤ (|dx| + |dy|) ^ 2 := by
      nlinarith [sq_abs dx, sq_abs dy, abs_nonneg dx, abs_nonneg dy]
    have h3 : (|dx| + |dy|) ^ 2 ≤ (2 * (n : ℤ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1_abs 2
    linarith [show (2 * (n : ℤ)) ^ 2 = 4 * (n : ℤ) ^ 2 by ring]
  have hkm_lt : k ^ 2 + m ^ 2 ≤ 3 := by
    by_contra! hge
    have h4 : (4 : ℤ) ≤ k ^ 2 + m ^ 2 := hge
    have hle4 : 4 * (M : ℤ) ≤ (k ^ 2 + m ^ 2) * (M : ℤ) := mul_le_mul_of_nonneg_right h4 hM_pos.le
    have hM_ge : 8 * (n : ℤ) ^ 2 + 8 * (n : ℤ) + 4 = 4 * (M : ℤ) := by rw [hM_def]; ring
    have h2dx : 2 * (dx ^ 2 + dy ^ 2) ≤ 8 * (n : ℤ) ^ 2 := by linarith
    have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
    linarith
  have hk_bound : |k| ≤ 1 := by
    have hsq : k ^ 2 ≤ 3 := by linarith [sq_nonneg m]
    have : k * k ≤ 3 := by linarith [sq k]
    by_contra! hgt
    have h2 : 2 ≤ |k| := by omega
    have h4 : 4 ≤ k * k := by nlinarith [sq_abs k]
    linarith
  have hm_bound : |m| ≤ 1 := by
    have hsq : m ^ 2 ≤ 3 := by linarith [sq_nonneg k]
    have : m * m ≤ 3 := by linarith [sq m]
    by_contra! hgt
    have h2 : 2 ≤ |m| := by omega
    have h4 : 4 ≤ m * m := by nlinarith [sq_abs m]
    linarith
  have h2dx : 2 * dx = k + (2 * (n : ℤ) + 1) * m := by
    have hcomb : (dx + (2 * (n : ℤ) + 1) * dy) +
        (2 * (n : ℤ) + 1) * ((2 * (n : ℤ) + 1) * dx - dy) =
        (M : ℤ) * (k + (2 * (n : ℤ) + 1) * m) := by
      rw [hk_eq, hm_eq]; ring
    have hsimp : (dx + (2 * (n : ℤ) + 1) * dy) +
        (2 * (n : ℤ) + 1) * ((2 * (n : ℤ) + 1) * dx - dy) =
        2 * (M : ℤ) * dx := by rw [hM_def]; ring
    rw [hsimp] at hcomb
    exact mul_left_cancel₀ hM_pos.ne' (by linear_combination hcomb)
  have h2dy : 2 * dy = (2 * (n : ℤ) + 1) * k - m := by
    have hcomb : (2 * (n : ℤ) + 1) * (dx + (2 * (n : ℤ) + 1) * dy) -
        ((2 * (n : ℤ) + 1) * dx - dy) =
        (M : ℤ) * ((2 * (n : ℤ) + 1) * k - m) := by
      rw [hk_eq, hm_eq]; ring
    have hsimp : (2 * (n : ℤ) + 1) * (dx + (2 * (n : ℤ) + 1) * dy) -
        ((2 * (n : ℤ) + 1) * dx - dy) =
        2 * (M : ℤ) * dy := by rw [hM_def]; ring
    rw [hsimp] at hcomb
    exact mul_left_cancel₀ hM_pos.ne' (by linear_combination hcomb)
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
    have hk_le : -1 ≤ k ∧ k ≤ 1 := abs_le.mp hk_bound
    omega
  have hm_cases : m = -1 ∨ m = 0 ∨ m = 1 := by
    have hm_le : -1 ≤ m ∧ m ≤ 1 := abs_le.mp hm_bound
    omega
  have hdx_dy_sum_lt : 2 * |dx| + 2 * |dy| ≤ 4 * (n : ℤ) := by linarith
  have h2dx_abs : |2 * dx| = 2 * |dx| := by rw [abs_mul]; norm_num
  have h2dy_abs : |2 * dy| = 2 * |dy| := by rw [abs_mul]; norm_num
  have hkm_zero : k = 0 ∧ m = 0 := by
    rcases hk_cases with rfl | rfl | rfl <;> rcases hm_cases with hmv | hmv | hmv
    · exfalso
      rw [hmv] at h2dx h2dy
      have h1 : |2 * dx| = 2 * (n : ℤ) + 2 := by
        rw [h2dx]; have : -1 + (2 * (n : ℤ) + 1) * (-1) = -(2 * (n : ℤ) + 2) := by ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      have h2 : |2 * dy| = 2 * (n : ℤ) := by
        rw [h2dy]; have : (2 * (n : ℤ) + 1) * (-1) - (-1) = -(2 * (n : ℤ)) := by ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    · exfalso; rw [hmv] at h2dx; omega
    · exfalso
      rw [hmv] at h2dx h2dy
      have h1 : |2 * dx| = 2 * (n : ℤ) := by
        rw [h2dx]; have : -1 + (2 * (n : ℤ) + 1) * 1 = 2 * (n : ℤ) := by ring
        rw [this, abs_of_nonneg (by positivity)]
      have h2 : |2 * dy| = 2 * (n : ℤ) + 2 := by
        rw [h2dy]; have : (2 * (n : ℤ) + 1) * (-1) - 1 = -(2 * (n : ℤ) + 2) := by ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      linarith
    · exfalso; rw [hmv] at h2dy; omega
    · exact ⟨rfl, hmv⟩
    · exfalso; rw [hmv] at h2dy; omega
    · exfalso
      rw [hmv] at h2dx h2dy
      have h1 : |2 * dx| = 2 * (n : ℤ) := by
        rw [h2dx]; have : 1 + (2 * (n : ℤ) + 1) * (-1) = -(2 * (n : ℤ)) := by ring
        rw [this, abs_neg, abs_of_nonneg (by positivity)]
      have h2 : |2 * dy| = 2 * (n : ℤ) + 2 := by
        rw [h2dy]; have : (2 * (n : ℤ) + 1) * 1 - (-1) = 2 * (n : ℤ) + 2 := by ring
        rw [this, abs_of_nonneg (by positivity)]
      linarith
    · exfalso; rw [hmv] at h2dx; omega
    · exfalso
      rw [hmv] at h2dx h2dy
      have h1 : |2 * dx| = 2 * (n : ℤ) + 2 := by
        rw [h2dx]; have : 1 + (2 * (n : ℤ) + 1) * 1 = 2 * (n : ℤ) + 2 := by ring
        rw [this, abs_of_nonneg (by positivity)]
      have h2 : |2 * dy| = 2 * (n : ℤ) := by
        rw [h2dy]; have : (2 * (n : ℤ) + 1) * 1 - 1 = 2 * (n : ℤ) := by ring
        rw [this, abs_of_nonneg (by positivity)]
      linarith
  have hdx0 : dx = 0 := by rw [hkm_zero.1, hkm_zero.2] at h2dx; linarith
  have hdy0 : dy = 0 := by rw [hkm_zero.1, hkm_zero.2] at h2dy; linarith
  have hu0 : u 0 = v 0 := sub_eq_zero.mp hdx0
  have hu1 : u 1 = v 1 := sub_eq_zero.mp hdy0
  ext i; fin_cases i <;> assumption

private lemma two_dim_lee_card (n : ℕ) :
    ((Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
      fun v ↦ (v 0).natAbs + (v 1).natAbs ≤ n).card = 2 * n ^ 2 + 2 * n + 1 := by
  let Fset : Finset (Fin 2 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
      fun v ↦ (v 0).natAbs + (v 1).natAbs ≤ n
  change Fset.card = _
  have hpart : Fset =
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).biUnion fun x ↦
        (Finset.Icc (-(n : ℤ) + |x|) ((n : ℤ) - |x|)).image fun y ↦ ![x, y] := by
    ext v
    simp only [Fset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨hv, hsum⟩
      have hv0 := hv 0
      have hv1 := hv 1
      have ha0 : |v 0| = (v 0).natAbs := Int.abs_eq_natAbs (v 0)
      have ha1 : |v 1| = (v 1).natAbs := Int.abs_eq_natAbs (v 1)
      refine ⟨v 0, hv0, v 1, ?_, ?_⟩
      · omega
      · ext i; fin_cases i <;> rfl
    · rintro ⟨x, hx, y, hy, rfl⟩
      have hax : |x| = x.natAbs := Int.abs_eq_natAbs x
      have hay : |y| = y.natAbs := Int.abs_eq_natAbs y
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · exact hx
        · change -(n : ℤ) ≤ y ∧ y ≤ (n : ℤ); omega
      · change x.natAbs + y.natAbs ≤ n; omega
  rw [hpart, Finset.card_biUnion]
  · have hterm : ∀ x ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ((Finset.Icc (-(n : ℤ) + |x|) ((n : ℤ) - |x|)).image fun y ↦ ![x, y]).card =
          2 * n + 1 - 2 * x.natAbs := fun x hx ↦ by
      rw [Finset.card_image_of_injOn (fun y₁ _ y₂ _ h ↦ by simpa using congrFun h 1),
        Int.card_Icc]
      rw [Finset.mem_Icc] at hx
      have hax : |x| = x.natAbs := Int.abs_eq_natAbs x
      omega
    rw [Finset.sum_congr rfl hterm]
    have hsplit : Finset.Icc (-(n : ℤ)) (n : ℤ) =
        {0} ∪ (Finset.Icc (1 : ℤ) n).image (fun k ↦ k) ∪
          (Finset.Icc (1 : ℤ) n).image (fun k ↦ -k) := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_image]
      constructor
      · intro hx
        rcases lt_trichotomy x 0 with hneg | rfl | hpos
        · exact Or.inr ⟨-x, ⟨by omega, by omega⟩, neg_neg x⟩
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr ⟨x, ⟨by omega, by omega⟩, rfl⟩)
      · rintro ((rfl | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) <;> omega
    have hsum_pos : (∑ x ∈ Finset.Icc (1 : ℤ) n, (2 * n + 1 - 2 * x.natAbs)) =
        n * n := by
      clear hpart hterm hsplit
      induction n with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) =
            insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (1 : ℤ) (m : ℤ)) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hsub : ∀ x ∈ Finset.Icc (1 : ℤ) (m : ℤ),
            2 * (m + 1) + 1 - 2 * x.natAbs = (2 * m + 1 - 2 * x.natAbs) + 2 := fun x hx ↦ by
          rw [Finset.mem_Icc] at hx
          omega
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, ih]
        simp only [Finset.sum_const, Int.card_Icc, smul_eq_mul, Int.natAbs_natCast]
        have hcard_icc : ((m : ℤ) + 1 - 1).toNat = m := by omega
        rw [hcard_icc]
        have hzero : 2 * (m + 1) + 1 - 2 * (m + 1) = 1 := by omega
        rw [hzero]
        ring
    have hdisj0 : Disjoint ({0} : Finset ℤ) ((Finset.Icc (1 : ℤ) n).image fun k ↦ k) := by
      rw [Finset.disjoint_left]; simp
    rw [hsplit]
    have hdisj1_clean : Disjoint ({0} ∪ (Finset.Icc (1 : ℤ) n).image fun k ↦ k)
        ((Finset.Icc (1 : ℤ) n).image fun k ↦ -k) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Icc] at hz1 hz2
      rcases hz2 with ⟨k, hk, hkz⟩
      rcases hz1 with hz0 | ⟨j, hj, hjz⟩ <;> omega
    rw [Finset.sum_union hdisj1_clean, Finset.sum_union hdisj0, Finset.sum_singleton,
      Finset.sum_image (fun a _ b _ h ↦ h), Finset.sum_image (fun a _ b _ h ↦ neg_inj.mp h)]
    have hneg_eq : (∑ x ∈ Finset.Icc (1 : ℤ) n, (2 * n + 1 - 2 * (-x).natAbs)) =
        ∑ x ∈ Finset.Icc (1 : ℤ) n, (2 * n + 1 - 2 * x.natAbs) := by
      refine Finset.sum_congr rfl fun x _ ↦ by simp
    rw [hneg_eq, hsum_pos]
    simp only [Int.natAbs_zero, mul_zero, Nat.sub_zero]
    ring
  · intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    rcases Finset.mem_image.mp hv₁ with ⟨y₁, _, rfl⟩
    rcases Finset.mem_image.mp hv₂ with ⟨y₂, _, heq⟩
    exact hne (congrFun heq 0).symm

/-- **Example 4 ($d = 2$ Lee balls, positive case)**: for every `n ≥ 1`, the $2$-dimensional
Lee ball `zdLeeBall 2 n` tiles `Fin 2 → ℤ` via the perfect Lee lattice homomorphism
`φ(x, y) = x + (2n + 1) y (mod (2n^2 + 2n + 1))`. -/
theorem isAddTile_zdLeeBall_dim_two {n : ℕ} (hn : 1 ≤ n) :
    IsAddTile (zdLeeBall 2 n) := by
  let M : ℕ := 2 * n ^ 2 + 2 * n + 1
  have : NeZero M := ⟨by positivity⟩
  let φ : (Fin 2 → ℤ) →+ ZMod M :=
    { toFun := fun v ↦ (v 0 : ZMod M) + ((2 * n + 1 : ℤ) : ZMod M) * (v 1 : ZMod M),
      map_zero' := by simp,
      map_add' := fun u v ↦ by simp only [Pi.add_apply, Int.cast_add]; ring }
  let B : Set (Fin 2 → ℤ) := zdLeeBall 2 n
  let Fset : Finset (Fin 2 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
      fun v ↦ (v 0).natAbs + (v 1).natAbs ≤ n
  have hF_eq : (Fset : Set (Fin 2 → ℤ)) = B := by
    ext v
    rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_Icc, B, mem_zdLeeBall_iff, Fin.sum_univ_two]
    constructor
    · rintro ⟨_, hsum⟩; exact hsum
    · intro hsum
      refine ⟨fun i ↦ ?_, hsum⟩
      fin_cases i
      · change -(n : ℤ) ≤ v 0 ∧ v 0 ≤ (n : ℤ); omega
      · change -(n : ℤ) ≤ v 1 ∧ v 1 ≤ (n : ℤ); omega
  have hfin : B.Finite := hF_eq ▸ Fset.finite_toSet
  have hinj : Set.InjOn φ B := two_dim_lee_inj
  have hF_card : Fset.card = M := two_dim_lee_card n
  have hbij : Set.BijOn φ B (Set.univ : Set (ZMod M)) := by
    refine ⟨fun _ _ ↦ Set.mem_univ _, hinj, ?_⟩
    have hcard_img : (Fset.image φ).card = (Finset.univ : Finset (ZMod M)).card := by
      rw [Finset.card_image_of_injOn (by simpa [hF_eq] using hinj), hF_card, Finset.card_univ,
        ZMod.card M]
    have himg_univ : Fset.image φ = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Finset.card_univ, ZMod.card M] using hcard_img)
    intro y _
    have hy : y ∈ Fset.image φ := himg_univ ▸ Finset.mem_univ y
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    exact ⟨v, hF_eq ▸ Finset.mem_coe.mpr hv, rfl⟩
  have hcard : 2 ≤ B.ncard := by
    rw [← hF_eq, Set.ncard_coe_finset, hF_card]
    dsimp [M]
    nlinarith
  have huniv_tile : IsAddTilingCenterSet (Set.univ : Set (ZMod M)) ({0} : Set (ZMod M)) := by
    rw [isAddTilingCenterSet_iff]
    exact ⟨fun z ↦ ⟨0, rfl, z, trivial, zero_add z⟩,
      fun _ hc₁ _ _ _ hc₂ _ _ heq ↦ by
        rw [Set.mem_singleton_iff] at hc₁ hc₂; subst hc₁ hc₂; exact ⟨rfl, by simpa using heq⟩⟩
  exact ⟨hfin, hcard, φ ⁻¹' {0}, isAddTilingCenterSet_preimage_of_bijOn φ hbij huniv_tile⟩

/-! #### Golomb–Welch Counterexample: `zdLeeBall 3 2` Does Not Tile `ℤ^3` -/

private abbrev Vec3 := ℤ × ℤ × ℤ

private def l1Dist3 (u v : Vec3) : ℕ :=
  (u.1 - v.1).natAbs + (u.2.1 - v.2.1).natAbs + (u.2.2 - v.2.2).natAbs

private def range2 : List ℤ := [-2, -1, 0, 1, 2]

private def ball3List : List Vec3 :=
  range2.flatMap fun x ↦
    range2.flatMap fun y ↦
      range2.filterMap fun z ↦
        if x.natAbs + y.natAbs + z.natAbs ≤ 2 then some (x, y, z) else none

private def okCand (known : List Vec3) (c : Vec3) : Bool :=
  known.all fun k ↦ 5 ≤ l1Dist3 k c

private def candsFor (known : List Vec3) (p : Vec3) : List Vec3 :=
  ball3List.filterMap fun b ↦
    let c := (p.1 + b.1, p.2.1 + b.2.1, p.2.2 + b.2.2)
    if okCand known c then some c else none

private lemma mem_range2_iff {x : ℤ} : x ∈ range2 ↔ -2 ≤ x ∧ x ≤ 2 := by
  simp only [range2, List.mem_cons, List.not_mem_nil, or_false]
  omega

private lemma mem_ball3List_iff {x y z : ℤ} :
    (x, y, z) ∈ ball3List ↔ x.natAbs + y.natAbs + z.natAbs ≤ 2 := by
  simp only [ball3List, List.mem_flatMap, List.mem_filterMap, mem_range2_iff]
  constructor
  · rintro ⟨x', _, y', _, z', _, hz⟩
    split_ifs at hz with hsum
    · simp only [Option.some.injEq, Prod.mk.injEq] at hz
      rcases hz with ⟨rfl, rfl, rfl⟩
      exact hsum
  · intro hsum
    refine ⟨x, ⟨by omega, by omega⟩, y, ⟨by omega, by omega⟩, z, ⟨by omega, by omega⟩, ?_⟩
    simp [hsum]

private def branch1Check : Bool :=
  let c0 : Vec3 := (0, 0, 0)
  let c1 : Vec3 := (3, 1, 1)
  (candsFor [c0, c1] (1, -1, 1)).all fun c2 ↦
    (candsFor [c0, c1, c2] (1, 0, 2)).isEmpty ||
    (candsFor [c0, c1, c2] (2, -1, 1)).isEmpty ||
    (candsFor [c0, c1, c2] (2, 0, 2)).isEmpty ||
    (candsFor [c0, c1, c2] (1, 0, 2)).all fun c3 ↦
      (candsFor [c0, c1, c2, c3] (1, -1, 2)).isEmpty

private def branch2Check : Bool :=
  let c0 : Vec3 := (0, 0, 0)
  let c1 : Vec3 := (2, 2, 1)
  (candsFor [c0, c1] (1, 1, -1)).all fun c2 ↦
    (candsFor [c0, c1, c2] (1, 2, -1)).all fun c3 ↦
      (candsFor [c0, c1, c2, c3] (0, 2, -2)).all fun c4 ↦
        (candsFor [c0, c1, c2, c3, c4] (-1, 1, -1)).isEmpty

private lemma branch1Check_eq_true : branch1Check = true := by decide

private lemma branch2Check_eq_true : branch2Check = true := by decide

private lemma fin3ToVec3_disjoint_l1_ge_five {C : Set (Fin 3 → ℤ)}
    (hC : IsAddTilingCenterSet (zdLeeBall 3 2) C) {c₁ c₂ : Fin 3 → ℤ}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    5 ≤ (c₁ 0 - c₂ 0).natAbs + (c₁ 1 - c₂ 1).natAbs + (c₁ 2 - c₂ 2).natAbs := by
  by_contra! hle
  have huniq := (isAddTilingCenterSet_iff.mp hC).2
  let d0 : ℤ := c₁ 0 - c₂ 0
  let d1 : ℤ := c₁ 1 - c₂ 1
  let d2 : ℤ := c₁ 2 - c₂ 2
  have hsum : d0.natAbs + d1.natAbs + d2.natAbs ≤ 4 := by omega
  let s (x : ℤ) (cap : ℤ) : ℤ :=
    if 0 ≤ x then min x cap else -min (-x) cap
  let a0 : ℤ := s d0 2
  let rem0 : ℤ := 2 - a0.natAbs
  let a1 : ℤ := s d1 rem0
  let rem1 : ℤ := rem0 - a1.natAbs
  let a2 : ℤ := s d2 rem1
  let b₂ : Fin 3 → ℤ := ![a0, a1, a2]
  let b₁ : Fin 3 → ℤ := b₂ - (c₁ - c₂)
  have hb2 : b₂ ∈ zdLeeBall 3 2 := by
    rw [mem_zdLeeBall_iff, Fin.sum_univ_three]
    dsimp [b₂, a0, a1, a2, rem0, rem1, s]
    omega
  have hb1 : b₁ ∈ zdLeeBall 3 2 := by
    rw [mem_zdLeeBall_iff, Fin.sum_univ_three]
    dsimp [b₁, b₂, a0, a1, a2, rem0, rem1, s, d0, d1, d2]
    omega
  have heq : c₁ + b₁ = c₂ + b₂ := by
    ext i
    fin_cases i
    · dsimp [b₁]; ring
    · dsimp [b₁]; ring
    · dsimp [b₁]; ring
  exact hne (huniq hc₁ hb1 hc₂ hb2 heq).1

private def toVec3 (v : Fin 3 → ℤ) : Vec3 := (v 0, v 1, v 2)
private def ofVec3 (v : Vec3) : Fin 3 → ℤ := ![v.1, v.2.1, v.2.2]

private lemma ofVec3_toVec3 (v : Fin 3 → ℤ) : ofVec3 (toVec3 v) = v := by
  ext i; fin_cases i <;> rfl

private lemma exists_center_for_point {C : Set (Fin 3 → ℤ)}
    (hC : IsAddTilingCenterSet (zdLeeBall 3 2) C) (known : List Vec3)
    (hknown : ∀ k ∈ known, ofVec3 k ∈ C) (p : Vec3)
    (hfar : ∀ k ∈ known, 3 ≤ l1Dist3 k p) :
    ∃ c ∈ candsFor known p, ofVec3 c ∈ C := by
  obtain ⟨c, hc, f, hf, hcf⟩ := (isAddTilingCenterSet_iff.mp hC).1 (ofVec3 p)
  rw [mem_zdLeeBall_iff, Fin.sum_univ_three] at hf
  let b : Vec3 := (-(f 0), -(f 1), -(f 2))
  have hb_mem : b ∈ ball3List := by
    rw [mem_ball3List_iff]
    simpa [b] using hf
  have hc_eq : toVec3 c = (p.1 + b.1, p.2.1 + b.2.1, p.2.2 + b.2.2) := by
    have h0 := congrFun hcf 0
    have h1 := congrFun hcf 1
    have h2 := congrFun hcf 2
    dsimp [toVec3, ofVec3, b] at *
    ext <;> simp <;> omega
  have hok : okCand known (toVec3 c) = true := by
    rw [okCand, List.all_eq_true]
    intro k hk
    rw [decide_eq_true_iff]
    have hkc : ofVec3 k ∈ C := hknown k hk
    have hne : ofVec3 k ≠ c := by
      intro heq
      have hk_p : l1Dist3 k p ≤ 2 := by
        dsimp [l1Dist3]
        have h0 := congrFun hcf 0
        have h1 := congrFun hcf 1
        have h2 := congrFun hcf 2
        have e0 := congrFun heq 0
        have e1 := congrFun heq 1
        have e2 := congrFun heq 2
        dsimp [ofVec3] at *
        omega
      have hf3 := hfar k hk
      omega
    have h5 := fin3ToVec3_disjoint_l1_ge_five hC hkc hc hne
    simpa [l1Dist3, ofVec3, toVec3] using h5
  refine ⟨toVec3 c, ?_, by rwa [ofVec3_toVec3]⟩
  rw [candsFor, List.mem_filterMap]
  refine ⟨b, hb_mem, ?_⟩
  change (if okCand known (p.1 + b.1, p.2.1 + b.2.1, p.2.2 + b.2.2) = true
      then some (p.1 + b.1, p.2.1 + b.2.1, p.2.2 + b.2.2) else none) = some (toVec3 c)
  rw [← hc_eq, hok]
  rfl

private lemma not_isAddTile_zdLeeBall_three_two_from_branches :
    ∀ C : Set (Fin 3 → ℤ), IsAddTilingCenterSet (zdLeeBall 3 2) C →
      ofVec3 (0, 0, 0) ∈ C → ofVec3 (3, 1, 1) ∈ C ∨ ofVec3 (2, 2, 1) ∈ C → False := by
  intro C hC hc0 hc1
  rcases hc1 with hc1 | hc1
  · have hok1 : ∀ k ∈ ([(0, 0, 0), (3, 1, 1)] : List Vec3), ofVec3 k ∈ C := by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> assumption
    obtain ⟨c2, hc2_cand, hc2⟩ := exists_center_for_point hC [(0, 0, 0), (3, 1, 1)] hok1
      (1, -1, 1) (by decide)
    have hbr := branch1Check_eq_true
    dsimp [branch1Check] at hbr
    rw [List.all_eq_true] at hbr
    have hb2 := hbr c2 hc2_cand
    simp only [Bool.or_eq_true, List.isEmpty_iff] at hb2
    have hok2 : ∀ k ∈ ([(0, 0, 0), (3, 1, 1), c2] : List Vec3), ofVec3 k ∈ C := by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> assumption
    have hfar_all : 3 ≤ l1Dist3 c2 (2, -1, 1) ∧ 3 ≤ l1Dist3 c2 (2, 0, 2) := by
      have hcheck : (candsFor [(0, 0, 0), (3, 1, 1)] (1, -1, 1)).all (fun c ↦
          decide (3 ≤ l1Dist3 c (2, -1, 1) ∧ 3 ≤ l1Dist3 c (2, 0, 2))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hcheck c2 hc2_cand)
    have hno_step : ∀ p : Vec3, 3 ≤ l1Dist3 c2 p → 3 ≤ l1Dist3 (0, 0, 0) p →
        3 ≤ l1Dist3 (3, 1, 1) p →
        candsFor [(0, 0, 0), (3, 1, 1), c2] p = [] → False := by
      intro p hfc2 hf0 hf1 hE
      obtain ⟨c3, hc3, _⟩ := exists_center_for_point hC [(0, 0, 0), (3, 1, 1), c2] hok2 p
        (fun k hk ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl <;> assumption)
      rw [hE] at hc3; contradiction
    have huncov_102 : ¬ (candsFor [(0, 0, 0), (3, 1, 1), c2] (1, 0, 2)).isEmpty = true →
        3 ≤ l1Dist3 c2 (1, 0, 2) := by
      intro hne
      have hcheck : (candsFor [(0, 0, 0), (3, 1, 1)] (1, -1, 1)).all (fun c ↦
          (candsFor [(0, 0, 0), (3, 1, 1), c] (1, 0, 2)).isEmpty ||
          decide (3 ≤ l1Dist3 c (1, 0, 2))) = true := by decide
      have h0 := List.all_eq_true.mp hcheck c2 hc2_cand
      simp only [Bool.or_eq_true] at h0
      rcases h0 with hE | hD
      · exact absurd hE hne
      · exact of_decide_eq_true hD
    have hc2_cases : c2 = (1, -3, 1) ∨ c2 = (1, -2, 2) ∨ c2 = (1, -1, 3) := by
      have hcheck : (candsFor [(0, 0, 0), (3, 1, 1)] (1, -1, 1)).all (fun c ↦
          decide (c = (1, -3, 1) ∨ c = (1, -2, 2) ∨ c = (1, -1, 3))) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hcheck c2 hc2_cand)
    rcases hc2_cases with rfl | rfl | rfl
    · obtain ⟨c3, hc3_cand, hc3⟩ := exists_center_for_point hC
          [(0, 0, 0), (3, 1, 1), (1, -3, 1)] hok2 (1, 0, 2) (by decide)
      have hE4 : candsFor [(0, 0, 0), (3, 1, 1), (1, -3, 1), c3] (1, -1, 2) = [] := by
        have hcheck : (candsFor [(0, 0, 0), (3, 1, 1), (1, -3, 1)] (1, 0, 2)).all (fun u ↦
            (candsFor [(0, 0, 0), (3, 1, 1), (1, -3, 1), u] (1, -1, 2)).isEmpty) = true := by
          decide
        exact List.isEmpty_iff.mp (List.all_eq_true.mp hcheck c3 hc3_cand)
      have hok3 : ∀ k ∈ ([(0, 0, 0), (3, 1, 1), (1, -3, 1), c3] : List Vec3), ofVec3 k ∈ C := by
        intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> assumption
      have hfar3 : ∀ k ∈ ([(0, 0, 0), (3, 1, 1), (1, -3, 1), c3] : List Vec3),
          3 ≤ l1Dist3 k (1, -1, 2) := by
        have hcheck : (candsFor [(0, 0, 0), (3, 1, 1), (1, -3, 1)] (1, 0, 2)).all (fun u ↦
            decide (3 ≤ l1Dist3 u (1, -1, 2))) = true := by decide
        have hv := of_decide_eq_true (List.all_eq_true.mp hcheck c3 hc3_cand)
        intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> first | decide | exact hv
      obtain ⟨c4, hc4, _⟩ := exists_center_for_point hC
          [(0, 0, 0), (3, 1, 1), (1, -3, 1), c3] hok3 (1, -1, 2) hfar3
      rw [hE4] at hc4; contradiction
    · exact hno_step (2, -1, 1) (by decide) (by decide) (by decide) (by decide)
    · exact hno_step (2, 0, 2) (by decide) (by decide) (by decide) (by decide)
  · have hok1 : ∀ k ∈ ([(0, 0, 0), (2, 2, 1)] : List Vec3), ofVec3 k ∈ C := by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> assumption
    obtain ⟨c2, hc2_cand, hc2⟩ := exists_center_for_point hC [(0, 0, 0), (2, 2, 1)] hok1
      (1, 1, -1) (by decide)
    have hbr := branch2Check_eq_true
    dsimp [branch2Check] at hbr
    rw [List.all_eq_true] at hbr
    have hAll2 := hbr c2 hc2_cand
    rw [List.all_eq_true] at hAll2
    have hok2 : ∀ k ∈ ([(0, 0, 0), (2, 2, 1), c2] : List Vec3), ofVec3 k ∈ C := by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> assumption
    have hfar2 : ∀ k ∈ ([(0, 0, 0), (2, 2, 1), c2] : List Vec3), 3 ≤ l1Dist3 k (1, 2, -1) := by
      have hcheck : (candsFor [(0, 0, 0), (2, 2, 1)] (1, 1, -1)).all (fun u ↦
          decide (3 ≤ l1Dist3 u (1, 2, -1))) = true := by decide
      rw [List.all_eq_true] at hcheck
      have hu := of_decide_eq_true (hcheck c2 hc2_cand)
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · decide
      · decide
      · exact hu
    obtain ⟨c3, hc3_cand, hc3⟩ := exists_center_for_point hC [(0, 0, 0), (2, 2, 1), c2] hok2
      (1, 2, -1) hfar2
    have hAll3 := hAll2 c3 hc3_cand
    rw [List.all_eq_true] at hAll3
    have hok3 : ∀ k ∈ ([(0, 0, 0), (2, 2, 1), c2, c3] : List Vec3), ofVec3 k ∈ C := by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> assumption
    have hfar3 : ∀ k ∈ ([(0, 0, 0), (2, 2, 1), c2, c3] : List Vec3),
        3 ≤ l1Dist3 k (0, 2, -2) := by
      have hcheck : (candsFor [(0, 0, 0), (2, 2, 1)] (1, 1, -1)).all (fun u ↦
          (candsFor [(0, 0, 0), (2, 2, 1), u] (1, 2, -1)).all (fun v ↦
            decide (3 ≤ l1Dist3 u (0, 2, -2) ∧ 3 ≤ l1Dist3 v (0, 2, -2)))) = true := by decide
      rw [List.all_eq_true] at hcheck
      have hu := hcheck c2 hc2_cand
      rw [List.all_eq_true] at hu
      have hv := of_decide_eq_true (hu c3 hc3_cand)
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact hv.1
      · exact hv.2
    obtain ⟨c4, hc4_cand, hc4⟩ := exists_center_for_point hC [(0, 0, 0), (2, 2, 1), c2, c3] hok3
      (0, 2, -2) hfar3
    have hE4 := List.isEmpty_iff.mp (hAll3 c4 hc4_cand)
    have hok4 : ∀ k ∈ ([(0, 0, 0), (2, 2, 1), c2, c3, c4] : List Vec3), ofVec3 k ∈ C := by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hfar4 : ∀ k ∈ ([(0, 0, 0), (2, 2, 1), c2, c3, c4] : List Vec3),
        3 ≤ l1Dist3 k (-1, 1, -1) := by
      have hcheck : (candsFor [(0, 0, 0), (2, 2, 1)] (1, 1, -1)).all (fun u ↦
          (candsFor [(0, 0, 0), (2, 2, 1), u] (1, 2, -1)).all (fun v ↦
            (candsFor [(0, 0, 0), (2, 2, 1), u, v] (0, 2, -2)).all (fun w ↦
              decide (3 ≤ l1Dist3 u (-1, 1, -1) ∧ 3 ≤ l1Dist3 v (-1, 1, -1) ∧
                3 ≤ l1Dist3 w (-1, 1, -1))))) = true := by decide
      rw [List.all_eq_true] at hcheck
      have hu := hcheck c2 hc2_cand
      rw [List.all_eq_true] at hu
      have hv := hu c3 hc3_cand
      rw [List.all_eq_true] at hv
      have hw := of_decide_eq_true (hv c4 hc4_cand)
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · decide
      · decide
      · exact hw.1
      · exact hw.2.1
      · exact hw.2.2
    obtain ⟨c5, hc5, _⟩ := exists_center_for_point hC [(0, 0, 0), (2, 2, 1), c2, c3, c4] hok4
      (-1, 1, -1) hfar4
    rw [hE4] at hc5; contradiction

private lemma isAddTilingCenterSet_comp_perm {C : Set (Fin 3 → ℤ)}
    (hC : IsAddTilingCenterSet (zdLeeBall 3 2) C) (σ : Equiv.Perm (Fin 3)) :
    IsAddTilingCenterSet (zdLeeBall 3 2) ((fun v : Fin 3 → ℤ ↦ fun i ↦ v (σ i)) '' C) := by
  let e : (Fin 3 → ℤ) ≃+ (Fin 3 → ℤ) :=
    { toFun := fun v i ↦ v (σ i),
      invFun := fun v i ↦ v (σ.symm i),
      left_inv := fun v ↦ by ext i; simp,
      right_inv := fun v ↦ by ext i; simp,
      map_add' := fun _ _ ↦ rfl }
  have heB : e '' zdLeeBall 3 2 = zdLeeBall 3 2 := by
    ext v
    simp only [Set.mem_image, mem_zdLeeBall_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hsum : (∑ i : Fin 3, (e w i).natAbs) = ∑ j : Fin 3, (w j).natAbs :=
        Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)
      rwa [hsum]
    · intro hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      have hsum : (∑ i : Fin 3, (e.symm v i).natAbs) = ∑ j : Fin 3, (v j).natAbs :=
        Fintype.sum_equiv σ.symm _ _ (fun _ ↦ rfl)
      rwa [hsum]
  rw [isAddTilingCenterSet_iff] at hC ⊢
  refine ⟨fun a ↦ ?_, fun c₁ hc₁ f₁ hf₁ c₂ hc₂ f₂ hf₂ heq ↦ ?_⟩
  · obtain ⟨c, hc, f, hf, hcf⟩ := hC.1 (e.symm a)
    refine ⟨e c, Set.mem_image_of_mem _ hc, e f, heB ▸ Set.mem_image_of_mem _ hf, ?_⟩
    rw [← map_add, hcf, e.apply_symm_apply]
  · obtain ⟨c₁', hc₁', rfl⟩ := hc₁
    obtain ⟨c₂', hc₂', rfl⟩ := hc₂
    have hf₁' : e.symm f₁ ∈ zdLeeBall 3 2 := by
      rw [← heB] at hf₁
      obtain ⟨w, hw, hwf⟩ := hf₁
      simpa [← hwf] using hw
    have hf₂' : e.symm f₂ ∈ zdLeeBall 3 2 := by
      rw [← heB] at hf₂
      obtain ⟨w, hw, hwf⟩ := hf₂
      simpa [← hwf] using hw
    have hev : c₁' + e.symm f₁ = c₂' + e.symm f₂ := by
      apply e.injective
      rw [map_add, map_add, e.apply_symm_apply, e.apply_symm_apply]
      exact heq
    obtain ⟨rfl, hf_eq⟩ := hC.2 hc₁' hf₁' hc₂' hf₂' hev
    exact ⟨rfl, e.symm.injective hf_eq⟩

/-- **Golomb–Welch counterexample (Example 4 erratum)**: the $3$-dimensional Lee ball
`zdLeeBall 3 2` of radius `2` (size `25`) is **not** an additive tile of `Fin 3 → ℤ`. -/
theorem not_isAddTile_zdLeeBall_three_two : ¬ IsAddTile (zdLeeBall 3 2) := by
  rintro ⟨-, -, C₀, hC₀⟩
  obtain ⟨C, h0C, hC⟩ := hC₀.exists_zero_mem
  have h0_eq : ofVec3 (0, 0, 0) = 0 := by ext i; fin_cases i <;> rfl
  have h0_in : ofVec3 (0, 0, 0) ∈ C := h0_eq ▸ h0C
  obtain ⟨c1, hc1_cand, hc1⟩ := exists_center_for_point hC [(0, 0, 0)]
    (fun k hk ↦ (List.mem_singleton.mp hk).symm ▸ h0_in) (1, 1, 1) (by decide)
  have hmem : c1 = (1, 1, 3) ∨ c1 = (1, 2, 2) ∨ c1 = (1, 3, 1) ∨
      c1 = (2, 1, 2) ∨ c1 = (2, 2, 1) ∨ c1 = (3, 1, 1) := by
    have hcheck : (candsFor [(0, 0, 0)] (1, 1, 1)).all (fun c ↦
        decide (c = (1, 1, 3) ∨ c = (1, 2, 2) ∨ c = (1, 3, 1) ∨
          c = (2, 1, 2) ∨ c = (2, 2, 1) ∨ c = (3, 1, 1))) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hcheck c1 hc1_cand)
  have hperm_hit : ∀ σ : Equiv.Perm (Fin 3), ofVec3 (0, 0, 0) ∈
      ((fun v : Fin 3 → ℤ ↦ fun i ↦ v (σ i)) '' C) := fun σ ↦
    ⟨0, h0C, by ext i; fin_cases i <;> rfl⟩
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
    refine not_isAddTile_zdLeeBall_three_two_from_branches _
      (isAddTilingCenterSet_comp_perm hC σ) (hperm_hit σ) (Or.inl ?_)
    refine ⟨ofVec3 (1, 1, 3), hc1, ?_⟩
    ext i; fin_cases i <;> rfl
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
    refine not_isAddTile_zdLeeBall_three_two_from_branches _
      (isAddTilingCenterSet_comp_perm hC σ) (hperm_hit σ) (Or.inr ?_)
    refine ⟨ofVec3 (1, 2, 2), hc1, ?_⟩
    ext i; fin_cases i <;> rfl
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    refine not_isAddTile_zdLeeBall_three_two_from_branches _
      (isAddTilingCenterSet_comp_perm hC σ) (hperm_hit σ) (Or.inl ?_)
    refine ⟨ofVec3 (1, 3, 1), hc1, ?_⟩
    ext i; fin_cases i <;> rfl
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
    refine not_isAddTile_zdLeeBall_three_two_from_branches _
      (isAddTilingCenterSet_comp_perm hC σ) (hperm_hit σ) (Or.inr ?_)
    refine ⟨ofVec3 (2, 1, 2), hc1, ?_⟩
    ext i; fin_cases i <;> rfl
  · exact not_isAddTile_zdLeeBall_three_two_from_branches C hC h0_in (Or.inr hc1)
  · exact not_isAddTile_zdLeeBall_three_two_from_branches C hC h0_in (Or.inl hc1)

/-- Multiplicative `Group.cayleyBall` form of the Golomb–Welch counterexample: the Cayley ball of
radius `2` in `Multiplicative (Fin 3 → ℤ)` with respect to the standard basis generators
`zdStdGenSet 3` is **not** a tile (`¬ IsTile (Group.cayleyBall (zdStdGenSet 3) 2)`). -/
theorem not_isTile_cayleyBall_zd_three_two :
    ¬ IsTile (Group.cayleyBall (zdStdGenSet 3) 2) := by
  rw [← image_zdLeeBall_eq_cayleyBall, ← isAddTile_iff_isTile_multiplicative]
  exact not_isAddTile_zdLeeBall_three_two

/-- Direct `Group.wordLength` form of the Golomb–Welch counterexample: the closed word-length ball
of radius `2` in `Multiplicative (Fin 3 → ℤ)` with respect to the standard positive basis
`{Multiplicative.ofAdd (Pi.single i 1) | i : Fin 3}` is **not** a tile. -/
theorem not_isTile_wordLength_ball_zd_three_two :
    ¬ IsTile {g : Multiplicative (Fin 3 → ℤ) |
      Group.wordLength
        (Set.range fun i : Fin 3 ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))) g ≤ 2} := by
  have hball : {g : Multiplicative (Fin 3 → ℤ) |
      Group.wordLength
        (Set.range fun i : Fin 3 ↦ Multiplicative.ofAdd (Pi.single i (1 : ℤ))) g ≤ 2} =
      Group.cayleyBall (zdStdGenSet 3) 2 := by
    ext g
    exact mem_cayleyBall_zdStdGenSet_iff_wordLength.symm
  rw [hball]
  exact not_isTile_cayleyBall_zd_three_two

end ZDBoxesAndLeeBalls

end Papers.arxiv_2309_02607

end
