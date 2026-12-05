module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Papers.arxiv_2301_13203.LeibnizStructure

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Lie.Derivation.Solvable
import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
import TauCeti.Algebra.Lie.LeviDecomposition.Solvable
import TauCeti.Algebra.Lie.SemiDirect.Basic
import TauCeti.Algebra.Lie.Solvable.Derived

/-!
# Levi Decomposition, Nilpotency, and Nilradical of Leibniz Algebras

Formalization of the second part of Section 2 (`\label{section2}`, lines 190--225) of Zhiqi Chen,
Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v1`), proved in Lean with standard axioms.

## Main declarations

- `exists_leviDecomposition_leibniz`: Barnes's Levi decomposition for finite-dimensional left
  Leibniz algebras in characteristic zero into a semisimple Lie subalgebra and `leibnizRadical`.
- `ParenWord`, `ParenWord.eval`, `IsNilpotentLeibniz`: parenthesized bracket words of length
  `n ≥ 1` and general nilpotency of left Leibniz rings.
- `leftPowerSeries`, `fullPowerSeries`, `leftPowerSeries_eq_fullPowerSeries`,
  `isNilpotentLeibniz_iff_exists_fullPowerSeries_eq_bot`: Feldvoss's characterization of
  nilpotent left Leibniz algebras via `^{k} L = L_k`.
- `idealLeftPowerSeries`, `IsNilpotentIdeal`, `isLeibnizIdeal_idealLeftPowerSeries`,
  `isNilpotentIdeal_sup`, `leibnizNilradical`, `isNilpotentIdeal_leibnizNilradical`,
  `leibnizNilradical_le_leibnizRadical`, `idealCenter`, `exists_mem_idealCenter_ne_zero`:
  nilpotent two-sided ideals, the nilradical `N(L)`, containment in `leibnizRadical`, and
  nonvanishing center inside nonzero nilpotent two-sided ideals.
- `leibnizProduct_leibnizRadical_top_le_leibnizNilradical`,
  `leibnizProduct_top_leibnizRadical_le_leibnizNilradical`: Towers's theorem that
  `Rad(L) · L ≤ N(L)` and `L · Rad(L) ≤ N(L)` in characteristic zero.

## Source correspondence

- `main.tex`, `\label{levi}` (Theorem 2.5, Barnes 2012):
  `exists_leviDecomposition_leibniz`.
- `main.tex`, `\label{nilpotent}` (Definition 2.6):
  `ParenWord`, `ParenWord.eval`, `IsNilpotentLeibniz`.
- `main.tex`, `\label{nil}` (Theorem 2.7, Feldvoss 2019):
  `leftPowerSeries`, `fullPowerSeries`, `leftPowerSeries_eq_fullPowerSeries`,
  `isNilpotentLeibniz_iff_exists_fullPowerSeries_eq_bot`.
- `main.tex`, nilradical & Proposition 2.8 (Towers 2021):
  `idealLeftPowerSeries`, `IsNilpotentIdeal`, `isLeibnizIdeal_idealLeftPowerSeries`,
  `isNilpotentIdeal_sup`, `leibnizNilradical`, `isNilpotentIdeal_leibnizNilradical`,
  `leibnizNilradical_le_leibnizRadical`, `idealCenter`, `exists_mem_idealCenter_ne_zero`,
  `leibnizProduct_leibnizRadical_top_le_leibnizNilradical`,
  `leibnizProduct_top_leibnizRadical_le_leibnizNilradical`.

## Formalization Notes

None in Section 2 (finite-dimensionality hypotheses implicit in the paper's ambient convention
are stated explicitly on the nilradical and Towers theorems).
-/

@[expose] public section

namespace Papers.arxiv_2301_13203

universe u v

/-! ### 1. Barnes's Levi decomposition for finite-dimensional Leibniz algebras -/

/-- **Levi decomposition for left Leibniz algebras** (Barnes 2012): over a field `K` of
characteristic zero, every finite-dimensional left Leibniz `K`-algebra `L` admits a complement `S`
to `leibnizRadical K L` which is a Leibniz subalgebra, has vanishing diagonal brackets (hence is
a Lie algebra under `IsLeibnizSubalgebra.toLieRing` and `IsLeibnizSubalgebra.toLieAlgebra`), and
is semisimple as a `K`-Lie algebra. -/
theorem exists_leviDecomposition_leibniz (K L : Type*) [Field K] [CharZero K]
    [LeftLeibnizRing L] [LeftLeibnizAlgebra K L] [FiniteDimensional K L] :
    ∃ (S : Submodule K L) (hS : IsLeibnizSubalgebra K S) (hLie : ∀ x ∈ S, ⁅x, x⁆ = 0),
      let _ := hS.toLieRing hLie
      let _ := hS.toLieAlgebra hLie
      IsCompl S (leibnizRadical K L) ∧ LieAlgebra.IsSemisimple K S := by
  let Lbar := LeftLeibnizAlgebra.Liezation K L
  let π := LeftLeibnizAlgebra.mkLiezation K L
  have hπ_surj : Function.Surjective π := LeftLeibnizAlgebra.mkLiezation_surjective K L
  obtain ⟨Sbar, hSbar⟩ := TauCeti.exists_leviComplement K Lbar
  have hSbar_killing : LieAlgebra.IsKilling K Sbar :=
    LieAlgebra.isKilling_of_equiv ((LieAlgebra.radical K Lbar).quotientEquivOfIsCompl Sbar hSbar)
  let P : Submodule K L := Sbar.toSubmodule.comap π.toLinearMap
  have hP_sub : IsLeibnizSubalgebra K P := fun x hx y hy ↦ by
    change π ⁅x, y⁆ ∈ Sbar; rw [π.map_lie]; exact Sbar.lie_mem hx hy
  let kerL : Submodule K L := LeftLeibnizAlgebra.leibnizKernel K L
  have hker_le_P : kerL ≤ P := fun a ha ↦ by
    change π a ∈ Sbar
    rw [LeftLeibnizAlgebra.mkLiezation_eq_zero_iff.mpr ha]
    exact Sbar.zero_mem
  have hπ_P_surj : ∀ s : Sbar, ∃ p : P, π p = (s : Lbar) := fun s ↦ by
    obtain ⟨x, hx⟩ := hπ_surj s
    exact ⟨⟨x, show π x ∈ Sbar by rw [hx]; exact s.2⟩, hx⟩
  let liftS : Sbar → P := fun s ↦ Classical.choose (hπ_P_surj s)
  have hliftS : ∀ s : Sbar, π (liftS s : L) = (s : Lbar) :=
    fun s ↦ Classical.choose_spec (hπ_P_surj s)
  -- Left multiplication descends along `π : L → Lbar` to a `K`-Lie module action of `Sbar` on `P`.
  let _instLRMP : LieRingModule Sbar P :=
    { bracket := fun s p ↦ ⟨⁅(liftS s : L), (p : L)⁆, hP_sub _ (liftS s).2 _ p.2⟩
      add_lie := fun s₁ s₂ p ↦ Subtype.ext <| by
        have hs12 : (liftS (s₁ + s₂) : L) - ((liftS s₁ : L) + (liftS s₂ : L)) ∈ kerL := by
          rw [← LeftLeibnizAlgebra.mkLiezation_eq_zero_iff]
          change π ((liftS (s₁ + s₂) : L) - ((liftS s₁ : L) + (liftS s₂ : L))) = 0
          rw [map_sub, map_add, hliftS (s₁ + s₂), hliftS s₁, hliftS s₂]
          simp
        have h0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hs12 (p : L)
        rw [LeftLeibnizRing.sub_lie, LeftLeibnizRing.add_lie, sub_eq_zero] at h0
        exact h0
      lie_add := fun s p₁ p₂ ↦ Subtype.ext (LeftLeibnizRing.lie_add _ _ _)
      leibniz_lie := fun s₁ s₂ p ↦ Subtype.ext <| by
        have hs12 : (liftS ⁅s₁, s₂⁆ : L) - ⁅(liftS s₁ : L), (liftS s₂ : L)⁆ ∈ kerL := by
          rw [← LeftLeibnizAlgebra.mkLiezation_eq_zero_iff]
          change π ((liftS ⁅s₁, s₂⁆ : L) - ⁅(liftS s₁ : L), (liftS s₂ : L)⁆) = 0
          rw [map_sub, π.map_lie, hliftS ⁅s₁, s₂⁆, hliftS s₁, hliftS s₂]
          simp
        have h0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hs12 (p : L)
        rw [LeftLeibnizRing.sub_lie, sub_eq_zero] at h0
        change ⁅(liftS s₁ : L), ⁅(liftS s₂ : L), (p : L)⁆⁆ =
          ⁅(liftS ⁅s₁, s₂⁆ : L), (p : L)⁆ + ⁅(liftS s₂ : L), ⁅(liftS s₁ : L), (p : L)⁆⁆
        rw [h0, LeftLeibnizRing.leibniz_lie] }
  have hact_eq : ∀ (x : L) (hx : π x ∈ Sbar) (p : P),
      (@Bracket.bracket Sbar P _instLRMP.toBracket ⟨π x, hx⟩ p : L) = ⁅x, (p : L)⁆ := by
    intro x hx p
    have hdiff : (liftS ⟨π x, hx⟩ : L) - x ∈ kerL := by
      rw [← LeftLeibnizAlgebra.mkLiezation_eq_zero_iff]
      change π ((liftS ⟨π x, hx⟩ : L) - x) = 0
      rw [map_sub, hliftS ⟨π x, hx⟩, sub_self]
    have h0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hdiff (p : L)
    rw [LeftLeibnizRing.sub_lie, sub_eq_zero] at h0
    exact h0
  let _instLMP : LieModule K Sbar P :=
    { smul_lie := fun c s p ↦ Subtype.ext <| by
        obtain ⟨x, hx⟩ := hπ_P_surj s
        have hx' : π (c • (x : L)) ∈ Sbar := by rw [map_smul, hx]; exact Sbar.smul_mem c s.2
        have h1 : (⟨π (c • (x : L)), hx'⟩ : Sbar) = c • s :=
          Subtype.ext <| show π (c • (x : L)) = c • (s : Lbar) by rw [map_smul, hx]
        have h2 : (⟨π (x : L), by rw [hx]; exact s.2⟩ : Sbar) = s := Subtype.ext hx
        change (@Bracket.bracket Sbar P _instLRMP.toBracket (c • s) p : L) =
          c • (@Bracket.bracket Sbar P _instLRMP.toBracket s p : L)
        rw [← h1, hact_eq (c • (x : L)) hx' p, LeftLeibnizAlgebra.smul_lie,
          ← hact_eq (x : L) (by rw [hx]; exact s.2) p, h2]
      lie_smul := fun c s p ↦ Subtype.ext (LeftLeibnizAlgebra.lie_smul c _ _) }
  let I_P : LieSubmodule K Sbar P :=
    { kerL.comap P.subtype with
      lie_mem := fun {s p} hp ↦ by
        obtain ⟨x, hx⟩ := hπ_P_surj s
        have hxs : (⟨π (x : L), by rw [hx]; exact s.2⟩ : Sbar) = s := Subtype.ext hx
        change (@Bracket.bracket Sbar P _instLRMP.toBracket s p : L) ∈ kerL
        rw [← hxs, hact_eq (x : L) (by rw [hx]; exact s.2) p]
        exact (isLeibnizIdeal_leibnizKernel).lie_mem_right x.1 hp }
  obtain ⟨S_P, hS_P⟩ := TauCeti.exists_isCompl_of_isKilling (K := K) (L := Sbar) (M := P) I_P
  let S : Submodule K L := S_P.toSubmodule.map P.subtype
  have hS_sub_P : S ≤ P := by
    rintro _ ⟨p, _, rfl⟩; exact p.2
  have hS_sub_S_P : ∀ {y : L} (hy : y ∈ S), (⟨y, hS_sub_P hy⟩ : P) ∈ S_P := by
    intro y hy
    rcases (Submodule.mem_map.mp hy) with ⟨p, hp, hpy⟩
    have hpeq : (⟨y, hS_sub_P hy⟩ : P) = p := Subtype.ext hpy.symm
    rwa [hpeq]
  have hS_disj_ker : Disjoint S kerL := by
    rw [Submodule.disjoint_def]
    intro y hyS hyker
    have hySP : (⟨y, hS_sub_P hyS⟩ : P) ∈ S_P := hS_sub_S_P hyS
    have hyIP : (⟨y, hS_sub_P hyS⟩ : P) ∈ I_P := hyker
    have hbot : (⟨y, hS_sub_P hyS⟩ : P) ∈ I_P ⊓ S_P := ⟨hyIP, hySP⟩
    rw [hS_P.inf_eq_bot, LieSubmodule.mem_bot] at hbot
    exact congrArg Subtype.val hbot
  have hS_sup_ker : S ⊔ kerL = P := by
    refine le_antisymm (sup_le hS_sub_P hker_le_P) fun p hp ↦ ?_
    have htop : (⟨p, hp⟩ : P) ∈ I_P ⊔ S_P := by rw [hS_P.sup_eq_top]; exact LieSubmodule.mem_top _
    rcases (LieSubmodule.mem_sup I_P S_P ⟨p, hp⟩).mp htop with ⟨u, huI, v, hvS, huv⟩
    have huv' : (u : L) + (v : L) = p := congrArg Subtype.val huv
    rw [← huv', add_comm]
    exact Submodule.add_mem_sup ⟨v, hvS, rfl⟩ huI
  have hS_sub : IsLeibnizSubalgebra K S := by
    intro x hx y hy
    have hxyP : ⁅x, y⁆ ∈ P := hP_sub x (hS_sub_P hx) y (hS_sub_P hy)
    have hxy_act : (⟨⁅x, y⁆, hxyP⟩ : P) = ⁅(⟨π x, hS_sub_P hx⟩ : Sbar), ⟨y, hS_sub_P hy⟩⁆ :=
      Subtype.ext (hact_eq x (hS_sub_P hx) ⟨y, hS_sub_P hy⟩).symm
    exact ⟨⟨⁅x, y⁆, hxyP⟩, hxy_act ▸ S_P.lie_mem (hS_sub_S_P hy), rfl⟩
  have hS_lie : ∀ x ∈ S, ⁅x, x⁆ = 0 := fun x hx ↦
    (Submodule.disjoint_def.mp hS_disj_ker) _ (hS_sub x hx x hx)
      (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel x)
  let _instLieS := hS_sub.toLieRing hS_lie
  let _instLieAlgS := hS_sub.toLieAlgebra hS_lie
  -- `π` restricts to a bijective Lie homomorphism `S →ₗ⁅K⁆ Sbar`, so `S` is Killing.
  let φ : S →ₗ⁅K⁆ Sbar :=
    { toFun := fun x ↦ ⟨π x.1, hS_sub_P x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add π x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_smul π c x.1)
      map_lie' := fun {x y} ↦ Subtype.ext (π.map_lie x.1 y.1) }
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun x₁ x₂ h ↦ Subtype.ext <| sub_eq_zero.mp ?_, fun s ↦ ?_⟩
    · have hker_sub : x₁.1 - x₂.1 ∈ kerL := by
        rw [← LeftLeibnizAlgebra.mkLiezation_eq_zero_iff]
        change π (x₁.1 - x₂.1) = 0
        rw [map_sub, sub_eq_zero]
        exact congrArg Subtype.val h
      exact Submodule.disjoint_def.mp hS_disj_ker _ (S.sub_mem x₁.2 x₂.2) hker_sub
    · have hp_sup : (liftS s : L) ∈ S ⊔ kerL := by rw [hS_sup_ker]; exact (liftS s).2
      rcases Submodule.mem_sup.mp hp_sup with ⟨y, hyS, u, huKer, hyu⟩
      refine ⟨⟨y, hyS⟩, Subtype.ext ?_⟩
      change π y = (s : Lbar)
      have h1 : π y + π u = π (liftS s : L) := by rw [← map_add, hyu]
      rw [LeftLeibnizAlgebra.mkLiezation_eq_zero_iff.mpr huKer, add_zero] at h1
      exact h1.trans (hliftS s)
  let e : S ≃ₗ⁅K⁆ Sbar := LieEquiv.ofBijective φ hφ_bij
  have hS_killing : LieAlgebra.IsKilling K S := LieAlgebra.isKilling_of_equiv e.symm
  have _instFinS : Module.Finite K S := inferInstance
  have hS_ss : LieAlgebra.IsSemisimple K S := inferInstance
  have hcompl : IsCompl S (leibnizRadical K L) := by
    rw [leibnizRadical_eq_comap_radical_liezation]
    constructor
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro x ⟨hxS, hxR⟩
      change x ∈ S at hxS
      change π x ∈ LieAlgebra.radical K Lbar at hxR
      have hxSbar : π x ∈ Sbar := hS_sub_P hxS
      have hdisj : (LieAlgebra.radical K Lbar).toSubmodule ⊓ Sbar.toSubmodule = ⊥ :=
        hSbar.disjoint.eq_bot
      have hx0 : π x = 0 := by
        rw [← Submodule.mem_bot K, ← hdisj]
        exact ⟨hxR, hxSbar⟩
      exact Submodule.disjoint_def.mp hS_disj_ker x hxS
        (LeftLeibnizAlgebra.mkLiezation_eq_zero_iff.mp hx0)
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro x
      have htop : π x ∈ Sbar.toSubmodule ⊔ (LieAlgebra.radical K Lbar).toSubmodule := by
        rw [hSbar.symm.codisjoint.eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp htop with ⟨s, hs, r, hr, hsr⟩
      have hp_sup : (liftS ⟨s, hs⟩ : L) ∈ S ⊔ kerL := by
        rw [hS_sup_ker]; exact (liftS ⟨s, hs⟩).2
      rcases Submodule.mem_sup.mp hp_sup with ⟨y, hyS, u, huKer, hyu⟩
      have hx_sub : x - y ∈ (LieAlgebra.radical K Lbar).toSubmodule.comap π.toLinearMap := by
        rw [Submodule.mem_comap, LieSubmodule.mem_toSubmodule]
        change π (x - y) ∈ LieAlgebra.radical K Lbar
        have hπy : π y = s := by
          have h1 : π y + π u = π (liftS ⟨s, hs⟩ : L) := by rw [← map_add, hyu]
          rw [LeftLeibnizAlgebra.mkLiezation_eq_zero_iff.mpr huKer, add_zero] at h1
          exact h1.trans (hliftS ⟨s, hs⟩)
        rw [map_sub, hπy, ← hsr, add_sub_cancel_left]
        exact hr
      exact Submodule.mem_sup.mpr ⟨y, hyS, x - y, hx_sub, add_sub_cancel y x⟩
  exact ⟨S, hS_sub, hS_lie, hcompl, hS_ss⟩

/-! ### 2. Parenthesized words, power series, and Feldvoss's nilpotency theorem -/

/-- Parenthesized non-associative bracket words in `L` of length `n`. -/
inductive ParenWord (L : Type u) : ℕ → Type u
  /-- Single element word of length `1`. -/
  | leaf : L → ParenWord L 1
  /-- Bracket product of two parenthesized words of lengths `i` and `j`, giving length `i + j`. -/
  | mul {i j : ℕ} : ParenWord L i → ParenWord L j → ParenWord L (i + j)

namespace ParenWord

/-- Evaluates a parenthesized word in any type equipped with a bracket. -/
def eval {L : Type u} [Bracket L L] : ∀ {n : ℕ}, ParenWord L n → L
  | _, leaf x => x
  | _, mul w₁ w₂ => ⁅w₁.eval, w₂.eval⁆

@[simp, grind =] theorem eval_leaf {L : Type u} [Bracket L L] (x : L) :
    (leaf x).eval = x := rfl

@[simp, grind =] theorem eval_mul {L : Type u} [Bracket L L] {i j : ℕ}
    (w₁ : ParenWord L i) (w₂ : ParenWord L j) :
    (mul w₁ w₂).eval = ⁅w₁.eval, w₂.eval⁆ := rfl

/-- Left-associated evaluation of a `ParenWord L n` for `n ≥ 1` has no length-`0` subwords. -/
theorem one_le_length {L : Type u} : ∀ {n : ℕ}, ParenWord L n → 1 ≤ n
  | _, leaf _ => le_rfl
  | _, mul w₁ _ => Nat.le_add_right_of_le w₁.one_le_length

end ParenWord

/-- A left Leibniz ring `L` is *nilpotent* if there exists `n ≥ 1` such that every parenthesized
product of `n` elements in `L` evaluates to `0`. -/
def IsNilpotentLeibniz (L : Type u) [LeftLeibnizRing L] : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∀ w : ParenWord L n, w.eval = 0

@[simp, grind =] theorem isNilpotentLeibniz_iff (L : Type u) [LeftLeibnizRing L] :
    IsNilpotentLeibniz L ↔ ∃ n : ℕ, 1 ≤ n ∧ ∀ w : ParenWord L n, w.eval = 0 := Iff.rfl

section PowerSeries

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Left-associated lower central power series `^{k} L` (`k ≥ 1`), with `^{0} L = ^{1} L = ⊤` and
`^{k+2} L = ⊤ · ^{k+1} L`. -/
def leftPowerSeries : ℕ → Submodule R L
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => leibnizProduct R ⊤ (leftPowerSeries (k + 1))

/-- Full (all-associations) lower central power series `L_k` (`k ≥ 1`), with `L_0 = L_1 = ⊤` and
`L_{k+2} = ⨆ i ∈ Finset.Ico 1 (k + 2), L_i · L_{k + 2 - i}`. -/
def fullPowerSeries : ℕ → Submodule R L
  | 0 => ⊤
  | 1 => ⊤
  | k + 2 => ⨆ (i : Fin (k + 1)),
      leibnizProduct R (fullPowerSeries (i.1 + 1)) (fullPowerSeries (k + 1 - i.1))
termination_by n => n
decreasing_by all_goals omega

@[simp] theorem leftPowerSeries_zero : leftPowerSeries R L 0 = ⊤ := rfl
@[simp] theorem leftPowerSeries_one : leftPowerSeries R L 1 = ⊤ := rfl
@[simp] theorem leftPowerSeries_succ_succ (k : ℕ) :
    leftPowerSeries R L (k + 2) = leibnizProduct R ⊤ (leftPowerSeries R L (k + 1)) := rfl

@[simp] theorem fullPowerSeries_zero : fullPowerSeries R L 0 = ⊤ := by rw [fullPowerSeries]
@[simp] theorem fullPowerSeries_one : fullPowerSeries R L 1 = ⊤ := by rw [fullPowerSeries]
theorem fullPowerSeries_succ_succ (k : ℕ) :
    fullPowerSeries R L (k + 2) = ⨆ (i : Fin (k + 1)),
      leibnizProduct R (fullPowerSeries R L (i.1 + 1)) (fullPowerSeries R L (k + 1 - i.1)) := by
  rw [fullPowerSeries]

theorem fullPowerSeries_succ_succ_ico (k : ℕ) :
    fullPowerSeries R L (k + 2) = ⨆ i ∈ Finset.Ico 1 (k + 2),
      leibnizProduct R (fullPowerSeries R L i) (fullPowerSeries R L (k + 2 - i)) := by
  rw [fullPowerSeries_succ_succ]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
  · refine le_iSup_of_le (i.1 + 1) (le_iSup_of_le (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) ?_)
    have hsub : k + 2 - (i.1 + 1) = k + 1 - i.1 := by omega
    rw [hsub]
  · rw [Finset.mem_Ico] at hi
    refine le_iSup_of_le ⟨i - 1, by omega⟩ ?_
    have h1 : i - 1 + 1 = i := by omega
    have h2 : k + 1 - (i - 1) = k + 2 - i := by omega
    rw [h1, h2]

variable {R L}

theorem leftPowerSeries_succ_le : ∀ k : ℕ, leftPowerSeries R L (k + 1) ≤ leftPowerSeries R L k
  | 0 => le_rfl
  | 1 => le_top
  | k + 2 => leibnizProduct_mono le_rfl (leftPowerSeries_succ_le (k + 1))

theorem leftPowerSeries_antitone : Antitone (leftPowerSeries R L) :=
  antitone_nat_of_succ_le leftPowerSeries_succ_le

/-- Key Leibniz derivation inclusion: `(leftPowerSeries R L i) · (leftPowerSeries R L j) ≤
leftPowerSeries R L (i + j)` for all `i ≥ 1` and `j ≥ 1`. -/
theorem leibnizProduct_leftPowerSeries_le :
    ∀ (i j : ℕ), 1 ≤ i → 1 ≤ j →
      leibnizProduct R (leftPowerSeries R L i) (leftPowerSeries R L j) ≤
        leftPowerSeries R L (i + j)
  | 0, _, hi, _ => absurd hi (by omega)
  | 1, 0, _, hj => absurd hj (by omega)
  | 1, j + 1, _, _ => by
    rw [leftPowerSeries_one, Nat.add_comm 1 (j + 1)]
    exact le_rfl
  | i + 2, j, _, hj => by
    have ih₁ := leibnizProduct_leftPowerSeries_le (i + 1) (j + 1) (by omega) (by omega)
    have ih₂ := leibnizProduct_leftPowerSeries_le (i + 1) j (by omega) hj
    rw [leftPowerSeries_succ_succ, leibnizProduct_le_iff]
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, _, v, hv, rfl⟩
      rw [eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie u v y).symm]
      have h1 : ⁅u, ⁅v, y⁆⁆ ∈ leftPowerSeries R L (i + 2 + j) := by
        have hvy : ⁅v, y⁆ ∈ leftPowerSeries R L (i + 1 + j) := ih₂ (lie_mem_leibnizProduct hv hy)
        have hstep : ⁅u, ⁅v, y⁆⁆ ∈ leibnizProduct R ⊤ (leftPowerSeries R L (i + 1 + j)) :=
          lie_mem_leibnizProduct Submodule.mem_top hvy
        have heq : i + 2 + j = (i + j) + 2 := by omega
        have heq1 : i + 1 + j = (i + j) + 1 := by omega
        rw [heq, leftPowerSeries_succ_succ, ← heq1]
        exact hstep
      have h2 : ⁅v, ⁅u, y⁆⁆ ∈ leftPowerSeries R L (i + 2 + j) := by
        have huy : ⁅u, y⁆ ∈ leftPowerSeries R L (j + 1) := by
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [leftPowerSeries_succ_succ]
          exact lie_mem_leibnizProduct Submodule.mem_top hy
        have heq : i + 1 + (j + 1) = i + 2 + j := by omega
        rw [← heq]
        exact ih₁ (lie_mem_leibnizProduct hv huy)
      exact sub_mem h1 h2
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha

/-- In a left Leibniz algebra, `leftPowerSeries R L k` is a two-sided ideal for all `k`. -/
theorem isLeibnizIdeal_leftPowerSeries : ∀ k : ℕ, IsLeibnizIdeal R (leftPowerSeries R L k)
  | 0 => isLeibnizIdeal_top
  | 1 => isLeibnizIdeal_top
  | k + 2 => by
    have ih := isLeibnizIdeal_leftPowerSeries (k + 1)
    intro x z hz
    rw [leftPowerSeries_succ_succ]
    refine ⟨lie_mem_leibnizProduct Submodule.mem_top (leftPowerSeries_succ_le (k + 1) hz), ?_⟩
    rw [leftPowerSeries_succ_succ] at hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, _, v, hv, rfl⟩
      rw [eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie u v x).symm]
      refine sub_mem (lie_mem_leibnizProduct Submodule.mem_top (ih.lie_mem_left hv x)) ?_
      have hle := leibnizProduct_leftPowerSeries_le (R := R) (L := L) (k + 1) 1 (by omega) le_rfl
      rw [leftPowerSeries_one, leftPowerSeries_succ_succ] at hle
      exact hle (lie_mem_leibnizProduct hv Submodule.mem_top)
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha

/-- **Feldvoss's characterization (part 1, Theorem 2.7)**: in every left Leibniz algebra, the
left-associated power series equals the full power series, `^{k} L = L_k`, for all `k ≥ 1`. -/
theorem leftPowerSeries_eq_fullPowerSeries :
    ∀ k : ℕ, 1 ≤ k → leftPowerSeries R L k = fullPowerSeries R L k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by rw [leftPowerSeries_one, fullPowerSeries_one]
  | k + 2, _ => by
    apply le_antisymm
    · rw [leftPowerSeries_succ_succ, fullPowerSeries_succ_succ]
      refine le_iSup_of_le ⟨0, by omega⟩ ?_
      simp only [Nat.zero_add, Nat.sub_zero, fullPowerSeries_one]
      rw [← leftPowerSeries_eq_fullPowerSeries (k + 1) (by omega)]
    · rw [fullPowerSeries_succ_succ]
      refine iSup_le fun i ↦ ?_
      rw [← leftPowerSeries_eq_fullPowerSeries (i.1 + 1) (by omega),
        ← leftPowerSeries_eq_fullPowerSeries (k + 1 - i.1) (by omega)]
      have heq : (i.1 + 1) + (k + 1 - i.1) = k + 2 := by omega
      simpa [heq] using leibnizProduct_leftPowerSeries_le (i.1 + 1) (k + 1 - i.1)
        (by omega) (by omega)

/-- Every parenthesized word of length `n` evaluates into `fullPowerSeries R L n`. -/
theorem eval_mem_fullPowerSeries :
    ∀ {n : ℕ} (w : ParenWord L n), w.eval ∈ fullPowerSeries R L n
  | _, .leaf _ => by rw [fullPowerSeries_one]; exact Submodule.mem_top
  | _, .mul (i := i) (j := j) w₁ w₂ => by
    have hi : 1 ≤ i := w₁.one_le_length
    have hj : 1 ≤ j := w₂.one_le_length
    obtain ⟨m, hm⟩ : ∃ m : ℕ, i + j = m + 2 := ⟨i + j - 2, by omega⟩
    rw [ParenWord.eval_mul]
    have hmem : ⁅w₁.eval, w₂.eval⁆ ∈ fullPowerSeries R L (m + 2) := by
      rw [fullPowerSeries_succ_succ]
      refine Submodule.mem_iSup_of_mem ⟨i - 1, by omega⟩ ?_
      have h1 : i - 1 + 1 = i := by omega
      have h2 : m + 1 - (i - 1) = j := by omega
      rw [h1, h2]
      exact lie_mem_leibnizProduct (eval_mem_fullPowerSeries w₁) (eval_mem_fullPowerSeries w₂)
    exact hm ▸ hmem

private theorem eval_cast {n m : ℕ} (h : n = m) (w : ParenWord L n) :
    (h ▸ w : ParenWord L m).eval = w.eval := by
  subst h; rfl

/-- Every element of `fullPowerSeries R L n` is an `R`-linear combination of evaluations of
`ParenWord L n` for `n ≥ 1`. -/
theorem fullPowerSeries_le_span_eval :
    ∀ n : ℕ, 1 ≤ n →
      fullPowerSeries R L n ≤ Submodule.span R { z : L | ∃ w : ParenWord L n, w.eval = z }
  | 0, hn => absurd hn (by omega)
  | 1, _ => fun z _ ↦ Submodule.subset_span ⟨.leaf z, rfl⟩
  | k + 2, _ => by
    rw [fullPowerSeries_succ_succ]
    refine iSup_le fun i ↦ ?_
    have ih₁ := fullPowerSeries_le_span_eval (i.1 + 1) (by omega)
    have ih₂ := fullPowerSeries_le_span_eval (k + 1 - i.1) (by omega)
    rw [leibnizProduct_le_iff]
    intro x hx y hy
    have hx' := ih₁ hx
    have hy' := ih₂ hy
    clear ih₁ ih₂ hx hy
    have hxy : ⁅x, y⁆ ∈ Submodule.span R { z : L | ∃ w : ParenWord L (k + 2), w.eval = z } := by
      induction hx' using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨w₁, rfl⟩
        induction hy' using Submodule.span_induction with
        | mem _ h' =>
          rcases h' with ⟨w₂, rfl⟩
          have heq : (i.1 + 1) + (k + 1 - i.1) = k + 2 := by omega
          exact Submodule.subset_span
            ⟨heq ▸ ParenWord.mul w₁ w₂, eval_cast heq (ParenWord.mul w₁ w₂)⟩
        | zero => simp
        | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact add_mem ha hb
        | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb
      | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
    exact hxy
termination_by n _ => n
decreasing_by all_goals omega

/-- **Feldvoss's characterization (part 2, Theorem 2.7)**: a left Leibniz `R`-algebra `L` is
nilpotent (`IsNilpotentLeibniz L`) if and only if `fullPowerSeries R L n = ⊥` for some `n ≥ 1`. -/
theorem isNilpotentLeibniz_iff_exists_fullPowerSeries_eq_bot :
    IsNilpotentLeibniz L ↔ ∃ n : ℕ, 1 ≤ n ∧ fullPowerSeries R L n = ⊥ := by
  constructor
  · rintro ⟨n, hn, hw⟩
    refine ⟨n, hn, le_bot_iff.mp <| (fullPowerSeries_le_span_eval n hn).trans ?_⟩
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact hw w
  · rintro ⟨n, hn, hbot⟩
    refine ⟨n, hn, fun w ↦ ?_⟩
    have hmem : w.eval ∈ fullPowerSeries R L n := eval_mem_fullPowerSeries w
    rwa [hbot, Submodule.mem_bot] at hmem

variable (R L) in
theorem isNilpotentLeibniz_iff_exists_leftPowerSeries_eq_bot :
    IsNilpotentLeibniz L ↔ ∃ n : ℕ, 1 ≤ n ∧ leftPowerSeries R L n = ⊥ := by
  rw [isNilpotentLeibniz_iff_exists_fullPowerSeries_eq_bot (R := R) (L := L)]
  exact exists_congr fun n ↦ and_congr_right fun hn ↦
    by rw [leftPowerSeries_eq_fullPowerSeries n hn]

end PowerSeries

/-! ### 3. Nilpotent ideals, nilradical, and Towers's theorem (`Rad(L) · L, L · Rad(L) ≤ N(L)`) -/

section Nilradical

variable (R : Type u) {L : Type v} [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- Left-associated descending power series `^{k} I` of a submodule `I ≤ L`: `0 ↦ ⊤`, `1 ↦ I`,
and `k + 2 ↦ leibnizProduct R I (idealLeftPowerSeries R I (k + 1))`. -/
def idealLeftPowerSeries (I : Submodule R L) : ℕ → Submodule R L
  | 0 => ⊤
  | 1 => I
  | k + 2 => leibnizProduct R I (idealLeftPowerSeries I (k + 1))

@[simp] theorem idealLeftPowerSeries_zero (I : Submodule R L) :
    idealLeftPowerSeries R I 0 = ⊤ := rfl
@[simp] theorem idealLeftPowerSeries_one (I : Submodule R L) :
    idealLeftPowerSeries R I 1 = I := rfl
@[simp] theorem idealLeftPowerSeries_succ_succ (I : Submodule R L) (k : ℕ) :
    idealLeftPowerSeries R I (k + 2) =
      leibnizProduct R I (idealLeftPowerSeries R I (k + 1)) := rfl

/-- A submodule `I` is *nilpotent* if `idealLeftPowerSeries R I n = ⊥` for some `n ≥ 1`. -/
def IsNilpotentIdeal (I : Submodule R L) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ idealLeftPowerSeries R I n = ⊥

@[simp, grind =] theorem isNilpotentIdeal_iff {I : Submodule R L} :
    IsNilpotentIdeal R I ↔ ∃ n : ℕ, 1 ≤ n ∧ idealLeftPowerSeries R I n = ⊥ := Iff.rfl

variable (L) in
/-- The nilradical `N(L)` of a left Leibniz `R`-algebra `L`, defined as the supremum of all
nilpotent two-sided ideals of `L`. -/
def leibnizNilradical : Submodule R L :=
  sSup { I : Submodule R L | IsLeibnizIdeal R I ∧ IsNilpotentIdeal R I }

/-- Unfolded definition of `leibnizNilradical R L`. -/
theorem leibnizNilradical_def :
    leibnizNilradical R L =
      sSup { I : Submodule R L | IsLeibnizIdeal R I ∧ IsNilpotentIdeal R I } := rfl

variable {R}

theorem idealLeftPowerSeries_mono {I J : Submodule R L} (h : I ≤ J) :
    ∀ k : ℕ, idealLeftPowerSeries R I k ≤ idealLeftPowerSeries R J k
  | 0 => le_rfl
  | 1 => h
  | k + 2 => leibnizProduct_mono h (idealLeftPowerSeries_mono h (k + 1))

/-- Key Leibniz derivation inclusion for any submodule `I`:
`(idealLeftPowerSeries R I i) · (idealLeftPowerSeries R I j) ≤ idealLeftPowerSeries R I (i + j)`
for all `i ≥ 1` and `j ≥ 1`. -/
theorem leibnizProduct_idealLeftPowerSeries_le (I : Submodule R L) :
    ∀ (i j : ℕ), 1 ≤ i → 1 ≤ j →
      leibnizProduct R (idealLeftPowerSeries R I i) (idealLeftPowerSeries R I j) ≤
        idealLeftPowerSeries R I (i + j)
  | 0, _, hi, _ => absurd hi (by omega)
  | 1, 0, _, hj => absurd hj (by omega)
  | 1, j + 1, _, _ => by
    rw [idealLeftPowerSeries_one, Nat.add_comm 1 (j + 1)]
    exact le_rfl
  | i + 2, j, _, hj => by
    have ih₁ := leibnizProduct_idealLeftPowerSeries_le I (i + 1) (j + 1) (by omega) (by omega)
    have ih₂ := leibnizProduct_idealLeftPowerSeries_le I (i + 1) j (by omega) hj
    rw [idealLeftPowerSeries_succ_succ, leibnizProduct_le_iff]
    intro x hx y hy
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, hu, v, hv, rfl⟩
      rw [eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie u v y).symm]
      have h1 : ⁅u, ⁅v, y⁆⁆ ∈ idealLeftPowerSeries R I (i + 2 + j) := by
        have hvy : ⁅v, y⁆ ∈ idealLeftPowerSeries R I (i + 1 + j) :=
          ih₂ (lie_mem_leibnizProduct hv hy)
        have hstep : ⁅u, ⁅v, y⁆⁆ ∈ leibnizProduct R I (idealLeftPowerSeries R I (i + 1 + j)) :=
          lie_mem_leibnizProduct hu hvy
        have heq : i + 2 + j = (i + j) + 2 := by omega
        have heq1 : i + 1 + j = (i + j) + 1 := by omega
        rw [heq, idealLeftPowerSeries_succ_succ, ← heq1]
        exact hstep
      have h2 : ⁅v, ⁅u, y⁆⁆ ∈ idealLeftPowerSeries R I (i + 2 + j) := by
        have huy : ⁅u, y⁆ ∈ idealLeftPowerSeries R I (j + 1) := by
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          rw [idealLeftPowerSeries_succ_succ]
          exact lie_mem_leibnizProduct hu hy
        have heq : i + 1 + (j + 1) = i + 2 + j := by omega
        rw [← heq]
        exact ih₁ (lie_mem_leibnizProduct hv huy)
      exact sub_mem h1 h2
    | zero => simp
    | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb
    | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha

/-- Every term `idealLeftPowerSeries R I k` (`k ≥ 1`) of a two-sided ideal `I` is a two-sided
ideal of `L`. -/
theorem isLeibnizIdeal_idealLeftPowerSeries {I : Submodule R L} (hI : IsLeibnizIdeal R I) :
    ∀ k : ℕ, IsLeibnizIdeal R (idealLeftPowerSeries R I k)
  | 0 => isLeibnizIdeal_top
  | 1 => hI
  | k + 2 => by
    have ih := isLeibnizIdeal_idealLeftPowerSeries hI (k + 1)
    intro x z hz
    rw [idealLeftPowerSeries_succ_succ] at hz ⊢
    refine ⟨?_, ?_⟩
    · induction hz using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨u, hu, v, hv, rfl⟩
        rw [LeftLeibnizRing.leibniz_lie]
        exact add_mem (lie_mem_leibnizProduct (hI.lie_mem_right x hu) hv)
          (lie_mem_leibnizProduct hu (ih.lie_mem_right x hv))
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact add_mem ha hb
      | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha
    · induction hz using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨u, hu, v, hv, rfl⟩
        rw [eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie u v x).symm]
        have h1 : ⁅u, ⁅v, x⁆⁆ ∈ leibnizProduct R I (idealLeftPowerSeries R I (k + 1)) :=
          lie_mem_leibnizProduct hu (ih.lie_mem_left hv x)
        have h2 : ⁅v, ⁅u, x⁆⁆ ∈ leibnizProduct R I (idealLeftPowerSeries R I (k + 1)) := by
          have hle := leibnizProduct_idealLeftPowerSeries_le I (k + 1) 1 (by omega) le_rfl
          rw [idealLeftPowerSeries_one, idealLeftPowerSeries_succ_succ] at hle
          exact hle (lie_mem_leibnizProduct hv (hI.lie_mem_left hu x))
        exact sub_mem h1 h2
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb
      | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha

theorem idealLeftPowerSeries_succ_le {I : Submodule R L} (hI : IsLeibnizIdeal R I) :
    ∀ k : ℕ, idealLeftPowerSeries R I (k + 1) ≤ idealLeftPowerSeries R I k
  | 0 => le_top
  | 1 => leibnizProduct_le_iff.mpr fun x _ _ hy ↦ hI.lie_mem_right x hy
  | k + 2 => leibnizProduct_mono le_rfl (idealLeftPowerSeries_succ_le hI (k + 1))

theorem idealLeftPowerSeries_antitone {I : Submodule R L} (hI : IsLeibnizIdeal R I) :
    Antitone (idealLeftPowerSeries R I) :=
  antitone_nat_of_succ_le (idealLeftPowerSeries_succ_le hI)

/-- A two-sided ideal `I` is nilpotent (`IsNilpotentIdeal R I`) if and only if `I` as a left
Leibniz algebra satisfies `IsNilpotentLeibniz I`. -/
theorem isNilpotentIdeal_iff_isNilpotentLeibniz {I : Submodule R L} (hI : IsLeibnizIdeal R I) :
    IsNilpotentIdeal R I ↔
      @IsNilpotentLeibniz I hI.isLeibnizSubalgebra.toLeftLeibnizRing := by
  let _ := hI.isLeibnizSubalgebra.toLeftLeibnizRing
  let _ := hI.isLeibnizSubalgebra.toLeftLeibnizAlgebra
  have hmap : ∀ k : ℕ, 1 ≤ k →
      (leftPowerSeries R I k).map I.subtype = idealLeftPowerSeries R I k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · simp [leftPowerSeries_one, idealLeftPowerSeries_one]
      · rw [leftPowerSeries_succ_succ, idealLeftPowerSeries_succ_succ, ← ih (by omega)]
        refine le_antisymm ?_ ?_
        · rw [Submodule.map_le_iff_le_comap, leibnizProduct_le_iff]
          intro a _ b hb
          rw [Submodule.mem_comap, Submodule.coe_subtype]
          exact lie_mem_leibnizProduct a.2 ⟨b, hb, rfl⟩
        · rw [leibnizProduct_le_iff]
          rintro x hx y ⟨b, hb, rfl⟩
          exact ⟨⟨⁅x, b.1⁆, hI.lie_mem_right x b.2⟩,
            lie_mem_leibnizProduct (x := (⟨x, hx⟩ : I)) (y := b) Submodule.mem_top hb, rfl⟩
  rw [isNilpotentLeibniz_iff_exists_leftPowerSeries_eq_bot (R := R) (L := I), isNilpotentIdeal_iff]
  refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
  rw [← hmap n hn]
  exact ⟨fun h ↦ eq_bot_iff.mpr fun z hz ↦ by
      have h0 : (z : L) ∈ (leftPowerSeries R (↥I) n).map I.subtype := ⟨z, hz, rfl⟩
      rw [h, Submodule.mem_bot] at h0
      exact Subtype.ext h0,
    fun h ↦ by simp [h]⟩

/-- Every nilpotent two-sided ideal is solvable (`idealDerivedSeries R I k ≤
idealLeftPowerSeries R I k`). -/
theorem idealDerivedSeries_le_idealLeftPowerSeries {I : Submodule R L} (hI : IsLeibnizIdeal R I) :
    ∀ k : ℕ, idealDerivedSeries R I k ≤ idealLeftPowerSeries R I k
  | 0 => le_top
  | 1 => by
    rw [idealDerivedSeries_succ, idealDerivedSeries_zero, idealLeftPowerSeries_one]
    exact leibnizProduct_le_iff.mpr fun x _ _ hy ↦ hI.lie_mem_right x hy
  | k + 2 => by
    rw [idealDerivedSeries_succ, idealLeftPowerSeries_succ_succ]
    refine leibnizProduct_mono ?_ (idealDerivedSeries_le_idealLeftPowerSeries hI (k + 1))
    exact (idealDerivedSeries_le_idealLeftPowerSeries hI (k + 1)).trans
      (idealLeftPowerSeries_antitone hI (by omega : 1 ≤ k + 1) |> fun h ↦ by
        rwa [idealLeftPowerSeries_one] at h)

theorem isSolvableIdeal_of_isNilpotentIdeal {I : Submodule R L} (hI : IsLeibnizIdeal R I)
    (hNil : IsNilpotentIdeal R I) : IsSolvableIdeal R I := by
  rcases hNil with ⟨n, _, hn⟩
  exact ⟨n, le_bot_iff.mp ((idealDerivedSeries_le_idealLeftPowerSeries hI n).trans hn.le)⟩

/-- Combinatorial key for the sum of two nilpotent two-sided ideals: for `m ≥ 1`,
`(I ⊔ J)^{m} ≤ ⨆ r : Fin (m + 1), I^{r} ⊓ J^{m - r}`. -/
theorem idealLeftPowerSeries_sup_le {I J : Submodule R L} (hI : IsLeibnizIdeal R I)
    (hJ : IsLeibnizIdeal R J) :
    ∀ m : ℕ, 1 ≤ m →
      idealLeftPowerSeries R (I ⊔ J) m ≤
        ⨆ r : Fin (m + 1),
          idealLeftPowerSeries R I r.1 ⊓ idealLeftPowerSeries R J (m - r.1)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
    rw [idealLeftPowerSeries_one]
    refine sup_le ?_ ?_
    · exact le_iSup_of_le ⟨1, by omega⟩ (le_inf le_rfl le_top)
    · exact le_iSup_of_le ⟨0, by omega⟩ (le_inf le_top le_rfl)
  | m + 2, _ => by
    have ih := idealLeftPowerSeries_sup_le hI hJ (m + 1) (by omega)
    rw [idealLeftPowerSeries_succ_succ]
    refine (leibnizProduct_mono le_rfl ih).trans ?_
    rw [leibnizProduct_le_iff]
    intro x hx y hy
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [LeftLeibnizRing.add_lie]
    refine add_mem ?_ ?_
    · refine Submodule.iSup_induction
        (fun r : Fin (m + 2) ↦
          idealLeftPowerSeries R I r.1 ⊓ idealLeftPowerSeries R J (m + 1 - r.1))
        (motive := fun z ↦ ⁅a, z⁆ ∈ ⨆ r : Fin (m + 3),
          idealLeftPowerSeries R I r.1 ⊓ idealLeftPowerSeries R J (m + 2 - r.1))
        hy (fun r z ⟨hzI, hzJ⟩ ↦ ?_) (by simp)
        (fun _ _ h₁ h₂ ↦ by rw [LeftLeibnizRing.lie_add]; exact add_mem h₁ h₂)
      refine Submodule.mem_iSup_of_mem ⟨r.1 + 1, by omega⟩ ⟨?_, ?_⟩
      · change ⁅a, z⁆ ∈ idealLeftPowerSeries R I (r.1 + 1)
        rcases eq_or_ne r.1 0 with h0 | hpos
        · rw [h0, Nat.zero_add, idealLeftPowerSeries_one]
          exact hI.lie_mem_left ha z
        · obtain ⟨s, hs⟩ : ∃ s : ℕ, r.1 = s + 1 := ⟨r.1 - 1, by omega⟩
          rw [hs, idealLeftPowerSeries_succ_succ]
          exact lie_mem_leibnizProduct ha (hs ▸ hzI)
      · change ⁅a, z⁆ ∈ idealLeftPowerSeries R J (m + 2 - (r.1 + 1))
        rw [Nat.succ_sub_succ]
        exact (isLeibnizIdeal_idealLeftPowerSeries hJ (m + 1 - r.1)).lie_mem_right a hzJ
    · refine Submodule.iSup_induction
        (fun r : Fin (m + 2) ↦
          idealLeftPowerSeries R I r.1 ⊓ idealLeftPowerSeries R J (m + 1 - r.1))
        (motive := fun z ↦ ⁅b, z⁆ ∈ ⨆ r : Fin (m + 3),
          idealLeftPowerSeries R I r.1 ⊓ idealLeftPowerSeries R J (m + 2 - r.1))
        hy (fun r z ⟨hzI, hzJ⟩ ↦ ?_) (by simp)
        (fun _ _ h₁ h₂ ↦ by rw [LeftLeibnizRing.lie_add]; exact add_mem h₁ h₂)
      refine Submodule.mem_iSup_of_mem ⟨r.1, by omega⟩ ⟨?_, ?_⟩
      · exact (isLeibnizIdeal_idealLeftPowerSeries hI r.1).lie_mem_right b hzI
      · change ⁅b, z⁆ ∈ idealLeftPowerSeries R J (m + 2 - r.1)
        have hsub : m + 2 - r.1 = (m + 1 - r.1) + 1 := by omega
        rw [hsub]
        rcases eq_or_ne (m + 1 - r.1) 0 with h0 | hpos
        · rw [h0]
          exact hJ.lie_mem_left hb z
        · obtain ⟨s, hs⟩ : ∃ s : ℕ, m + 1 - r.1 = s + 1 := ⟨m - r.1, by omega⟩
          rw [hs, idealLeftPowerSeries_succ_succ]
          exact lie_mem_leibnizProduct hb (hs ▸ hzJ)

/-- The sum `I ⊔ J` of two nilpotent two-sided ideals is a nilpotent two-sided ideal. -/
theorem isNilpotentIdeal_sup {I J : Submodule R L} (hI_id : IsLeibnizIdeal R I)
    (hJ_id : IsLeibnizIdeal R J) (hI : IsNilpotentIdeal R I) (hJ : IsNilpotentIdeal R J) :
    IsNilpotentIdeal R (I ⊔ J) := by
  rcases hI with ⟨a, ha, hIa⟩
  rcases hJ with ⟨b, hb, hJb⟩
  refine ⟨a + b, by omega, le_bot_iff.mp ?_⟩
  refine (idealLeftPowerSeries_sup_le hI_id hJ_id (a + b) (by omega)).trans (iSup_le fun r ↦ ?_)
  rcases le_or_gt a r.1 with har | har
  · exact inf_le_left.trans ((idealLeftPowerSeries_antitone hI_id har).trans hIa.le)
  · exact inf_le_right.trans
      ((idealLeftPowerSeries_antitone hJ_id (by omega)).trans hJb.le)

/-- `leibnizNilradical R L` is always a two-sided ideal of `L`. -/
theorem isLeibnizIdeal_leibnizNilradical : IsLeibnizIdeal R (leibnizNilradical R L) :=
  isLeibnizIdeal_sSup fun _ h ↦ h.1

theorem le_leibnizNilradical {I : Submodule R L} (hI : IsLeibnizIdeal R I)
    (hNil : IsNilpotentIdeal R I) : I ≤ leibnizNilradical R L := le_sSup ⟨hI, hNil⟩

/-- `leibnizNilradical R L` is always contained in `leibnizRadical R L`. -/
theorem leibnizNilradical_le_leibnizRadical : leibnizNilradical R L ≤ leibnizRadical R L :=
  sSup_le fun _ ⟨hI, hNil⟩ ↦ le_leibnizRadical hI (isSolvableIdeal_of_isNilpotentIdeal hI hNil)

/-- The two-sided centralizer `I ⊓ leibnizCenter R L` of `L` inside `I`. -/
def idealCenter (I : Submodule R L) : Submodule R L :=
  I ⊓ leibnizCenter R L

@[simp, grind =] theorem mem_idealCenter_iff {I : Submodule R L} {z : L} :
    z ∈ idealCenter I ↔ z ∈ I ∧ ∀ x : L, ⁅z, x⁆ = 0 ∧ ⁅x, z⁆ = 0 := Iff.rfl

theorem isLeibnizIdeal_idealCenter (I : Submodule R L) : IsLeibnizIdeal R (idealCenter I) := by
  intro x y hy
  rw [mem_idealCenter_iff] at hy
  rw [(hy.2 x).1, (hy.2 x).2]
  exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- Every nonzero nilpotent two-sided ideal `I` of `L` contains a nonzero element annihilating `I`
on both sides. -/
theorem exists_mem_ideal_ne_zero_annihilate {I : Submodule R L} (hI : IsLeibnizIdeal R I)
    (hNil : IsNilpotentIdeal R I) (hne : I ≠ ⊥) :
    ∃ z ∈ I, z ≠ 0 ∧ ∀ x ∈ I, ⁅z, x⁆ = 0 ∧ ⁅x, z⁆ = 0 := by
  classical
  let _ := hI.isLeibnizSubalgebra.toLeftLeibnizRing
  let _ := hI.isLeibnizSubalgebra.toLeftLeibnizAlgebra
  have hnilI : @IsNilpotentLeibniz I hI.isLeibnizSubalgebra.toLeftLeibnizRing :=
    (isNilpotentIdeal_iff_isNilpotentLeibniz hI).mp hNil
  obtain ⟨n, hn1, hbot⟩ :=
    (isNilpotentLeibniz_iff_exists_leftPowerSeries_eq_bot (R := R) (L := I)).mp hnilI
  let P : ℕ → Prop := fun k ↦ leftPowerSeries R I k = ⊥
  have hex : ∃ k, P k := ⟨n, hbot⟩
  let m := Nat.find hex
  have hm : P m := Nat.find_spec hex
  have hm_gt : 1 < m := by
    by_contra hle
    have : m = 0 ∨ m = 1 := by omega
    rcases this with hm0 | hm1
    · have htop : (⊤ : Submodule R I) = ⊥ := by simpa [P, hm0] using hm
      exact hne (eq_bot_iff.mpr fun z hz ↦ by
        have hz0 : (⟨z, hz⟩ : I) = 0 := eq_bot_iff.mp htop Submodule.mem_top
        exact congrArg Subtype.val hz0)
    · have htop : (⊤ : Submodule R I) = ⊥ := by simpa [P, hm1] using hm
      exact hne (eq_bot_iff.mpr fun z hz ↦ by
        have hz0 : (⟨z, hz⟩ : I) = 0 := eq_bot_iff.mp htop Submodule.mem_top
        exact congrArg Subtype.val hz0)
  obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk_ne : leftPowerSeries R I (k + 1) ≠ ⊥ := Nat.find_min hex (by omega)
  have hk_bot : leftPowerSeries R I (k + 2) = ⊥ := hk ▸ hm
  obtain ⟨z, hz_mem, hz_ne⟩ := (Submodule.ne_bot_iff _).mp hk_ne
  refine ⟨z.1, z.2, fun h0 ↦ hz_ne (Subtype.ext h0), fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hmem : ⁅z, (⟨x, hx⟩ : I)⁆ ∈ leftPowerSeries R I (k + 2) := by
      have hle := leibnizProduct_leftPowerSeries_le (R := R) (L := I) (k + 1) 1 (by omega) le_rfl
      rw [leftPowerSeries_one] at hle
      exact hle (lie_mem_leibnizProduct hz_mem Submodule.mem_top)
    rw [hk_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · have hmem : ⁅(⟨x, hx⟩ : I), z⁆ ∈ leftPowerSeries R I (k + 2) := by
      rw [leftPowerSeries_succ_succ]
      exact lie_mem_leibnizProduct Submodule.mem_top hz_mem
    rw [hk_bot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem

end Nilradical

section FiniteDimensionalNilradical

variable (K L : Type*) [Field K] [LeftLeibnizRing L] [LeftLeibnizAlgebra K L]
  [FiniteDimensional K L]

/-- In a finite-dimensional left Leibniz `K`-algebra, `leibnizNilradical K L` is itself a nilpotent
two-sided ideal, hence the unique maximum nilpotent two-sided ideal of `L`. -/
theorem isNilpotentIdeal_leibnizNilradical : IsNilpotentIdeal K (leibnizNilradical K L) := by
  let S : Set (Submodule K L) := { I : Submodule K L | IsLeibnizIdeal K I ∧ IsNilpotentIdeal K I }
  have hne : S.Nonempty := ⟨⊥, isLeibnizIdeal_bot, ⟨1, le_rfl, rfl⟩⟩
  obtain ⟨M, hMS, hmax⟩ := WellFounded.has_min (isNoetherian_iff.mp inferInstance) S hne
  have heq : leibnizNilradical K L = M := by
    refine le_antisymm (sSup_le fun I hIS ↦ ?_) (le_sSup hMS)
    have hsup : M ⊔ I ∈ S :=
      ⟨isLeibnizIdeal_sup hMS.1 hIS.1, isNilpotentIdeal_sup hMS.1 hIS.1 hMS.2 hIS.2⟩
    exact le_sup_right.trans (eq_of_le_of_not_lt le_sup_left (hmax (M ⊔ I) hsup)).symm.le
  exact heq ▸ hMS.2

/-- A two-sided ideal of a finite-dimensional left Leibniz `K`-algebra is nilpotent if and only if
it is contained in `leibnizNilradical K L`. -/
theorem isNilpotentIdeal_iff_le_leibnizNilradical {I : Submodule K L} (hI : IsLeibnizIdeal K I) :
    IsNilpotentIdeal K I ↔ I ≤ leibnizNilradical K L :=
  ⟨le_leibnizNilradical hI, fun hle ↦ by
    rcases isNilpotentIdeal_leibnizNilradical K L with ⟨n, hn1, hn⟩
    exact ⟨n, hn1, le_bot_iff.mp ((idealLeftPowerSeries_mono hle n).trans hn.le)⟩⟩

section TowersTheorem

private structure AbelianLie (L : Type*) where
  val : L

private instance instZeroAbelianLie (L : Type*) [Zero L] : Zero (AbelianLie L) := ⟨⟨0⟩⟩
private instance instAddAbelianLie (L : Type*) [Add L] : Add (AbelianLie L) :=
  ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
private instance instNegAbelianLie (L : Type*) [Neg L] : Neg (AbelianLie L) := ⟨fun x ↦ ⟨-x.val⟩⟩
private instance instSubAbelianLie (L : Type*) [Sub L] : Sub (AbelianLie L) :=
  ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
private instance instSMulAbelianLie (S L : Type*) [SMul S L] : SMul S (AbelianLie L) :=
  ⟨fun s x ↦ ⟨s • x.val⟩⟩

private theorem abelianLie_val_injective (L : Type*) :
    Function.Injective (AbelianLie.val : AbelianLie L → L) :=
  fun a b h ↦ by cases a; cases b; congr

private instance instAddCommGroupAbelianLie (L : Type*) [AddCommGroup L] :
    AddCommGroup (AbelianLie L) :=
  Function.Injective.addCommGroup AbelianLie.val (abelianLie_val_injective L)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance instModuleAbelianLie (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] :
    Module R (AbelianLie L) :=
  Function.Injective.module R
    { toFun := AbelianLie.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (abelianLie_val_injective L) (fun _ _ ↦ rfl)

private instance instBracketAbelianLie (L : Type*) [Zero L] :
    Bracket (AbelianLie L) (AbelianLie L) :=
  ⟨fun _ _ ↦ ⟨0⟩⟩

private instance instLieRingAbelianLie (L : Type*) [AddCommGroup L] : LieRing (AbelianLie L) where
  add_lie _ _ _ := by change (⟨0⟩ : AbelianLie L) = ⟨0 + 0⟩; rw [zero_add]
  lie_add _ _ _ := by change (⟨0⟩ : AbelianLie L) = ⟨0 + 0⟩; rw [zero_add]
  lie_self _ := rfl
  leibniz_lie _ _ _ := by change (⟨0⟩ : AbelianLie L) = ⟨0 + 0⟩; rw [zero_add]

private instance instLieAlgebraAbelianLie (R L : Type*) [CommRing R] [AddCommGroup L] [Module R L] :
    LieAlgebra R (AbelianLie L) where
  lie_smul _ _ _ := by change (⟨0⟩ : AbelianLie L) = ⟨_ • (0 : L)⟩; rw [smul_zero]

private instance instModuleFiniteAbelianLie (R L : Type*) [CommRing R] [AddCommGroup L]
    [Module R L] [Module.Finite R L] : Module.Finite R (AbelianLie L) :=
  Module.Finite.equiv
    ({ toFun := AbelianLie.mk
       invFun := AbelianLie.val
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } : L ≃ₗ[R] AbelianLie L)

private theorem mem_nilradical_towers_aux [CharZero K] :
    leibnizProduct K (leibnizRadical K L) ⊤ ⊔ leibnizProduct K ⊤ (leibnizRadical K L) ≤
      leibnizNilradical K L := by
  classical
  let Lbar := LeftLeibnizAlgebra.Liezation K L
  let π := LeftLeibnizAlgebra.mkLiezation K L
  have hπ_surj : Function.Surjective π := LeftLeibnizAlgebra.mkLiezation_surjective K L
  let leftEndHom : LeibnizHom K L (LieDerivation K (AbelianLie L) (AbelianLie L)) :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨⁅x, y.val⁆⟩
          map_add' := fun a b ↦ by
            change (⟨⁅x, a.val + b.val⁆⟩ : AbelianLie L) = ⟨⁅x, a.val⁆ + ⁅x, b.val⁆⟩
            rw [LeftLeibnizRing.lie_add]
          map_smul' := fun r a ↦ by
            change (⟨⁅x, r • a.val⁆⟩ : AbelianLie L) = ⟨r • ⁅x, a.val⁆⟩
            rw [LeftLeibnizAlgebra.lie_smul]
          leibniz' := fun a b ↦ by
            have hab : (⁅a, b⁆ : AbelianLie L) = ⟨0⟩ := rfl
            have ha0 : (⁅a, (⟨⁅x, b.val⁆⟩ : AbelianLie L)⁆ : AbelianLie L) = ⟨0⟩ := rfl
            have hb0 : (⁅b, (⟨⁅x, a.val⁆⟩ : AbelianLie L)⁆ : AbelianLie L) = ⟨0⟩ := rfl
            change (⟨⁅x, (⁅a, b⁆ : AbelianLie L).val⁆⟩ : AbelianLie L) =
              ⁅a, ⟨⁅x, b.val⁆⟩⁆ - ⁅b, ⟨⁅x, a.val⁆⟩⁆
            rw [hab, ha0, hb0]
            apply abelianLie_val_injective
            change ⁅x, (0 : L)⁆ = (0 : L) - 0
            simp [LeftLeibnizRing.lie_zero] }
      map_add' := fun x₁ x₂ ↦ LieDerivation.ext fun y ↦ by
        change (⟨⁅x₁ + x₂, y.val⁆⟩ : AbelianLie L) = ⟨⁅x₁, y.val⁆ + ⁅x₂, y.val⁆⟩
        rw [LeftLeibnizRing.add_lie]
      map_smul' := fun r x ↦ LieDerivation.ext fun y ↦ by
        change (⟨⁅r • x, y.val⁆⟩ : AbelianLie L) = ⟨r • ⁅x, y.val⁆⟩
        rw [LeftLeibnizAlgebra.smul_lie]
      map_lie' := fun x₁ x₂ ↦ LieDerivation.ext fun y ↦ by
        change (⟨⁅⁅x₁, x₂⁆, y.val⁆⟩ : AbelianLie L) =
          ⟨⁅x₁, ⁅x₂, y.val⁆⁆ - ⁅x₂, ⁅x₁, y.val⁆⁆⟩
        rw [eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie x₁ x₂ y.val).symm] }
  let ρ : Lbar →ₗ⁅K⁆ LieDerivation K (AbelianLie L) (AbelianLie L) :=
    LeftLeibnizAlgebra.liftLiezation leftEndHom
  let E := AbelianLie L ⋊⁅ρ⁆ Lbar
  have hE_fin : FiniteDimensional K E := inferInstance
  let Rbar := LieAlgebra.radical K Lbar
  let Rhat : LieIdeal K E := Rbar.comap (LieAlgebra.SemiDirectSum.projr ρ)
  have hRhat_solv : LieAlgebra.IsSolvable Rhat := by
    obtain ⟨r, hr⟩ := (LieAlgebra.radicalIsSolvable K Lbar).solvable (R := K)
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hr
    refine LieAlgebra.IsSolvable.mk (R := K) (k := r + 1) ?_
    rw [LieIdeal.derivedSeries_eq_bot_iff]
    have hmap : ∀ k : ℕ,
        LieAlgebra.derivedSeriesOfIdeal K E k Rhat ≤
          (LieAlgebra.derivedSeriesOfIdeal K Lbar k Rbar).comap
            (LieAlgebra.SemiDirectSum.projr ρ) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieSubmodule.lie_le_iff]
        intro u hu v hv
        rw [LieIdeal.mem_comap, LieHom.map_lie, LieAlgebra.derivedSeriesOfIdeal_succ]
        exact LieSubmodule.lie_mem_lie (ih hu) (ih hv)
    have hle_ker : LieAlgebra.derivedSeriesOfIdeal K E r Rhat ≤
        (LieAlgebra.SemiDirectSum.projr ρ).ker := by
      intro z hz
      have h0 : (LieAlgebra.SemiDirectSum.projr ρ) z ∈
          LieAlgebra.derivedSeriesOfIdeal K Lbar r Rbar := hmap r hz
      rw [hr, LieSubmodule.mem_bot] at h0
      exact h0
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, eq_bot_iff, LieSubmodule.lie_le_iff]
    intro u hu v hv
    rw [LieSubmodule.mem_bot]
    have hu0 : u.right = 0 := hle_ker hu
    have hv0 : v.right = 0 := hle_ker hv
    rw [LieAlgebra.SemiDirectSum.lie_eq_mk]
    ext
    · change (0 : AbelianLie L) + ρ u.right v.left - ρ v.right u.left = (0 : AbelianLie L)
      simp [hu0, hv0]
    · change ⁅u.right, v.right⁆ = 0
      rw [hu0, hv0, lie_zero]
  have hRhat_le : Rhat ≤ LieAlgebra.radical K E := le_sSup hRhat_solv
  let I : Submodule K L :=
    leibnizProduct K (leibnizRadical K L) ⊤ ⊔ leibnizProduct K ⊤ (leibnizRadical K L)
  have hI_id : IsLeibnizIdeal K I := by
    intro x y hy
    rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
    clear hy
    rw [LeftLeibnizRing.lie_add, LeftLeibnizRing.add_lie]
    refine ⟨add_mem ?_ ?_, add_mem ?_ ?_⟩
    · induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨r, hr, b, _, rfl⟩
        rw [LeftLeibnizRing.leibniz_lie]
        exact add_mem
          (Submodule.mem_sup_left (lie_mem_leibnizProduct
            (isLeibnizIdeal_leibnizRadical.lie_mem_right x hr) Submodule.mem_top))
          (Submodule.mem_sup_left (lie_mem_leibnizProduct hr Submodule.mem_top))
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact add_mem ha hb
      | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha
    · induction hv using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, _, r, hr, rfl⟩
        rw [LeftLeibnizRing.leibniz_lie]
        exact add_mem
          (Submodule.mem_sup_right (lie_mem_leibnizProduct Submodule.mem_top hr))
          (Submodule.mem_sup_right (lie_mem_leibnizProduct Submodule.mem_top
            (isLeibnizIdeal_leibnizRadical.lie_mem_right x hr)))
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.lie_add]; exact add_mem ha hb
      | smul r _ _ ha => rw [LeftLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha
    · induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨r, hr, b, _, rfl⟩
        rw [eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie r b x).symm]
        exact sub_mem
          (Submodule.mem_sup_left (lie_mem_leibnizProduct hr Submodule.mem_top))
          (Submodule.mem_sup_right (lie_mem_leibnizProduct Submodule.mem_top
            (isLeibnizIdeal_leibnizRadical.lie_mem_left hr x)))
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb
      | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
    · induction hv using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, _, r, hr, rfl⟩
        rw [eq_sub_of_add_eq (LeftLeibnizRing.leibniz_lie a r x).symm]
        exact sub_mem
          (Submodule.mem_sup_right (lie_mem_leibnizProduct Submodule.mem_top
            (isLeibnizIdeal_leibnizRadical.lie_mem_left hr x)))
          (Submodule.mem_sup_left (lie_mem_leibnizProduct hr Submodule.mem_top))
      | zero => simp
      | add _ _ _ _ ha hb => rw [LeftLeibnizRing.add_lie]; exact add_mem ha hb
      | smul r _ _ ha => rw [LeftLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
  have h_left_nil : ∀ z ∈ I, IsNilpotent ((ρ (π z)).toLinearMap) := by
    intro z hz
    have hπz_mem : π z ∈ ⁅(⊤ : LieIdeal K Lbar), Rbar⁆ := by
      have hsub : I ≤
          (⁅(⊤ : LieIdeal K Lbar), Rbar⁆ : LieIdeal K Lbar).toSubmodule.comap π.toLinearMap := by
        refine sup_le (leibnizProduct_le_iff.mpr ?_) (leibnizProduct_le_iff.mpr ?_)
        · intro r hr x _
          change π ⁅r, x⁆ ∈ ⁅(⊤ : LieIdeal K Lbar), Rbar⁆
          rw [π.map_lie, ← lie_skew (π r) (π x)]
          have hrx : π r ∈ Rbar := by
            rw [leibnizRadical_eq_comap_radical_liezation] at hr
            exact hr
          exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hrx)
        · intro x _ r hr
          change π ⁅x, r⁆ ∈ ⁅(⊤ : LieIdeal K Lbar), Rbar⁆
          rw [π.map_lie]
          have hrx : π r ∈ Rbar := by
            rw [leibnizRadical_eq_comap_radical_liezation] at hr
            exact hr
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hrx
      exact hsub hz
    have hinr_mem : LieAlgebra.SemiDirectSum.inr ρ (π z) ∈ TauCeti.LieAlgebra.nilradical K E := by
      have h1 : ⁅(⊤ : LieIdeal K Lbar), Rbar⁆ ≤
          (⁅(⊤ : LieIdeal K E), LieAlgebra.radical K E⁆).comap
            (LieAlgebra.SemiDirectSum.inr ρ) := by
        rw [LieSubmodule.lie_le_iff]
        intro a _ b hb
        rw [LieIdeal.mem_comap, LieHom.map_lie]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (hRhat_le hb)
      exact TauCeti.LieAlgebra.lie_radical_le_nilradical K E (h1 hπz_mem)
    have hnil_nilrad : LieRing.IsNilpotent (TauCeti.LieAlgebra.nilradical K E) := inferInstance
    have hnil_ad_sub : IsNilpotent
        (LieAlgebra.ad K (TauCeti.LieAlgebra.nilradical K E) ⟨_, hinr_mem⟩) :=
      (LieAlgebra.isNilpotent_iff_forall (R := K)).mp hnil_nilrad ⟨_, hinr_mem⟩
    obtain ⟨m, hm⟩ := hnil_ad_sub
    have had_nil : IsNilpotent (LieAlgebra.ad K E (LieAlgebra.SemiDirectSum.inr ρ (π z))) := by
      refine ⟨m + 1, ?_⟩
      refine LinearMap.ext fun e ↦ ?_
      rw [pow_succ, mul_apply_eq_comp, LinearMap.zero_apply]
      have hstep : ∀ k : ℕ, ∀ w : TauCeti.LieAlgebra.nilradical K E,
          ((LieAlgebra.ad K E (LieAlgebra.SemiDirectSum.inr ρ (π z)) ^ k) (w : E)) =
            (((LieAlgebra.ad K (TauCeti.LieAlgebra.nilradical K E) ⟨_, hinr_mem⟩ ^ k) w :
              TauCeti.LieAlgebra.nilradical K E) : E) := by
        intro k
        induction k with
        | zero => intro w; rfl
        | succ k ih =>
          intro w
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
          rfl
      have he_mem : LieAlgebra.ad K E (LieAlgebra.SemiDirectSum.inr ρ (π z)) e ∈
          TauCeti.LieAlgebra.nilradical K E := by
        change ⁅LieAlgebra.SemiDirectSum.inr ρ (π z), e⁆ ∈ TauCeti.LieAlgebra.nilradical K E
        rw [← lie_skew]
        exact neg_mem ((TauCeti.LieAlgebra.nilradical K E).lie_mem hinr_mem)
      rw [hstep m ⟨_, he_mem⟩]
      have hm0 := LinearMap.congr_fun hm ⟨_, he_mem⟩
      rw [LinearMap.zero_apply] at hm0
      exact congrArg Subtype.val hm0
    obtain ⟨k, hk⟩ := had_nil
    refine ⟨k, ?_⟩
    ext w
    rw [LinearMap.zero_apply]
    have hpow : ∀ j : ℕ, (((ρ (π z)).toLinearMap ^ j) w) =
        ((LieAlgebra.ad K E (LieAlgebra.SemiDirectSum.inr ρ (π z)) ^ j)
          (LieAlgebra.SemiDirectSum.inl ρ w)).left := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        have h_eq : LieAlgebra.ad K E (LieAlgebra.SemiDirectSum.inr ρ (π z))
            ((LieAlgebra.ad K E (LieAlgebra.SemiDirectSum.inr ρ (π z)) ^ j)
              (LieAlgebra.SemiDirectSum.inl ρ w)) =
            ⁅LieAlgebra.SemiDirectSum.inr ρ (π z),
              (LieAlgebra.ad K E (LieAlgebra.SemiDirectSum.inr ρ (π z)) ^ j)
                (LieAlgebra.SemiDirectSum.inl ρ w)⁆ := rfl
        rw [h_eq, LieAlgebra.SemiDirectSum.lie_eq_mk]
        change ((ρ (π z)).toLinearMap (((ρ (π z)).toLinearMap ^ j) w)) =
          (0 : AbelianLie L) + ρ (π z)
            ((LieAlgebra.ad K E (LieAlgebra.SemiDirectSum.inr ρ (π z)) ^ j)
              (LieAlgebra.SemiDirectSum.inl ρ w)).left -
          ρ ((LieAlgebra.ad K E (LieAlgebra.SemiDirectSum.inr ρ (π z)) ^ j)
              (LieAlgebra.SemiDirectSum.inl ρ w)).right 0
        rw [ih, zero_add, map_zero, sub_zero]
        rfl
    rw [hpow k]
    have hk0 := LinearMap.congr_fun hk (LieAlgebra.SemiDirectSum.inl ρ w)
    rw [LinearMap.zero_apply] at hk0
    exact congrArg LieAlgebra.SemiDirectSum.left hk0
  let _instLRM_Lbar : LieRingModule Lbar (AbelianLie L) :=
    { bracket := fun q y ↦ ρ q y
      add_lie := fun _ _ _ ↦ by simp
      lie_add := fun _ _ _ ↦ by simp
      leibniz_lie := fun q₁ q₂ y ↦ by
        change ρ q₁ (ρ q₂ y) = ρ ⁅q₁, q₂⁆ y + ρ q₂ (ρ q₁ y)
        rw [ρ.map_lie]
        change ρ q₁ (ρ q₂ y) = (ρ q₁ (ρ q₂ y) - ρ q₂ (ρ q₁ y)) + ρ q₂ (ρ q₁ y)
        abel }
  let _instLM_Lbar : LieModule K Lbar (AbelianLie L) :=
    { smul_lie := fun c q y ↦ by
        change ρ (c • q) y = c • ρ q y
        rw [map_smul]
        rfl
      lie_smul := fun c q y ↦ by
        change ρ q (c • y) = c • ρ q y
        rw [map_smul] }
  let abEquiv : AbelianLie L ≃ₗ[K] L :=
    { toFun := AbelianLie.val
      invFun := AbelianLie.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let Isub : LieSubmodule K Lbar (AbelianLie L) :=
    { I.comap abEquiv.toLinearMap with
      lie_mem := fun {q w} hw ↦ by
        obtain ⟨x, rfl⟩ := hπ_surj q
        change ⁅x, w.val⁆ ∈ I
        exact hI_id.lie_mem_right x hw }
  let Ibar : LieIdeal K Lbar :=
    { I.map π.toLinearMap with
      lie_mem := by
        rintro q _ ⟨z, hz, rfl⟩
        obtain ⟨x, rfl⟩ := hπ_surj q
        exact ⟨⁅x, z⁆, hI_id.lie_mem_right x hz, π.map_lie x z⟩ }
  have hIbar_nil : LieModule.IsNilpotent Ibar Isub := by
    rw [LieModule.isNilpotent_iff_forall' (R := K)]
    rintro ⟨q, z, hz, rfl⟩
    obtain ⟨k, hk⟩ := h_left_nil z hz
    refine ⟨k, ?_⟩
    ext ⟨w, hw⟩
    rw [LinearMap.zero_apply]
    have hact : ∀ j : ℕ, ∀ u : Isub,
        (((LieModule.toEnd K Ibar Isub ⟨π z, z, hz, rfl⟩ ^ j) u : Isub) : AbelianLie L) =
          (((ρ (π z)).toLinearMap ^ j) (u : AbelianLie L)) := by
      intro j
      induction j with
      | zero => intro u; rfl
      | succ j ih =>
        intro u
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change ρ (π z) (((LieModule.toEnd K Ibar Isub ⟨π z, z, hz, rfl⟩ ^ j) u : Isub) :
            AbelianLie L) =
          (ρ (π z)).toLinearMap (((ρ (π z)).toLinearMap ^ j) (u : AbelianLie L))
        rw [ih u]
        rfl
    have hz_eq := hact k ⟨w, hw⟩
    rw [LinearMap.congr_fun hk w, LinearMap.zero_apply] at hz_eq
    exact hz_eq
  obtain ⟨m, hm⟩ := (LieModule.isNilpotent_iff K Ibar Isub).mp hIbar_nil
  have hpow_le : ∀ k : ℕ, ∀ z ∈ idealLeftPowerSeries K I (k + 1),
      (⟨z⟩ : AbelianLie L) ∈
        (LieModule.lowerCentralSeries K Ibar Isub k).toSubmodule.map Isub.subtype := by
    intro k
    induction k with
    | zero =>
      intro z hz
      rw [LieModule.lowerCentralSeries_zero]
      have htop : (⟨⟨z⟩, hz⟩ : Isub) ∈ (⊤ : LieSubmodule K Ibar Isub) :=
        LieSubmodule.mem_top (R := K) (L := Ibar) (M := Isub) _
      exact ⟨⟨⟨z⟩, hz⟩, htop, rfl⟩
    | succ k ih =>
      intro z hz
      change z ∈ leibnizProduct K I (idealLeftPowerSeries K I (k + 1)) at hz
      induction hz using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, ha, b, hb, rfl⟩
        rcases ih b hb with ⟨⟨u, huI⟩, hu_lcs, hu_eq⟩
        have hu_val : u.val = b := congrArg AbelianLie.val hu_eq
        have ha_bar : π a ∈ Ibar := ⟨a, ha, rfl⟩
        have hmem_lcs : ⁅(⟨π a, ha_bar⟩ : Ibar), (⟨u, huI⟩ : Isub)⁆ ∈
            LieModule.lowerCentralSeries K Ibar Isub (k + 1) := by
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hu_lcs
        refine ⟨_, hmem_lcs, ?_⟩
        apply abelianLie_val_injective
        change ⁅a, u.val⁆ = ⁅a, b⁆
        rw [hu_val]
      | zero => exact zero_mem _
      | add x y _ _ hx hy =>
        have hsum : (⟨x + y⟩ : AbelianLie L) = ⟨x⟩ + ⟨y⟩ := rfl
        rw [hsum]
        exact add_mem hx hy
      | smul r x _ hx =>
        have hsmul : (⟨r • x⟩ : AbelianLie L) = r • ⟨x⟩ := rfl
        rw [hsmul]
        exact Submodule.smul_mem _ r hx
  have hnilI : IsNilpotentIdeal K I := by
    refine ⟨m + 1, by omega, eq_bot_iff.mpr fun z hz ↦ ?_⟩
    have hz' := hpow_le m z hz
    rw [hm, LieSubmodule.bot_toSubmodule, Submodule.map_bot, Submodule.mem_bot] at hz'
    exact congrArg AbelianLie.val hz'
  exact le_leibnizNilradical hI_id hnilI

/-- **Proposition 2.8 (Towers 2021, part 1)**: over a field `K` of characteristic zero,
`Rad(L) · L ≤ N(L)` for every finite-dimensional left Leibniz `K`-algebra `L`. -/
theorem leibnizProduct_leibnizRadical_top_le_leibnizNilradical [CharZero K] :
    leibnizProduct K (leibnizRadical K L) ⊤ ≤ leibnizNilradical K L :=
  le_sup_left.trans (mem_nilradical_towers_aux K L)

/-- **Proposition 2.8 (Towers 2021, part 2)**: over a field `K` of characteristic zero,
`L · Rad(L) ≤ N(L)` for every finite-dimensional left Leibniz `K`-algebra `L`. -/
theorem leibnizProduct_top_leibnizRadical_le_leibnizNilradical [CharZero K] :
    leibnizProduct K ⊤ (leibnizRadical K L) ≤ leibnizNilradical K L :=
  le_sup_right.trans (mem_nilradical_towers_aux K L)

end TowersTheorem

end FiniteDimensionalNilradical

end Papers.arxiv_2301_13203
