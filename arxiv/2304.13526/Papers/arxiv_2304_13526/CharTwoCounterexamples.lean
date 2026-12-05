module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei,
"A more general framework than the delta-primary hyperideals",
arXiv:2304.13526 (v1), https://arxiv.org/abs/2304.13526.
Original paper copyright (c) 2023 M. Anbarloei, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author(s) is implied.
See README.md. -/

public import Papers.arxiv_2304_13526.Counterexamples
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Characteristic-$2$ Setwise Absorption Counterexamples at $t = 3$

This module constructs the characteristic-$2$ trivial-extension counterexamples on
`Ext3 = SqZeroExt Poly3 (Poly3 × Poly3)` (`Poly3 = MvPolynomial (Fin 3) (ZMod 2)`) paired with the
sharp repaired setwise $(t, n)$-absorption theorems in `StronglyAndZero.lean`
(`theorem_2_23_repaired_t_one`, `theorem_2_23_repaired_principal`, `theorem_2_25_repaired_t_one`,
`theorem_2_25_repaired_two_two`, and `theorem_2_25_repaired_principal`):

1. **`Counterexamples.counterexample_theorem_2_25` (`main.tex:313-315`)**:
   At `m = 2, n = 2, t = 3`, `hypQ0` is $(3, 2)$-absorbing `deltaExt3`-semiprimary (hence weakly
   $(3, 2)$-absorbing and automatically free of $\delta$-$(3, 2)$-zeros), yet four hyperideals
   `Qs = ![(X 0), (X 1), (X 2), {0} × ⊤]` satisfy `gIterSet 3 Qs ≠ {0}`, `gIterSet 3 Qs ⊆ hypQ0`,
   and `IsFreeDeltaTNZero deltaExt3 3 hypQ0 Qs` while no $3$-subproduct lies in `deltaExt3 hypQ0`
   (the three degree-$2$ slices span the three proper lines of $\mathbb{F}_2^2$, whose union covers
   $\mathbb{F}_2^2$).
2. **`Counterexamples.counterexample_theorem_2_23_char_two` (`main.tex:295-297`)**:
   At `m = 2, n = 2, t = 3, s = 1`, even when the $Q_1$-free subproduct `X 0 * X 1 * X 2` lies
   outside `deltaExt3 hypQ0`, three elements `x₀, x₁, x₂` and a single non-principal hyperideal
   `Q₁` satisfy `x₀ * x₁ * x₂ * q ∈ hypQ0` and `¬ IsDeltaTNZero deltaExt3 3 hypQ0 ![x₀, x₁, x₂, q]`
   for all `q ∈ Q₁`, while every $3$-subproduct containing `Q₁` fails to lie in `deltaExt3 hypQ0`.
-/

@[expose] public section

namespace Papers.arxiv_2304_13526
namespace Counterexamples

open Hyperstructure
open Hyperstructure.CanonicalMAryHypergroup
open Hyperstructure.CommKrasnerMNHyperring

section CharTwoCounterexample

/-- Three-variable polynomial ring $\mathbb{F}_2[x_0, x_1, x_2]$ over `ZMod 2`. -/
abbrev Poly3 := MvPolynomial (Fin 3) (ZMod 2)

/-- Rank-$2$ free module $\mathbb{F}_2[x_0, x_1, x_2]^2$ over `Poly3`. -/
abbrev Mod3 := Poly3 × Poly3

/-- Square-zero trivial extension $\mathbb{F}_2[x_0, x_1, x_2] \ltimes
\mathbb{F}_2[x_0, x_1, x_2]^2$. -/
abbrev Ext3 := SqZeroExt Poly3 Mod3

private lemma nat_mul_add_inj {B a₁ a₂ r₁ r₂ : ℕ} (hr₁ : r₁ < B) (hr₂ : r₂ < B)
    (h : a₁ * B + r₁ = a₂ * B + r₂) : a₁ = a₂ ∧ r₁ = r₂ := by
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · have hm := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hlt)
    rw [Nat.add_one_mul] at hm
    omega
  · exact ⟨rfl, by omega⟩
  · have hm := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hgt)
    rw [Nat.add_one_mul] at hm
    omega

private lemma zmod2_mul_ne_zero {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  revert a b ha hb
  decide

private lemma poly3_coeff_zero (d : Fin 3 →₀ ℕ) : (0 : Poly3).coeff d = 0 := by
  simp

private lemma poly3_coeff_add (f g : Poly3) (d : Fin 3 →₀ ℕ) :
    (f + g).coeff d = f.coeff d + g.coeff d := by
  simp

/-- Monomial exponents $e_{01} = (1, 1, 0)$, $e_{02} = (1, 0, 1)$, $e_{12} = (0, 1, 1)$ in
`Fin 3 →₀ ℕ`. -/
private noncomputable def exp01 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private noncomputable def exp02 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
private noncomputable def exp12 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1

private lemma exp01_0 : exp01 0 = 1 := by simp [exp01]
private lemma exp01_1 : exp01 1 = 1 := by simp [exp01]
private lemma exp01_2 : exp01 2 = 0 := by simp [exp01]

private lemma exp02_0 : exp02 0 = 1 := by simp [exp02]
private lemma exp02_1 : exp02 1 = 0 := by simp [exp02]
private lemma exp02_2 : exp02 2 = 1 := by simp [exp02]

private lemma exp12_0 : exp12 0 = 0 := by simp [exp12]
private lemma exp12_1 : exp12 1 = 1 := by simp [exp12]
private lemma exp12_2 : exp12 2 = 1 := by simp [exp12]

/-- Predicate that every monomial in the support of `f : Poly3` has positive exponent in variable
`c : Fin 3` (equivalent to `X c ∣ f`). -/
private def HasPosExp (c : Fin 3) (f : Poly3) : Prop :=
  ∀ d : Fin 3 →₀ ℕ, f.coeff d ≠ 0 → 1 ≤ d c

private lemma hasPosExp_zero (c : Fin 3) : HasPosExp c 0 :=
  fun d h ↦ (h (poly3_coeff_zero d)).elim

private lemma hasPosExp_add {c : Fin 3} {f g : Poly3} (hf : HasPosExp c f) (hg : HasPosExp c g) :
    HasPosExp c (f + g) := fun d hd ↦ by
  rw [poly3_coeff_add] at hd
  by_cases hfd : f.coeff d = 0
  · rw [hfd, zero_add] at hd
    exact hg d hd
  · exact hf d hfd

private lemma hasPosExp_mul_right {c : Fin 3} (a : Poly3) {f : Poly3} (hf : HasPosExp c f) :
    HasPosExp c (a * f) := fun d hd ↦ by
  rw [MvPolynomial.coeff_mul] at hd
  rcases Finset.exists_ne_zero_of_sum_ne_zero hd with ⟨x, hx_mem, hx_ne⟩
  have hmem := Finset.mem_antidiagonal.mp hx_mem
  have hf2 : f.coeff x.2 ≠ 0 := right_ne_zero_of_mul hx_ne
  have hle : 1 ≤ x.2 c := hf x.2 hf2
  have hsum : x.1 c + x.2 c = d c := congrFun (congrArg DFunLike.coe hmem) c
  omega

private lemma hasPosExp_mul_left {c : Fin 3} {f : Poly3} (hf : HasPosExp c f) (a : Poly3) :
    HasPosExp c (f * a) := by
  rw [mul_comm]
  exact hasPosExp_mul_right a hf

private lemma hasPosExp_mul_iff (c : Fin 3) (f g : Poly3) :
    HasPosExp c (f * g) ↔ HasPosExp c f ∨ HasPosExp c g := by
  classical
  refine ⟨fun hfg ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    rcases not_or.mp hnot with ⟨hf, hg⟩
    unfold HasPosExp at hf hg
    push Not at hf hg
    rcases hf with ⟨df₀, hdf₀_ne, hdf₀_lt⟩
    rcases hg with ⟨dg₀, hdg₀_ne, hdg₀_lt⟩
    let U : Finset (Fin 3 →₀ ℕ) := f.support ∪ g.support
    let B : ℕ := U.sup (fun d ↦ d 0 + d 1 + d 2) + 1
    let enc (d : Fin 3 →₀ ℕ) : ℕ := (d 0 * B + d 1) * B + d 2
    have henc_add : ∀ x y : Fin 3 →₀ ℕ, enc (x + y) = enc x + enc y := fun x y ↦ by
      simp only [enc, Finsupp.add_apply]
      ring
    have henc_inj : ∀ {x y : Fin 3 →₀ ℕ}, x ∈ U → y ∈ U → enc x = enc y → x = y := by
      intro x y hx hy heq
      have hx_le : x 0 + x 1 + x 2 ≤ U.sup (fun d ↦ d 0 + d 1 + d 2) :=
        Finset.le_sup (f := fun d : Fin 3 →₀ ℕ ↦ d 0 + d 1 + d 2) hx
      have hy_le : y 0 + y 1 + y 2 ≤ U.sup (fun d ↦ d 0 + d 1 + d 2) :=
        Finset.le_sup (f := fun d : Fin 3 →₀ ℕ ↦ d 0 + d 1 + d 2) hy
      have hx1 : x 1 < B := by omega
      have hx2 : x 2 < B := by omega
      have hy1 : y 1 < B := by omega
      have hy2 : y 2 < B := by omega
      rcases nat_mul_add_inj hx2 hy2 heq with ⟨heq01, h2⟩
      rcases nat_mul_add_inj hx1 hy1 heq01 with ⟨h0, h1⟩
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    let Sf : Finset (Fin 3 →₀ ℕ) := f.support.filter (fun d ↦ d c = 0)
    let Sg : Finset (Fin 3 →₀ ℕ) := g.support.filter (fun d ↦ d c = 0)
    have hSf : Sf.Nonempty := ⟨df₀, Finset.mem_filter.mpr
      ⟨MvPolynomial.mem_support_iff.mpr hdf₀_ne, by omega⟩⟩
    have hSg : Sg.Nonempty := ⟨dg₀, Finset.mem_filter.mpr
      ⟨MvPolynomial.mem_support_iff.mpr hdg₀_ne, by omega⟩⟩
    rcases Finset.exists_min_image Sf enc hSf with ⟨d₁, hd₁_mem, hd₁_min⟩
    rcases Finset.exists_min_image Sg enc hSg with ⟨d₂, hd₂_mem, hd₂_min⟩
    rcases Finset.mem_filter.mp hd₁_mem with ⟨hd₁_supp, hd₁_c⟩
    rcases Finset.mem_filter.mp hd₂_mem with ⟨hd₂_supp, hd₂_c⟩
    have hprod_ne : (f * g).coeff (d₁ + d₂) ≠ 0 := by
      rw [MvPolynomial.coeff_mul]
      have hmem_anti : (d₁, d₂) ∈ Finset.antidiagonal (d₁ + d₂) :=
        Finset.mem_antidiagonal.mpr rfl
      rw [Finset.sum_eq_single (d₁, d₂)]
      · exact zmod2_mul_ne_zero (MvPolynomial.mem_support_iff.mp hd₁_supp)
          (MvPolynomial.mem_support_iff.mp hd₂_supp)
      · intro x hx hne
        by_contra hmul_ne
        have hx1_supp : x.1 ∈ f.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul_ne)
        have hx2_supp : x.2 ∈ g.support :=
          MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul_ne)
        have hsum : x.1 + x.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp hx
        have hsum_c : x.1 c + x.2 c = d₁ c + d₂ c := by
          have hc := congrFun (congrArg DFunLike.coe hsum) c
          simpa only [Finsupp.add_apply] using hc
        have hx1_Sf : x.1 ∈ Sf := Finset.mem_filter.mpr ⟨hx1_supp, by omega⟩
        have hx2_Sg : x.2 ∈ Sg := Finset.mem_filter.mpr ⟨hx2_supp, by omega⟩
        have hle1 : enc d₁ ≤ enc x.1 := hd₁_min x.1 hx1_Sf
        have hle2 : enc d₂ ≤ enc x.2 := hd₂_min x.2 hx2_Sg
        have henc_sum : enc x.1 + enc x.2 = enc d₁ + enc d₂ := by
          rw [← henc_add, ← henc_add, hsum]
        have heq1 : x.1 = d₁ := henc_inj (Finset.mem_union_left _ hx1_supp)
          (Finset.mem_union_left _ hd₁_supp) (by omega)
        have heq2 : x.2 = d₂ := henc_inj (Finset.mem_union_right _ hx2_supp)
          (Finset.mem_union_right _ hd₂_supp) (by omega)
        exact hne (Prod.ext heq1 heq2)
      · intro hnot_mem
        exact (hnot_mem hmem_anti).elim
    have hpos := hfg (d₁ + d₂) hprod_ne
    simp only [Finsupp.add_apply, hd₁_c, hd₂_c] at hpos
    omega
  · rcases h with hf | hg
    · exact hasPosExp_mul_left hf g
    · exact hasPosExp_mul_right f hg

/-- Monomial exponent `d` has fewer than two positive coordinates. -/
private def FewPos (d : Fin 3 →₀ ℕ) : Prop :=
  (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 2 = 0) ∨ (d 1 = 0 ∧ d 2 = 0)

/-- Smaller submodule $N_0 = (x_0 x_1 x_2) \times (x_0 x_1 x_2) \le \text{Mod3}$. -/
private noncomputable def submodN0 : Submodule Poly3 Mod3 where
  carrier := {p | (∀ c : Fin 3, HasPosExp c p.1) ∧ (∀ c : Fin 3, HasPosExp c p.2)}
  add_mem' ha hb := ⟨fun c ↦ hasPosExp_add (ha.1 c) (hb.1 c),
    fun c ↦ hasPosExp_add (ha.2 c) (hb.2 c)⟩
  zero_mem' := ⟨hasPosExp_zero, hasPosExp_zero⟩
  smul_mem' a _ hp := ⟨fun c ↦ hasPosExp_mul_right a (hp.1 c),
    fun c ↦ hasPosExp_mul_right a (hp.2 c)⟩

/-- Larger submodule $N_1 \le \text{Mod3}$ whose three degree-$2$ slices $(x_0 x_1, 0)$,
$(0, x_0 x_2)$, $(x_1 x_2, x_1 x_2)$ correspond to the three proper lines of $\mathbb{F}_2^2$. -/
private noncomputable def submodN1 : Submodule Poly3 Mod3 where
  carrier := {p |
    (∀ d : Fin 3 →₀ ℕ, FewPos d → p.1.coeff d = 0 ∧ p.2.coeff d = 0) ∧
    p.2.coeff exp01 = 0 ∧
    p.1.coeff exp02 = 0 ∧
    p.1.coeff exp12 = p.2.coeff exp12}
  add_mem' {p q} hp hq := by
    refine ⟨fun d hd ↦ ?_, ?_, ?_, ?_⟩
    · simp [(hp.1 d hd).1, (hq.1 d hd).1, (hp.1 d hd).2, (hq.1 d hd).2]
    · simp [hp.2.1, hq.2.1]
    · simp [hp.2.2.1, hq.2.2.1]
    · simp [hp.2.2.2, hq.2.2.2]
  zero_mem' := ⟨fun d _ ↦ ⟨poly3_coeff_zero d, poly3_coeff_zero d⟩,
    poly3_coeff_zero exp01, poly3_coeff_zero exp02, rfl⟩
  smul_mem' a p hp := by
    have hfew_add : ∀ {x y : Fin 3 →₀ ℕ}, FewPos (x + y) → FewPos y := by
      rintro x y (⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩)
      · rw [Finsupp.add_apply] at h0 h1
        exact Or.inl ⟨by omega, by omega⟩
      · rw [Finsupp.add_apply] at h0 h2
        exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · rw [Finsupp.add_apply] at h1 h2
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    refine ⟨fun d hd ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · change (a * p.1).coeff d = 0
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hy : FewPos x.2 := hfew_add (Finset.mem_antidiagonal.mp hx ▸ hd)
      rw [(hp.1 x.2 hy).1, mul_zero]
    · change (a * p.2).coeff d = 0
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hy : FewPos x.2 := hfew_add (Finset.mem_antidiagonal.mp hx ▸ hd)
      rw [(hp.1 x.2 hy).2, mul_zero]
    · change (a * p.2).coeff exp01 = 0
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 = 0
      · have hx2 : x.2 = exp01 := by rwa [hx1, zero_add] at hsum
        rw [hx2, hp.2.1, mul_zero]
      · have hy : FewPos x.2 := by
          have h0 := congrFun (congrArg DFunLike.coe hsum) 0
          have h1 := congrFun (congrArg DFunLike.coe hsum) 1
          have h2 := congrFun (congrArg DFunLike.coe hsum) 2
          simp only [Finsupp.coe_add, Pi.add_apply, exp01_0, exp01_1, exp01_2] at h0 h1 h2
          have hpos : x.1 0 ≠ 0 ∨ x.1 1 ≠ 0 ∨ x.1 2 ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hx1
            ext i
            fin_cases i
            · exact hall.1
            · exact hall.2.1
            · exact hall.2.2
          unfold FewPos
          omega
        rw [(hp.1 x.2 hy).2, mul_zero]
    · change (a * p.1).coeff exp02 = 0
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 = 0
      · have hx2 : x.2 = exp02 := by rwa [hx1, zero_add] at hsum
        rw [hx2, hp.2.2.1, mul_zero]
      · have hy : FewPos x.2 := by
          have h0 := congrFun (congrArg DFunLike.coe hsum) 0
          have h1 := congrFun (congrArg DFunLike.coe hsum) 1
          have h2 := congrFun (congrArg DFunLike.coe hsum) 2
          simp only [Finsupp.coe_add, Pi.add_apply, exp02_0, exp02_1, exp02_2] at h0 h1 h2
          have hpos : x.1 0 ≠ 0 ∨ x.1 1 ≠ 0 ∨ x.1 2 ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hx1
            ext i
            fin_cases i
            · exact hall.1
            · exact hall.2.1
            · exact hall.2.2
          unfold FewPos
          omega
        rw [(hp.1 x.2 hy).1, mul_zero]
    · change (a * p.1).coeff exp12 = (a * p.2).coeff exp12
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : x.1 = 0
      · have hx2 : x.2 = exp12 := by rwa [hx1, zero_add] at hsum
        rw [hx2, hp.2.2.2]
      · have hy : FewPos x.2 := by
          have h0 := congrFun (congrArg DFunLike.coe hsum) 0
          have h1 := congrFun (congrArg DFunLike.coe hsum) 1
          have h2 := congrFun (congrArg DFunLike.coe hsum) 2
          simp only [Finsupp.coe_add, Pi.add_apply, exp12_0, exp12_1, exp12_2] at h0 h1 h2
          have hpos : x.1 0 ≠ 0 ∨ x.1 1 ≠ 0 ∨ x.1 2 ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hx1
            ext i
            fin_cases i
            · exact hall.1
            · exact hall.2.1
            · exact hall.2.2
          unfold FewPos
          omega
        rw [(hp.1 x.2 hy).1, (hp.1 x.2 hy).2]

private lemma submodN0_le_submodN1 : submodN0 ≤ submodN1 := by
  intro p hp
  have hvanish : ∀ (w : Poly3), (∀ c : Fin 3, HasPosExp c w) →
      ∀ d : Fin 3 →₀ ℕ, (d 0 = 0 ∨ d 1 = 0 ∨ d 2 = 0) → w.coeff d = 0 := by
    intro w hw d hd
    by_contra hne
    have h0 := hw 0 d hne
    have h1 := hw 1 d hne
    have h2 := hw 2 d hne
    omega
  refine ⟨fun d hd ↦ ?_, ?_, ?_, ?_⟩
  · have hor : d 0 = 0 ∨ d 1 = 0 ∨ d 2 = 0 := by unfold FewPos at hd; omega
    exact ⟨hvanish p.1 hp.1 d hor, hvanish p.2 hp.2 d hor⟩
  · exact hvanish p.2 hp.2 exp01 (Or.inr (Or.inr exp01_2))
  · exact hvanish p.1 hp.1 exp02 (Or.inr (Or.inl exp02_1))
  · rw [hvanish p.1 hp.1 exp12 (Or.inl exp12_0), hvanish p.2 hp.2 exp12 (Or.inl exp12_0)]

/-- 12-variable Boolean pigeonhole helper for `submodN0` vs `submodN1` pair products. -/
private lemma bool12_cover
    (d10 d11 d12 d20 d21 d22 d30 d31 d32 u0 u1 u2 : Bool)
    (hc0 : (d10 || d20 || d30 || u0) = true)
    (hc1 : (d11 || d21 || d31 || u1) = true)
    (hc2 : (d12 || d22 || d32 || u2) = true) :
    (((d10 || d20 || u0) && (d11 || d21 || u1) && (d12 || d22 || u2)) = true) ∨
    (((d10 || d30 || u0) && (d11 || d31 || u1) && (d12 || d32 || u2)) = true) ∨
    (((d20 || d30 || u0) && (d21 || d31 || u1) && (d22 || d32 || u2)) = true) ∨
    ((((d10 || d20) && (d11 || d21)) ||
      ((d10 || d30) && (d11 || d31)) ||
      ((d20 || d30) && (d21 || d31))) &&
     (((d10 || d20) && (d12 || d22)) ||
      ((d10 || d30) && (d12 || d32)) ||
      ((d20 || d30) && (d22 || d32))) &&
     (((d11 || d21) && (d12 || d22)) ||
      ((d11 || d31) && (d12 || d32)) ||
      ((d21 || d31) && (d22 || d32))) = true) := by
  revert d10 d11 d12 d20 d21 d22 d30 d31 d32 u0 u1 u2 hc0 hc1 hc2
  decide

private lemma coeff_mul_eq_zero_of_pos_at_zero_exp {c : Fin 3} {p : Poly3}
    (hp : HasPosExp c p) (w : Poly3) {d : Fin 3 →₀ ℕ} (hd : d c = 0) :
    (p * w).coeff d = 0 := by
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  by_cases hx1 : p.coeff x.1 = 0
  · rw [hx1, zero_mul]
  · have h1 := hp x.1 hx1
    have hsc := congrFun (congrArg DFunLike.coe (Finset.mem_antidiagonal.mp hx)) c
    simp only [Finsupp.coe_add, Pi.add_apply, hd] at hsc
    omega

private lemma fewPos_zero_of_ne {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) {d : Fin 3 →₀ ℕ}
    (hd : FewPos d) : d c₁ = 0 ∨ d c₂ = 0 := by
  have hc1 : c₁ = 0 ∨ c₁ = 1 ∨ c₁ = 2 := by fin_cases c₁ <;> simp
  have hc2 : c₂ = 0 ∨ c₂ = 1 ∨ c₂ = 2 := by fin_cases c₂ <;> simp
  rcases hc1 with rfl | rfl | rfl <;> rcases hc2 with rfl | rfl | rfl
  · exact (hc rfl).elim
  · rcases hd with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩; exacts [Or.inl h0, Or.inl h0, Or.inr h1]
  · rcases hd with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2⟩; exacts [Or.inl h0, Or.inl h0, Or.inr h2]
  · rcases hd with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩; exacts [Or.inr h0, Or.inr h0, Or.inl h1]
  · exact (hc rfl).elim
  · rcases hd with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨h1, _⟩; exacts [Or.inl h1, Or.inr h2, Or.inl h1]
  · rcases hd with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h2⟩; exacts [Or.inr h0, Or.inr h0, Or.inl h2]
  · rcases hd with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h2⟩; exacts [Or.inr h1, Or.inl h2, Or.inl h2]
  · exact (hc rfl).elim

private lemma coeff_mul_eq_zero_of_two_pos {c₁ c₂ : Fin 3} (hc : c₁ ≠ c₂) {p : Poly3}
    (hp1 : HasPosExp c₁ p) (hp2 : HasPosExp c₂ p) (w : Poly3) {d : Fin 3 →₀ ℕ} (hd : FewPos d) :
    (p * w).coeff d = 0 := by
  rcases fewPos_zero_of_ne hc hd with hd1 | hd2
  · exact coeff_mul_eq_zero_of_pos_at_zero_exp hp1 w hd1
  · exact coeff_mul_eq_zero_of_pos_at_zero_exp hp2 w hd2

private lemma coeff_mul_congr_of_coeff_zero_eq {c₁ c₂ : Fin 3} {p w₁ w₂ : Poly3}
    (hp1 : HasPosExp c₁ p) (hp2 : HasPosExp c₂ p) {d : Fin 3 →₀ ℕ}
    (hd : ∀ i : Fin 3, d i ≤ if i = c₁ ∨ i = c₂ then 1 else 0)
    (hw : w₁.coeff 0 = w₂.coeff 0) :
    (p * w₁).coeff d = (p * w₂).coeff d := by
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  by_cases hx1 : p.coeff x.1 = 0
  · rw [hx1, zero_mul, zero_mul]
  · have hx2 : x.2 = 0 := by
      ext i
      have hsi := congrFun (congrArg DFunLike.coe (Finset.mem_antidiagonal.mp hx)) i
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hsi ⊢
      have hdi := hd i
      by_cases hi1 : i = c₁
      · subst hi1
        have hpos := hp1 x.1 hx1
        split_ifs at hdi <;> omega
      · by_cases hi2 : i = c₂
        · subst hi2
          have hpos := hp2 x.1 hx1
          split_ifs at hdi <;> omega
        · split_ifs at hdi <;> omega
    rw [hx2, hw]

private lemma smul_mem_submodN1_of_pos01 {p : Poly3} (hp0 : HasPosExp 0 p) (hp1 : HasPosExp 1 p)
    {m : Mod3} (hm : m.2.coeff 0 = 0) : p • m ∈ submodN1 := by
  have hd01 : ∀ i : Fin 3, exp01 i ≤ if i = 0 ∨ i = 1 then 1 else 0 := by
    intro i; fin_cases i <;> simp [exp01_0, exp01_1, exp01_2]
  have hw : m.2.coeff 0 = (0 : Poly3).coeff 0 := by rw [hm, poly3_coeff_zero]
  refine ⟨fun _ hd ↦ ⟨coeff_mul_eq_zero_of_two_pos (by decide) hp0 hp1 m.1 hd,
    coeff_mul_eq_zero_of_two_pos (by decide) hp0 hp1 m.2 hd⟩, ?_,
    coeff_mul_eq_zero_of_pos_at_zero_exp hp1 m.1 exp02_1, ?_⟩
  · change (p * m.2).coeff exp01 = 0
    rw [coeff_mul_congr_of_coeff_zero_eq hp0 hp1 hd01 hw, mul_zero, poly3_coeff_zero]
  · change (p * m.1).coeff exp12 = (p * m.2).coeff exp12
    rw [coeff_mul_eq_zero_of_pos_at_zero_exp hp0 m.1 exp12_0,
      coeff_mul_eq_zero_of_pos_at_zero_exp hp0 m.2 exp12_0]

private lemma smul_mem_submodN1_of_pos02 {p : Poly3} (hp0 : HasPosExp 0 p) (hp2 : HasPosExp 2 p)
    {m : Mod3} (hm : m.1.coeff 0 = 0) : p • m ∈ submodN1 := by
  have hd02 : ∀ i : Fin 3, exp02 i ≤ if i = 0 ∨ i = 2 then 1 else 0 := by
    intro i; fin_cases i <;> simp [exp02_0, exp02_1, exp02_2]
  have hw : m.1.coeff 0 = (0 : Poly3).coeff 0 := by rw [hm, poly3_coeff_zero]
  refine ⟨fun _ hd ↦ ⟨coeff_mul_eq_zero_of_two_pos (by decide) hp0 hp2 m.1 hd,
    coeff_mul_eq_zero_of_two_pos (by decide) hp0 hp2 m.2 hd⟩,
    coeff_mul_eq_zero_of_pos_at_zero_exp hp2 m.2 exp01_2, ?_, ?_⟩
  · change (p * m.1).coeff exp02 = 0
    rw [coeff_mul_congr_of_coeff_zero_eq hp0 hp2 hd02 hw, mul_zero, poly3_coeff_zero]
  · change (p * m.1).coeff exp12 = (p * m.2).coeff exp12
    rw [coeff_mul_eq_zero_of_pos_at_zero_exp hp0 m.1 exp12_0,
      coeff_mul_eq_zero_of_pos_at_zero_exp hp0 m.2 exp12_0]

private lemma smul_mem_submodN1_of_pos12 {p : Poly3} (hp1 : HasPosExp 1 p) (hp2 : HasPosExp 2 p)
    {m : Mod3} (hm : m.1.coeff 0 = m.2.coeff 0) : p • m ∈ submodN1 := by
  have hd12 : ∀ i : Fin 3, exp12 i ≤ if i = 1 ∨ i = 2 then 1 else 0 := by
    intro i; fin_cases i <;> simp [exp12_0, exp12_1, exp12_2]
  refine ⟨fun _ hd ↦ ⟨coeff_mul_eq_zero_of_two_pos (by decide) hp1 hp2 m.1 hd,
    coeff_mul_eq_zero_of_two_pos (by decide) hp1 hp2 m.2 hd⟩,
    coeff_mul_eq_zero_of_pos_at_zero_exp hp2 m.2 exp01_2,
    coeff_mul_eq_zero_of_pos_at_zero_exp hp1 m.1 exp02_1, ?_⟩
  · exact coeff_mul_congr_of_coeff_zero_eq hp1 hp2 hd12 hm

/-- Key module-absorption lemma: if `(b₁ * b₂ * b₃) • m ∈ submodN0`, then one of `(b₁ * b₂) • m`,
`(b₁ * b₃) • m`, `(b₂ * b₃) • m` belongs to `submodN1`. -/
private lemma pair_smul_mem_submodN1 {b₁ b₂ b₃ : Poly3} {m : Mod3}
    (hm : (b₁ * b₂ * b₃) • m ∈ submodN0) :
    (b₁ * b₂) • m ∈ submodN1 ∨ (b₁ * b₃) • m ∈ submodN1 ∨ (b₂ * b₃) • m ∈ submodN1 := by
  classical
  let d1 (c : Fin 3) : Bool := decide (HasPosExp c b₁)
  let d2 (c : Fin 3) : Bool := decide (HasPosExp c b₂)
  let d3 (c : Fin 3) : Bool := decide (HasPosExp c b₃)
  let du (c : Fin 3) : Bool := decide (HasPosExp c m.1 ∧ HasPosExp c m.2)
  have hcov : ∀ c : Fin 3, (d1 c || d2 c || d3 c || du c) = true := by
    intro c
    have h1 := hm.1 c
    have h2 := hm.2 c
    change HasPosExp c (b₁ * b₂ * b₃ * m.1) at h1
    change HasPosExp c (b₁ * b₂ * b₃ * m.2) at h2
    rw [hasPosExp_mul_iff, hasPosExp_mul_iff, hasPosExp_mul_iff] at h1 h2
    simp only [d1, d2, d3, du, Bool.or_eq_true, decide_eq_true_eq]
    tauto
  have hpair_n0 : ∀ {p q : Poly3},
      (∀ c : Fin 3, HasPosExp c p ∨ HasPosExp c q ∨ (HasPosExp c m.1 ∧ HasPosExp c m.2)) →
      (p * q) • m ∈ submodN1 := by
    intro p q hall
    apply submodN0_le_submodN1
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · change HasPosExp c (p * q * m.1)
      rcases hall c with hp | hq | hmu
      · exact hasPosExp_mul_left (hasPosExp_mul_left hp q) m.1
      · exact hasPosExp_mul_left (hasPosExp_mul_right p hq) m.1
      · exact hasPosExp_mul_right (p * q) hmu.1
    · change HasPosExp c (p * q * m.2)
      rcases hall c with hp | hq | hmu
      · exact hasPosExp_mul_left (hasPosExp_mul_left hp q) m.2
      · exact hasPosExp_mul_left (hasPosExp_mul_right p hq) m.2
      · exact hasPosExp_mul_right (p * q) hmu.2
  rcases bool12_cover (d1 0) (d1 1) (d1 2) (d2 0) (d2 1) (d2 2) (d3 0) (d3 1) (d3 2)
      (du 0) (du 1) (du 2) (hcov 0) (hcov 1) (hcov 2) with h12 | h13 | h23 | hcov_pairs
  · left
    refine hpair_n0 fun c ↦ ?_
    simp only [d1, d2, du, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h12
    fin_cases c
    · tauto
    · tauto
    · tauto
  · right
    left
    refine hpair_n0 fun c ↦ ?_
    simp only [d1, d3, du, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h13
    fin_cases c
    · tauto
    · tauto
    · tauto
  · right
    right
    refine hpair_n0 fun c ↦ ?_
    simp only [d2, d3, du, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h23
    fin_cases c
    · tauto
    · tauto
    · tauto
  · simp only [d1, d2, d3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcov_pairs
    rcases hcov_pairs with ⟨⟨h01, h02⟩, h12⟩
    have hzmod2 : m.2.coeff 0 = 0 ∨ m.1.coeff 0 = 0 ∨ m.1.coeff 0 = m.2.coeff 0 := by
      have h_all : ∀ α β : ZMod 2, β = 0 ∨ α = 0 ∨ α = β := by decide
      exact h_all (m.1.coeff 0) (m.2.coeff 0)
    have hmul_pos : ∀ {c : Fin 3} {p q : Poly3},
        HasPosExp c p ∨ HasPosExp c q → HasPosExp c (p * q) := by
      rintro c p q (hp | hq)
      · exact hasPosExp_mul_left hp q
      · exact hasPosExp_mul_right p hq
    rcases hzmod2 with hv0 | hu0 | huv
    · rcases h01 with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
      · exact Or.inl (smul_mem_submodN1_of_pos01 (hmul_pos ha) (hmul_pos hb) hv0)
      · exact Or.inr (Or.inl (smul_mem_submodN1_of_pos01 (hmul_pos ha) (hmul_pos hb) hv0))
      · exact Or.inr (Or.inr (smul_mem_submodN1_of_pos01 (hmul_pos ha) (hmul_pos hb) hv0))
    · rcases h02 with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
      · exact Or.inl (smul_mem_submodN1_of_pos02 (hmul_pos ha) (hmul_pos hb) hu0)
      · exact Or.inr (Or.inl (smul_mem_submodN1_of_pos02 (hmul_pos ha) (hmul_pos hb) hu0))
      · exact Or.inr (Or.inr (smul_mem_submodN1_of_pos02 (hmul_pos ha) (hmul_pos hb) hu0))
    · rcases h12 with (⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨ha, hb⟩
      · exact Or.inl (smul_mem_submodN1_of_pos12 (hmul_pos ha) (hmul_pos hb) huv)
      · exact Or.inr (Or.inl (smul_mem_submodN1_of_pos12 (hmul_pos ha) (hmul_pos hb) huv))
      · exact Or.inr (Or.inr (smul_mem_submodN1_of_pos12 (hmul_pos ha) (hmul_pos hb) huv))

private lemma poly3_mul_ne_zero {f g : Poly3} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := by
  classical
  have hSf : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  have hSg : g.support.Nonempty := MvPolynomial.support_nonempty.mpr hg
  let U : Finset (Fin 3 →₀ ℕ) := f.support ∪ g.support
  let B : ℕ := U.sup (fun d ↦ d 0 + d 1 + d 2) + 1
  let enc (d : Fin 3 →₀ ℕ) : ℕ := (d 0 * B + d 1) * B + d 2
  have henc_add : ∀ x y : Fin 3 →₀ ℕ, enc (x + y) = enc x + enc y := fun x y ↦ by
    simp only [enc, Finsupp.add_apply]
    ring
  have henc_inj : ∀ {x y : Fin 3 →₀ ℕ}, x ∈ U → y ∈ U → enc x = enc y → x = y := by
    intro x y hx hy heq
    have hx_le : x 0 + x 1 + x 2 ≤ U.sup (fun d ↦ d 0 + d 1 + d 2) :=
      Finset.le_sup (f := fun d : Fin 3 →₀ ℕ ↦ d 0 + d 1 + d 2) hx
    have hy_le : y 0 + y 1 + y 2 ≤ U.sup (fun d ↦ d 0 + d 1 + d 2) :=
      Finset.le_sup (f := fun d : Fin 3 →₀ ℕ ↦ d 0 + d 1 + d 2) hy
    rcases nat_mul_add_inj (by omega) (by omega) heq with ⟨heq01, h2⟩
    rcases nat_mul_add_inj (by omega) (by omega) heq01 with ⟨h0, h1⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rcases Finset.exists_min_image f.support enc hSf with ⟨d₁, hd₁_supp, hd₁_min⟩
  rcases Finset.exists_min_image g.support enc hSg with ⟨d₂, hd₂_supp, hd₂_min⟩
  intro hzero
  have hc_ne : (f * g).coeff (d₁ + d₂) ≠ 0 := by
    rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
    · exact zmod2_mul_ne_zero (MvPolynomial.mem_support_iff.mp hd₁_supp)
        (MvPolynomial.mem_support_iff.mp hd₂_supp)
    · intro x hx hne
      by_contra hmul_ne
      have hx1 : x.1 ∈ f.support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul_ne)
      have hx2 : x.2 ∈ g.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul_ne)
      have hle1 : enc d₁ ≤ enc x.1 := hd₁_min x.1 hx1
      have hle2 : enc d₂ ≤ enc x.2 := hd₂_min x.2 hx2
      have henc_sum : enc x.1 + enc x.2 = enc d₁ + enc d₂ := by
        rw [← henc_add, ← henc_add, Finset.mem_antidiagonal.mp hx]
      have heq1 : x.1 = d₁ :=
        henc_inj (Finset.mem_union_left _ hx1) (Finset.mem_union_left _ hd₁_supp) (by omega)
      have heq2 : x.2 = d₂ :=
        henc_inj (Finset.mem_union_right _ hx2) (Finset.mem_union_right _ hd₂_supp) (by omega)
      exact hne (Prod.ext heq1 heq2)
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  have hc0 : (f * g).coeff (d₁ + d₂) = 0 := by rw [hzero, poly3_coeff_zero]
  exact hc_ne hc0

private lemma poly3_prod_eq_zero_exists {ι : Type*} [Fintype ι] (u : ι → Poly3)
    (h : ∏ i, u i = 0) : ∃ i : ι, u i = 0 := by
  classical
  by_contra hnot
  push Not at hnot
  have hne : ∀ s : Finset ι, (∀ i ∈ s, u i ≠ 0) → ∏ i ∈ s, u i ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      exact poly3_mul_ne_zero (hs a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
  exact hne Finset.univ (fun i _ ↦ hnot i) h

private lemma fin4_compl_three (i₀ : Fin 4) :
    ∃ idx : Fin 3 → Fin 4, Function.Injective idx ∧ (∀ k, idx k ≠ i₀) ∧
      (Finset.univ : Finset (Fin 4)) =
        insert i₀ (insert (idx 0) (insert (idx 1) {idx 2})) := by
  fin_cases i₀
  · refine ⟨![1, 2, 3], by decide, by decide, ?_⟩
    ext x
    fin_cases x <;> simp
  · refine ⟨![0, 2, 3], by decide, by decide, ?_⟩
    ext x
    fin_cases x <;> simp
  · refine ⟨![0, 1, 3], by decide, by decide, ?_⟩
    ext x
    fin_cases x <;> simp
  · refine ⟨![0, 1, 2], by decide, by decide, ?_⟩
    ext x
    fin_cases x <;> simp

/-- Ring-induced `(2, 2)`-hyperring instance on the square-zero extension `Ext3`. -/
noncomputable local instance instHyperExt3 : CommKrasnerMNHyperring 2 2 Ext3 :=
  CommKrasnerMNHyperring.ofCommRing 2 2 (by decide) (by decide) Ext3

private noncomputable def hypQ0 : Hyperideal 2 2 Ext3 :=
  idealHyperideal 2 2 (by decide) (by decide) (SqZeroExt.zeroIdeal submodN0)

private noncomputable def hypQ1 : Hyperideal 2 2 Ext3 :=
  idealHyperideal 2 2 (by decide) (by decide) (SqZeroExt.zeroIdeal submodN1)

private noncomputable def deltaExt3 : HyperidealExpansion 2 2 Ext3 where
  toFun J := @ite _ (J ≤ hypQ1) (Classical.propDecidable _) hypQ1 ⊤
  le_apply' J := by
    split_ifs with h
    · exact h
    · exact le_top
  mono' J₁ J₂ hle := by
    dsimp only
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact le_top
    · exact absurd (hle.trans h2) h1
    · exact le_rfl

private lemma deltaExt3_hypQ0 : deltaExt3 hypQ0 = hypQ1 := by
  have hle : hypQ0 ≤ hypQ1 := by
    intro x hx
    rw [hypQ0, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal] at hx
    rw [hypQ1, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal]
    exact ⟨hx.1, submodN0_le_submodN1 hx.2⟩
  change (@ite _ (hypQ0 ≤ hypQ1) (Classical.propDecidable _) hypQ1 ⊤) = hypQ1
  simp [hle]

/-- `hypQ0` is $(3, 2)$-absorbing `deltaExt3`-semiprimary on `Ext3`. -/
private theorem isThreeTwoAbsorbing_hypQ0 :
    IsTNAbsorbingDeltaSemiprimary deltaExt3 3 hypQ0 := by
  rw [isTNAbsorbingDeltaSemiprimary_iff_finsetProd]
  refine ⟨by decide, ?_, fun r hr ↦ ?_⟩
  · rw [Hyperideal.ne_top_iff_one_not_mem, hypQ0, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
      ofCommRing_one (m := 2) (n := 2) (by decide) (by decide)]
    rintro ⟨h1, _⟩
    exact one_ne_zero h1
  · rw [deltaExt3_hypQ0]
    rw [hypQ0, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
      ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
      SqZeroExt.finset_prod_fst] at hr
    rcases poly3_prod_eq_zero_exists (fun i ↦ (r i).fst) hr.1 with ⟨i₀, hi₀⟩
    by_cases htwo : ∃ j₀ : Fin 4, j₀ ≠ i₀ ∧ (r j₀).fst = 0
    · rcases htwo with ⟨j₀, hj₀_ne, hj₀⟩
      let S₀ : Finset (Fin 4) := {i₀, j₀}
      have hcard₀ : S₀.card ≤ 3 :=
        (Finset.card_insert_le i₀ ({j₀} : Finset (Fin 4))).trans (by simp)
      rcases Finset.exists_superset_card_eq hcard₀ (by decide) with ⟨S, hS₀, hcardS⟩
      refine ⟨S, hcardS, ?_⟩
      rw [hypQ1, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
        ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide)]
      have hiS : i₀ ∈ S := hS₀ (by simp [S₀])
      have hj_er : j₀ ∈ S.erase i₀ := Finset.mem_erase.mpr ⟨hj₀_ne, hS₀ (by simp [S₀])⟩
      have hprod0 : ∏ k ∈ S, r k = 0 := by
        rw [← Finset.mul_prod_erase S r hiS, ← Finset.mul_prod_erase (S.erase i₀) r hj_er,
          ← mul_assoc]
        have hmul0 : r i₀ * r j₀ = 0 :=
          SqZeroExt.ext (by simp [hi₀]) (by simp [hi₀, hj₀])
        rw [hmul0, zero_mul]
      rw [hprod0]
      exact ⟨rfl, submodN1.zero_mem⟩
    · rcases fin4_compl_three i₀ with ⟨idx, hidx_inj, hidx_ne, huniv_eq⟩
      have h01 : idx 0 ≠ idx 1 := fun h ↦ absurd (hidx_inj h) (by decide)
      have h02 : idx 0 ≠ idx 2 := fun h ↦ absurd (hidx_inj h) (by decide)
      have h12 : idx 1 ≠ idx 2 := fun h ↦ absurd (hidx_inj h) (by decide)
      have hi₀_not : i₀ ∉ (insert (idx 0) (insert (idx 1) {idx 2}) : Finset (Fin 4)) := by
        simp [(hidx_ne 0).symm, (hidx_ne 1).symm, (hidx_ne 2).symm]
      have hprod4 : (∏ k : Fin 4, r k) =
          ⟨0, ((r (idx 0)).fst * (r (idx 1)).fst * (r (idx 2)).fst) • (r i₀).snd⟩ := by
        rw [huniv_eq, Finset.prod_insert hi₀_not, Finset.prod_insert (by simp [h01, h02]),
          Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
        exact SqZeroExt.ext (by simp [hi₀]) (by simp [hi₀, mul_assoc, mul_smul])
      have hsmul_n0 :
          ((r (idx 0)).fst * (r (idx 1)).fst * (r (idx 2)).fst) • (r i₀).snd ∈ submodN0 := by
        have hsnd := hr.2
        rwa [hprod4] at hsnd
      have hpair3 : ∀ (a b : Fin 3), a ≠ b →
          ((r (idx a)).fst * (r (idx b)).fst) • (r i₀).snd ∈ submodN1 →
          ∃ S : Finset (Fin 4), S.card = 3 ∧
            finsetProd (m := 2) (n := 2) S r ∈ hypQ1 := by
        intro a b hab hmem1
        let S : Finset (Fin 4) := insert i₀ (insert (idx a) {idx b})
        have hi_not : i₀ ∉ (insert (idx a) {idx b} : Finset (Fin 4)) := by
          simp [(hidx_ne a).symm, (hidx_ne b).symm]
        have hab_idx : idx a ≠ idx b := fun h ↦ hab (hidx_inj h)
        have hcardS : S.card = 3 := by
          rw [Finset.card_insert_of_notMem hi_not,
            Finset.card_insert_of_notMem (by simp [hab_idx]), Finset.card_singleton]
        refine ⟨S, hcardS, ?_⟩
        rw [hypQ1, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
          ofCommRing_finsetProd (m := 2) (n := 2) (by decide) (by decide),
          Finset.prod_insert hi_not, Finset.prod_insert (by simp [hab_idx]),
          Finset.prod_singleton]
        refine ⟨by simp [hi₀], ?_⟩
        simpa [hi₀, mul_smul] using hmem1
      rcases pair_smul_mem_submodN1 hsmul_n0 with h1 | h2 | h3
      · exact hpair3 0 1 (by decide) h1
      · exact hpair3 0 2 (by decide) h2
      · exact hpair3 1 2 (by decide) h3

private lemma x01_snd_not_mem_submodN1 :
    ((0 : Poly3), (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly3)) ∉ submodN1 := by
  intro h
  have hv := h.2.1
  change (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly3).coeff exp01 = 0 at hv
  have h1 : (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly3) =
      MvPolynomial.monomial exp01 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, exp01]
  rw [h1, MvPolynomial.coeff_monomial] at hv
  simp at hv

private lemma x02_fst_not_mem_submodN1 :
    ((MvPolynomial.X 0 * MvPolynomial.X 2 : Poly3), (0 : Poly3)) ∉ submodN1 := by
  intro h
  have hu := h.2.2.1
  change (MvPolynomial.X 0 * MvPolynomial.X 2 : Poly3).coeff exp02 = 0 at hu
  have h1 : (MvPolynomial.X 0 * MvPolynomial.X 2 : Poly3) =
      MvPolynomial.monomial exp02 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, exp02]
  rw [h1, MvPolynomial.coeff_monomial] at hu
  simp at hu

private lemma x12_fst_not_mem_submodN1 :
    ((MvPolynomial.X 1 * MvPolynomial.X 2 : Poly3), (0 : Poly3)) ∉ submodN1 := by
  intro h
  have huv := h.2.2.2
  change (MvPolynomial.X 1 * MvPolynomial.X 2 : Poly3).coeff exp12 =
    (0 : Poly3).coeff exp12 at huv
  have h1 : (MvPolynomial.X 1 * MvPolynomial.X 2 : Poly3) =
      MvPolynomial.monomial exp12 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, exp12]
  rw [h1, MvPolynomial.coeff_monomial, poly3_coeff_zero] at huv
  simp at huv

private lemma x012_ne_zero :
    (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : Poly3) ≠ 0 := by
  intro h0
  let e111 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hmon : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : Poly3) =
      MvPolynomial.monomial e111 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
  have hc : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : Poly3).coeff e111 = 0 := by
    rw [h0, poly3_coeff_zero]
  rw [hmon, MvPolynomial.coeff_monomial] at hc
  simp at hc

private lemma hasPosExp_x012 (c : Fin 3) :
    HasPosExp c (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
  have hx_single : ∀ j : Fin 3, HasPosExp j (MvPolynomial.X j : Poly3) := by
    intro j d hd
    rw [MvPolynomial.coeff_X] at hd
    split_ifs at hd with h
    · subst h
      simp
    · exact (hd rfl).elim
  fin_cases c
  · exact hasPosExp_mul_left (hasPosExp_mul_left (hx_single 0) _) _
  · exact hasPosExp_mul_left (hasPosExp_mul_right _ (hx_single 1)) _
  · exact hasPosExp_mul_right _ (hx_single 2)

/-- Counterexample in characteristic $2$ at `m = 2, n = 2, t = 3` (`Ext3`) showing that four
hyperideals `Qs` can satisfy `gIterSet 3 Qs ≠ {0}`, `gIterSet 3 Qs ⊆ Q`, and
`IsFreeDeltaTNZero δ 3 Q Qs` on a $(3, 2)$-absorbing $\delta$-semiprimary hyperideal `Q`, while
no $3$-subfamily has product contained in `δ Q`. -/
theorem counterexample_theorem_2_25 :
    ∃ (δ : HyperidealExpansion 2 2 Ext3) (Q : Hyperideal 2 2 Ext3)
      (Qs : Fin (3 * (2 - 1) + 1) → Hyperideal 2 2 Ext3),
      IsTNAbsorbingDeltaSemiprimary δ 3 Q ∧
      IsWeaklyTNAbsorbingDeltaSemiprimary δ 3 Q ∧
      gIterSet (m := 2) (n := 2) 3 (fun i ↦ (Qs i : Set Ext3)) ≠ {(0 : Ext3)} ∧
      gIterSet (m := 2) (n := 2) 3 (fun i ↦ (Qs i : Set Ext3)) ⊆ (Q : Set Ext3) ∧
      IsFreeDeltaTNZero δ 3 Q Qs ∧
      ¬ (∃ e : Fin ((3 - 1) * (2 - 1) + 1) ↪ Fin (3 * (2 - 1) + 1),
          gIterSet (m := 2) (n := 2) (3 - 1) (fun j ↦ (Qs (e j) : Set Ext3)) ⊆
            (δ Q : Set Ext3)) := by
  let x₀ : Ext3 := ⟨MvPolynomial.X 0, 0⟩
  let x₁ : Ext3 := ⟨MvPolynomial.X 1, 0⟩
  let x₂ : Ext3 := ⟨MvPolynomial.X 2, 0⟩
  let z₀ : Ext3 := ⟨0, 0⟩
  let Q_mod : Hyperideal 2 2 Ext3 :=
    idealHyperideal 2 2 (by decide) (by decide) (SqZeroExt.zeroIdeal ⊤)
  let Qs : Fin 4 → Hyperideal 2 2 Ext3 :=
    ![Hyperideal.spanSingleton x₀, Hyperideal.spanSingleton x₁,
      Hyperideal.spanSingleton x₂, Q_mod]
  have hQ : IsTNAbsorbingDeltaSemiprimary deltaExt3 3 hypQ0 := isThreeTwoAbsorbing_hypQ0
  refine ⟨deltaExt3, hypQ0, Qs, hQ, hQ.isWeakly, ?_, ?_, hQ.isFreeDeltaTNZero Qs, ?_⟩
  · intro heq
    let m10 : Ext3 := ⟨0, ((1 : Poly3), (0 : Poly3))⟩
    have hm_mem : gIter (m := 2) (n := 2) 3 ![x₀, x₁, x₂, m10] ∈
        gIterSet (m := 2) (n := 2) 3 (fun i ↦ (Qs i : Set Ext3)) := by
      rw [mem_gIterSet]
      refine ⟨![x₀, x₁, x₂, m10], fun i ↦ ?_, rfl⟩
      fin_cases i
      · exact Hyperideal.self_mem_spanSingleton x₀
      · exact Hyperideal.self_mem_spanSingleton x₁
      · exact Hyperideal.self_mem_spanSingleton x₂
      · change m10 ∈ Q_mod
        rw [mem_idealHyperideal, SqZeroExt.mem_zeroIdeal]
        exact ⟨rfl, Submodule.mem_top⟩
    rw [heq, Set.mem_singleton_iff,
      ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide)] at hm_mem
    have hp4 : (∏ i : Fin 4, (![x₀, x₁, x₂, m10] : Fin 4 → Ext3) i) =
        x₀ * x₁ * x₂ * m10 := by
      simp [Fin.prod_univ_four, mul_assoc]
    rw [hp4] at hm_mem
    have hsnd1 : (x₀ * x₁ * x₂ * m10).snd.1 =
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
      simp [x₀, x₁, x₂, m10]
    have h0 : (x₀ * x₁ * x₂ * m10).snd.1 = 0 := by
      rw [hm_mem]
      rfl
    exact x012_ne_zero (hsnd1 ▸ h0)
  · intro w hw
    rcases mem_gIterSet.mp hw with ⟨b, hb, rfl⟩
    rcases Hyperideal.mem_spanSingleton.mp (hb 0) with ⟨r₀, hr₀⟩
    rcases Hyperideal.mem_spanSingleton.mp (hb 1) with ⟨r₁, hr₁⟩
    rcases Hyperideal.mem_spanSingleton.mp (hb 2) with ⟨r₂, hr₂⟩
    have hb3 : (b 3).fst = 0 :=
      (SqZeroExt.mem_zeroIdeal.mp ((mem_idealHyperideal (by decide) (by decide)).mp (hb 3))).1
    rw [ofCommRing_binMul (m := 2) (n := 2) (by decide) (by decide)] at hr₀ hr₁ hr₂
    change gIter (m := 2) (n := 2) 3 b ∈ hypQ0
    rw [hypQ0, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
      ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide)]
    have hp4 : (∏ i : Fin 4, b i) = b 0 * b 1 * b 2 * b 3 := by
      simp [Fin.prod_univ_four, mul_assoc]
    rw [hp4, ← hr₀, ← hr₁, ← hr₂]
    refine ⟨by simp [hb3], ?_⟩
    have hsnd : ((r₀ * x₀) * (r₁ * x₁) * (r₂ * x₂) * b 3).snd =
        (r₀.fst * r₁.fst * r₂.fst *
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2)) • (b 3).snd := by
      simp only [SqZeroExt.mul_snd, SqZeroExt.mul_fst, hb3, x₀, x₁, x₂, smul_zero, zero_smul,
        add_zero]
      congr 1
      ring
    rw [hsnd]
    exact ⟨fun c ↦ hasPosExp_mul_left (hasPosExp_mul_right _ (hasPosExp_x012 c)) (b 3).snd.1,
      fun c ↦ hasPosExp_mul_left (hasPosExp_mul_right _ (hasPosExp_x012 c)) (b 3).snd.2⟩
  · rintro ⟨e, he⟩
    rw [deltaExt3_hypQ0] at he
    let S : Finset (Fin 4) := Finset.univ.image e
    have hcardS : S.card = 3 := by
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
    have hcompl : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
      simp [hcardS]
    rcases Finset.card_eq_one.mp hcompl with ⟨k, hk⟩
    have hchoose3 : ∀ (w : Fin 4 → Ext3), (∀ i, i ≠ k → w i ∈ Qs i) →
        ∏ j : Fin 3, w (e j) ∈ SqZeroExt.zeroIdeal submodN1 := by
      intro w hw
      have hmem : gIter (m := 2) (n := 2) 2 (fun j ↦ w (e j)) ∈ hypQ1 := by
        refine he (mem_gIterSet.mpr ⟨fun j ↦ w (e j), fun j ↦ ?_, rfl⟩)
        have hnek : e j ≠ k := by
          intro h
          have hkS : k ∈ S := h ▸ Finset.mem_image_of_mem e (Finset.mem_univ j)
          have hk_diff : k ∈ Finset.univ \ S := by rw [hk]; exact Finset.mem_singleton_self k
          exact (Finset.mem_sdiff.mp hk_diff).2 hkS
        exact hw (e j) hnek
      rwa [hypQ1, mem_idealHyperideal,
        ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide)] at hmem
    have hprod_erase : ∀ (w : Fin 4 → Ext3),
        (∏ j : Fin 3, w (e j)) = ∏ i ∈ Finset.univ.erase k, w i := by
      intro w
      have hS_er : S = Finset.univ.erase k := by
        ext i
        have hi : i ∈ Finset.univ \ S ↔ i = k := by rw [hk, Finset.mem_singleton]
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
        simp [Finset.mem_erase, not_iff_comm.mp hi]
      rw [← hS_er, Finset.prod_image (fun _ _ _ _ h ↦ e.injective h)]
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    rcases hk_cases with rfl | rfl | rfl | rfl
    · let m10 : Ext3 := ⟨0, ((1 : Poly3), (0 : Poly3))⟩
      let w : Fin 4 → Ext3 := ![z₀, x₁, x₂, m10]
      have hw : ∀ i : Fin 4, i ≠ 0 → w i ∈ Qs i := by
        intro i hi
        fin_cases i
        · exact (hi rfl).elim
        · exact Hyperideal.self_mem_spanSingleton x₁
        · exact Hyperideal.self_mem_spanSingleton x₂
        · change m10 ∈ Q_mod
          rw [mem_idealHyperideal, SqZeroExt.mem_zeroIdeal]
          exact ⟨rfl, Submodule.mem_top⟩
      have hm := hchoose3 w hw
      rw [hprod_erase] at hm
      have her : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by
        ext r
        fin_cases r <;> simp
      rw [her, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton] at hm
      have hsnd : (w 1 * (w 2 * w 3)).snd =
          ((MvPolynomial.X 1 * MvPolynomial.X 2 : Poly3), (0 : Poly3)) := by
        simp [w, x₁, x₂, m10]
      exact x12_fst_not_mem_submodN1 (hsnd ▸ hm.2)
    · let m10 : Ext3 := ⟨0, ((1 : Poly3), (0 : Poly3))⟩
      let w : Fin 4 → Ext3 := ![x₀, z₀, x₂, m10]
      have hw : ∀ i : Fin 4, i ≠ 1 → w i ∈ Qs i := by
        intro i hi
        fin_cases i
        · exact Hyperideal.self_mem_spanSingleton x₀
        · exact (hi rfl).elim
        · exact Hyperideal.self_mem_spanSingleton x₂
        · change m10 ∈ Q_mod
          rw [mem_idealHyperideal, SqZeroExt.mem_zeroIdeal]
          exact ⟨rfl, Submodule.mem_top⟩
      have hm := hchoose3 w hw
      rw [hprod_erase] at hm
      have her : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by
        ext r
        fin_cases r <;> simp
      rw [her, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton] at hm
      have hsnd : (w 0 * (w 2 * w 3)).snd =
          ((MvPolynomial.X 0 * MvPolynomial.X 2 : Poly3), (0 : Poly3)) := by
        simp [w, x₀, x₂, m10]
      exact x02_fst_not_mem_submodN1 (hsnd ▸ hm.2)
    · let m01 : Ext3 := ⟨0, ((0 : Poly3), (1 : Poly3))⟩
      let w : Fin 4 → Ext3 := ![x₀, x₁, z₀, m01]
      have hw : ∀ i : Fin 4, i ≠ 2 → w i ∈ Qs i := by
        intro i hi
        fin_cases i
        · exact Hyperideal.self_mem_spanSingleton x₀
        · exact Hyperideal.self_mem_spanSingleton x₁
        · exact (hi rfl).elim
        · change m01 ∈ Q_mod
          rw [mem_idealHyperideal, SqZeroExt.mem_zeroIdeal]
          exact ⟨rfl, Submodule.mem_top⟩
      have hm := hchoose3 w hw
      rw [hprod_erase] at hm
      have her : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by
        ext r
        fin_cases r <;> simp
      rw [her, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton] at hm
      have hsnd : (w 0 * (w 1 * w 3)).snd =
          ((0 : Poly3), (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly3)) := by
        simp [w, x₀, x₁, m01]
      exact x01_snd_not_mem_submodN1 (hsnd ▸ hm.2)
    · let w : Fin 4 → Ext3 := ![x₀, x₁, x₂, z₀]
      have hw : ∀ i : Fin 4, i ≠ 3 → w i ∈ Qs i := by
        intro i hi
        fin_cases i
        · exact Hyperideal.self_mem_spanSingleton x₀
        · exact Hyperideal.self_mem_spanSingleton x₁
        · exact Hyperideal.self_mem_spanSingleton x₂
        · exact (hi rfl).elim
      have hm := hchoose3 w hw
      rw [hprod_erase] at hm
      have her : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by
        ext r
        fin_cases r <;> simp
      rw [her, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton] at hm
      have hfst : (w 0 * (w 1 * w 2)).fst =
          MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
        simp [w, x₀, x₁, x₂, mul_assoc]
      exact x012_ne_zero (hfst ▸ hm.1)

/-- Mixed element/hyperideal characteristic-$2$ counterexample at `m = 2, n = 2, t = 3, s = 1`
(`Ext3`) showing that even when no $Q_1$-free subproduct lies in `δ Q`, a single non-principal
hyperideal `Q₁` and three elements `x₀, x₁, x₂` can satisfy
`gIterSet 3 ![{x₀}, {x₁}, {x₂}, Q₁] ⊆ Q` with no $\delta$-zeros while every $3$-subproduct
including `Q₁` fails to lie in `δ Q`. -/
theorem counterexample_theorem_2_23_char_two :
    ∃ (δ : HyperidealExpansion 2 2 Ext3) (Q Q₁ : Hyperideal 2 2 Ext3)
      (x₀ x₁ x₂ : Ext3),
      IsTNAbsorbingDeltaSemiprimary δ 3 Q ∧
      gIter (m := 2) (n := 2) 2 ![x₀, x₁, x₂] ∉ δ Q ∧
      (∀ q ∈ Q₁, gIter (m := 2) (n := 2) 3 ![x₀, x₁, x₂, q] ∈ Q ∧
        ¬ IsDeltaTNZero δ 3 Q ![x₀, x₁, x₂, q]) ∧
      ¬ (gIterSet (m := 2) (n := 2) 2 ![{x₀}, {x₁}, (Q₁ : Set Ext3)] ⊆ (δ Q : Set Ext3)) ∧
      ¬ (gIterSet (m := 2) (n := 2) 2 ![{x₀}, {x₂}, (Q₁ : Set Ext3)] ⊆ (δ Q : Set Ext3)) ∧
      ¬ (gIterSet (m := 2) (n := 2) 2 ![{x₁}, {x₂}, (Q₁ : Set Ext3)] ⊆ (δ Q : Set Ext3)) := by
  let x₀ : Ext3 := ⟨MvPolynomial.X 0, 0⟩
  let x₁ : Ext3 := ⟨MvPolynomial.X 1, 0⟩
  let x₂ : Ext3 := ⟨MvPolynomial.X 2, 0⟩
  let Q_mod : Hyperideal 2 2 Ext3 :=
    idealHyperideal 2 2 (by decide) (by decide) (SqZeroExt.zeroIdeal ⊤)
  have hQ : IsTNAbsorbingDeltaSemiprimary deltaExt3 3 hypQ0 := isThreeTwoAbsorbing_hypQ0
  refine ⟨deltaExt3, hypQ0, Q_mod, x₀, x₁, x₂, hQ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [deltaExt3_hypQ0, hypQ1, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
      ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_three]
    rintro ⟨hfst, _⟩
    simp only [SqZeroExt.mul_fst, x₀, x₁, x₂] at hfst
    exact x012_ne_zero hfst
  · intro q hq
    have hq_fst : q.fst = 0 :=
      (SqZeroExt.mem_zeroIdeal.mp ((mem_idealHyperideal (by decide) (by decide)).mp hq)).1
    refine ⟨?_, ?_⟩
    · rw [hypQ0, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
        ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide)]
      have hp4 : (∏ i : Fin 4, (![x₀, x₁, x₂, q] : Fin 4 → Ext3) i) = x₀ * x₁ * x₂ * q := by
        simp [Fin.prod_univ_four, mul_assoc]
      rw [hp4]
      refine ⟨by simp [hq_fst], ?_⟩
      have hsnd : (x₀ * x₁ * x₂ * q).snd =
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : Poly3) • q.snd := by
        simp [x₀, x₁, x₂, hq_fst]
      rw [hsnd]
      exact ⟨fun c ↦ hasPosExp_mul_left (hasPosExp_x012 c) q.snd.1,
        fun c ↦ hasPosExp_mul_left (hasPosExp_x012 c) q.snd.2⟩
    · intro hz
      have hfree := hQ.isFreeDeltaTNZero (fun _ : Fin 4 ↦ (⊤ : Hyperideal 2 2 Ext3))
      exact hfree.2.2 ![x₀, x₁, x₂, q] (fun _ ↦ Hyperideal.mem_top _) hz
  · intro hsub
    rw [deltaExt3_hypQ0] at hsub
    let m01 : Ext3 := ⟨0, ((0 : Poly3), (1 : Poly3))⟩
    have hm : gIter (m := 2) (n := 2) 2 ![x₀, x₁, m01] ∈ hypQ1 := by
      refine hsub (mem_gIterSet.mpr ⟨![x₀, x₁, m01], fun i ↦ ?_, rfl⟩)
      fin_cases i
      · simp
      · simp
      · change m01 ∈ Q_mod
        rw [mem_idealHyperideal, SqZeroExt.mem_zeroIdeal]
        exact ⟨rfl, Submodule.mem_top⟩
    rw [hypQ1, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
      ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_three] at hm
    have hsnd : (x₀ * x₁ * m01).snd =
        ((0 : Poly3), (MvPolynomial.X 0 * MvPolynomial.X 1 : Poly3)) := by
      simp [x₀, x₁, m01]
    exact x01_snd_not_mem_submodN1 (hsnd ▸ hm.2)
  · intro hsub
    rw [deltaExt3_hypQ0] at hsub
    let m10 : Ext3 := ⟨0, ((1 : Poly3), (0 : Poly3))⟩
    have hm : gIter (m := 2) (n := 2) 2 ![x₀, x₂, m10] ∈ hypQ1 := by
      refine hsub (mem_gIterSet.mpr ⟨![x₀, x₂, m10], fun i ↦ ?_, rfl⟩)
      fin_cases i
      · simp
      · simp
      · change m10 ∈ Q_mod
        rw [mem_idealHyperideal, SqZeroExt.mem_zeroIdeal]
        exact ⟨rfl, Submodule.mem_top⟩
    rw [hypQ1, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
      ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_three] at hm
    have hsnd : (x₀ * x₂ * m10).snd =
        ((MvPolynomial.X 0 * MvPolynomial.X 2 : Poly3), (0 : Poly3)) := by
      simp [x₀, x₂, m10]
    exact x02_fst_not_mem_submodN1 (hsnd ▸ hm.2)
  · intro hsub
    rw [deltaExt3_hypQ0] at hsub
    let m10 : Ext3 := ⟨0, ((1 : Poly3), (0 : Poly3))⟩
    have hm : gIter (m := 2) (n := 2) 2 ![x₁, x₂, m10] ∈ hypQ1 := by
      refine hsub (mem_gIterSet.mpr ⟨![x₁, x₂, m10], fun i ↦ ?_, rfl⟩)
      fin_cases i
      · simp
      · simp
      · change m10 ∈ Q_mod
        rw [mem_idealHyperideal, SqZeroExt.mem_zeroIdeal]
        exact ⟨rfl, Submodule.mem_top⟩
    rw [hypQ1, mem_idealHyperideal, SqZeroExt.mem_zeroIdeal,
      ofCommRing_gIter (m := 2) (n := 2) (by decide) (by decide), Fin.prod_univ_three] at hm
    have hsnd : (x₁ * x₂ * m10).snd =
        ((MvPolynomial.X 1 * MvPolynomial.X 2 : Poly3), (0 : Poly3)) := by
      simp [x₁, x₂, m10]
    exact x12_fst_not_mem_submodN1 (hsnd ▸ hm.2)

end CharTwoCounterexample

end Counterexamples
end Papers.arxiv_2304_13526
