module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhtiyor Yusupov, "Local automorphisms of
   $p$-filiform Leibniz algebras", arXiv:2306.11111, https://arxiv.org/abs/2306.11111. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11111.Mu1
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Naturally Graded Non-Lie $(2k+1)$-Filiform Leibniz Algebra $\mu_3$

Explicit coordinate realization, canonical basis, right Leibniz algebra structure, lower
central series, nilpotency, solvability, natural grading, and $(2k+1)$-filiformity of the
$(m + 2k)$-dimensional algebra $\mu_3$ ($p = 2k + 1$, $m = n - 2k \ge 5$, so $n - p = m - 1 \ge 4$).

## Main declarations

- `Papers.arxiv_2306_11111.Mu3`: $(m + 2k)$-dimensional algebra $\mu_3$ ($p = 2k + 1$,
  $m \ge 5$), with `Mu3.eVec`, `Mu3.fVec`, `Mu3.basis`, `Mu3.instRightLeibnizRing`,
  `Mu3.instRightLeibnizAlgebra`, `Mu3.mem_lowerCentralSeries_iff`, `Mu3.isNilpotent`,
  `Mu3.isSolvable`, `Mu3.isNaturallyGraded`, and `Mu3.isPFiliform`.

## Source correspondence

- `main.tex` (`arXiv:2306.11111`), Section 2 (lines 247--256):
  multiplication table of $\mu_3$ ($[e_1, e_1] = e_3$, $[e_i, e_1] = e_{i+1}$ for
  $2 \le i \le n - 2k - 1$, $[e_1, f_j] = f_{k+j}$ and $[e_2, f_j] = f_{k+j}$ for $1 \le j \le k$)
  and its status as a naturally graded non-Lie $(2k + 1)$-filiform right Leibniz algebra.

## Formalization Notes

- In line 256 of `main.tex`, the prose writes a single basis
  list $\{e_1, \dots, e_{n-p}, f_1, \dots, f_p\}$ after $\mu_1, \mu_2, \mu_3$, whereas $\mu_3$
  ($p = 2k + 1$, $n - p \ge 4$) in lines 249--255 and Proposition 3 / Theorem 4.3 has $m = n - 2k$
  basis vectors $e_1, \dots, e_{n-2k}$ and $2k$ basis vectors $f_1, \dots, f_{2k}$ (the extra
  Jordan block of size $1$ in $R_{e_1}$ comes from $e_1 - e_2 \in \ker R_{e_1}$, giving
  $C(\mu_3) = (n - 2k - 1, 1, \dots, 1)$ with $2k + 1$ ones).
-/

public section

universe u

namespace Papers.arxiv_2306_11111

open RightLeibnizAlgebra

/-- The $(m + 2k)$-dimensional right Leibniz `R`-algebra $\mu_3$ ($p = 2k + 1$, $m \ge 5$)
with 0-indexed basis $\{e_0, \dots, e_{m-1}, f_0, \dots, f_{2k-1}\}$ and nonzero brackets
`⁅e 0, e 0⁆ = e 2`, `⁅e i, e 0⁆ = e (i + 1)` (`1 ≤ i`, `i + 1 < m`),
`⁅e 0, f j⁆ = f (k + j)` (`j < k`), and `⁅e 1, f j⁆ = f (k + j)` (`j < k`). -/
@[ext]
structure Mu3 (R : Type u) (m k : ℕ) where
  /-- Coordinates along the $m$-dimensional chain $e_0, \dots, e_{m-1}$. -/
  e : Fin m → R
  /-- Coordinates along the $2k$-dimensional tail $f_0, \dots, f_{2k-1}$. -/
  f : Fin (2 * k) → R

namespace Mu3

section RingOps

variable {R : Type u} {m k : ℕ}

/-- Equivalence between `Mu3 R m k` and `Fin m ⊕ Fin (2 * k) → R`. -/
@[expose] def equivFun : Mu3 R m k ≃ (Fin m ⊕ Fin (2 * k) → R) where
  toFun x := Sum.elim x.e x.f
  invFun v := ⟨fun i ↦ v (Sum.inl i), fun j ↦ v (Sum.inr j)⟩
  left_inv _ := rfl
  right_inv v := by funext s; cases s <;> rfl

/-- Zero element of `Mu3 R m k`. -/
instance instZero [Zero R] : Zero (Mu3 R m k) := ⟨⟨0, 0⟩⟩
/-- Addition on `Mu3 R m k`. -/
instance instAdd [Add R] : Add (Mu3 R m k) := ⟨fun x y ↦ ⟨x.e + y.e, x.f + y.f⟩⟩
/-- Negation on `Mu3 R m k`. -/
instance instNeg [Neg R] : Neg (Mu3 R m k) := ⟨fun x ↦ ⟨-x.e, -x.f⟩⟩
/-- Subtraction on `Mu3 R m k`. -/
instance instSub [Sub R] : Sub (Mu3 R m k) := ⟨fun x y ↦ ⟨x.e - y.e, x.f - y.f⟩⟩
/-- Scalar multiplication on `Mu3 R m k`. -/
instance instSMul [SMul R R] : SMul R (Mu3 R m k) := ⟨fun r x ↦ ⟨r • x.e, r • x.f⟩⟩

@[simp] theorem zero_e [Zero R] : (0 : Mu3 R m k).e = 0 := rfl
@[simp] theorem zero_f [Zero R] : (0 : Mu3 R m k).f = 0 := rfl
@[simp] theorem add_e [Add R] (x y : Mu3 R m k) : (x + y).e = x.e + y.e := rfl
@[simp] theorem add_f [Add R] (x y : Mu3 R m k) : (x + y).f = x.f + y.f := rfl
@[simp] theorem neg_e [Neg R] (x : Mu3 R m k) : (-x).e = -x.e := rfl
@[simp] theorem neg_f [Neg R] (x : Mu3 R m k) : (-x).f = -x.f := rfl
@[simp] theorem sub_e [Sub R] (x y : Mu3 R m k) : (x - y).e = x.e - y.e := rfl
@[simp] theorem sub_f [Sub R] (x y : Mu3 R m k) : (x - y).f = x.f - y.f := rfl
@[simp] theorem smul_e [SMul R R] (r : R) (x : Mu3 R m k) : (r • x).e = r • x.e := rfl
@[simp] theorem smul_f [SMul R R] (r : R) (x : Mu3 R m k) : (r • x).f = r • x.f := rfl

/-- `AddCommGroup` structure on `Mu3 R m k`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (Mu3 R m k) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- `R`-module structure on `Mu3 R m k`. -/
instance instModule [CommRing R] : Module R (Mu3 R m k) where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul r s _ := by ext <;> exact mul_smul r s _
  smul_zero r := by ext <;> exact smul_zero r
  smul_add r _ _ := by ext <;> exact smul_add r _ _
  add_smul r s _ := by ext <;> exact add_smul r s _
  zero_smul _ := by ext <;> exact zero_smul R _

/-- Coordinate projection `x ↦ x.e i` as an `R`-linear map. -/
@[expose] def eProj [CommRing R] (i : Fin m) : Mu3 R m k →ₗ[R] R where
  toFun x := x.e i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate projection `x ↦ x.f j` as an `R`-linear map. -/
@[expose] def fProj [CommRing R] (j : Fin (2 * k)) : Mu3 R m k →ₗ[R] R where
  toFun x := x.f j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem sum_e [CommRing R] {ι : Type*} (s : Finset ι) (g : ι → Mu3 R m k) (i : Fin m) :
    (∑ a ∈ s, g a).e i = ∑ a ∈ s, (g a).e i :=
  map_sum (eProj i) g s

@[simp] theorem sum_f [CommRing R] {ι : Type*} (s : Finset ι) (g : ι → Mu3 R m k)
    (j : Fin (2 * k)) :
    (∑ a ∈ s, g a).f j = ∑ a ∈ s, (g a).f j :=
  map_sum (fProj j) g s

/-- `R`-linear equivalence between `Mu3 R m k` and `Fin m ⊕ Fin (2 * k) → R`. -/
@[expose] def linearEquivFun [CommRing R] : Mu3 R m k ≃ₗ[R] (Fin m ⊕ Fin (2 * k) → R) where
  toEquiv := equivFun
  map_add' _ _ := by funext s; cases s <;> rfl
  map_smul' _ _ := by funext s; cases s <;> rfl

/-- The canonical basis of `Mu3 R m k` indexed by `Fin m ⊕ Fin (2 * k)`. -/
@[expose] noncomputable def basis [CommRing R] :
    Module.Basis (Fin m ⊕ Fin (2 * k)) R (Mu3 R m k) :=
  Module.Basis.ofEquivFun linearEquivFun

/-- The $i$-th basis vector $e_i$ (`i : Fin m`) of `Mu3 R m k`. -/
@[expose] def eVec [CommRing R] (i : Fin m) : Mu3 R m k := ⟨Pi.single i 1, 0⟩

/-- The $j$-th tail basis vector $f_j$ (`j : Fin (2 * k)`) of `Mu3 R m k`. -/
@[expose] def fVec [CommRing R] (j : Fin (2 * k)) : Mu3 R m k := ⟨0, Pi.single j 1⟩

@[simp] theorem eVec_e [CommRing R] (i : Fin m) : (eVec (R := R) (k := k) i).e = Pi.single i 1 :=
  rfl
@[simp] theorem eVec_f [CommRing R] (i : Fin m) : (eVec (R := R) (k := k) i).f = 0 := rfl
@[simp] theorem fVec_e [CommRing R] (j : Fin (2 * k)) : (fVec (R := R) (m := m) j).e = 0 := rfl
@[simp] theorem fVec_f [CommRing R] (j : Fin (2 * k)) :
    (fVec (R := R) (m := m) j).f = Pi.single j 1 := rfl

@[simp] theorem basis_inl [CommRing R] (i : Fin m) :
    basis (R := R) (k := k) (Sum.inl i) = eVec i := by
  apply (basis (R := R) (m := m) (k := k)).repr.injective
  ext s
  cases s with
  | inl t =>
    change (Finsupp.single (Sum.inl i) (1 : R)) (Sum.inl t) =
      Pi.single (M := fun _ : Fin m ↦ R) i 1 t
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
  | inr t =>
    change (Finsupp.single (Sum.inl i) (1 : R)) (Sum.inr t) = 0
    simp

@[simp] theorem basis_inr [CommRing R] (j : Fin (2 * k)) :
    basis (R := R) (m := m) (Sum.inr j) = fVec j := by
  apply (basis (R := R) (m := m) (k := k)).repr.injective
  ext s
  cases s with
  | inl t =>
    change (Finsupp.single (Sum.inr j) (1 : R)) (Sum.inl t) = 0
    simp
  | inr t =>
    change (Finsupp.single (Sum.inr j) (1 : R)) (Sum.inr t) =
      Pi.single (M := fun _ : Fin (2 * k) ↦ R) j 1 t
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

@[simp] theorem basis_repr_inl [CommRing R] (x : Mu3 R m k) (i : Fin m) :
    (basis (R := R) (m := m) (k := k)).repr x (Sum.inl i) = x.e i := rfl

@[simp] theorem basis_repr_inr [CommRing R] (x : Mu3 R m k) (j : Fin (2 * k)) :
    (basis (R := R) (m := m) (k := k)).repr x (Sum.inr j) = x.f j := rfl

/-- `Mu3 K m k` is finite-dimensional over any field `K`. -/
instance instFiniteDimensional (K : Type u) [Field K] (m k : ℕ) :
    FiniteDimensional K (Mu3 K m k) :=
  Module.Finite.of_basis (basis (R := K) (m := m) (k := k))

/-- Dimension formula `finrank K (Mu3 K m k) = m + 2 * k`. -/
theorem finrank_eq (K : Type u) [Field K] (m k : ℕ) :
    Module.finrank K (Mu3 K m k) = m + 2 * k := by
  rw [Module.finrank_eq_card_basis (basis (R := K) (m := m) (k := k)),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- Decomposition of any element of `Mu3 R m k` along `eVec` and `fVec`. -/
theorem eq_sum_eVec_add_sum_fVec [CommRing R] (x : Mu3 R m k) :
    x = ∑ i : Fin m, x.e i • eVec i + ∑ j : Fin (2 * k), x.f j • fVec j := by
  ext t
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

end RingOps

section Bracket

variable {R : Type u} {m k : ℕ} [CommRing R] [Fact (5 ≤ m)]

/-- Right Leibniz bracket on `Mu3 R m k`. -/
instance instBracket : Bracket (Mu3 R m k) (Mu3 R m k) where
  bracket x y :=
    have hm : 5 ≤ m := Fact.out
    { e := fun t ↦ if h : 2 ≤ t.1 then
        (x.e ⟨t.1 - 1, by omega⟩ + if t.1 = 2 then x.e ⟨0, by omega⟩ else 0) *
          y.e ⟨0, by omega⟩
        else 0
      f := fun r ↦ if h : k ≤ r.1 then
        (x.e ⟨0, by omega⟩ + x.e ⟨1, by omega⟩) * y.f ⟨r.1 - k, by omega⟩
        else 0 }

@[simp] theorem bracket_e (x y : Mu3 R m k) (t : Fin m) :
    ⁅x, y⁆.e t =
      if h : 2 ≤ t.1 then
        (x.e ⟨t.1 - 1, by omega⟩ +
          if t.1 = 2 then x.e ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ else 0) *
          y.e ⟨0, by have : 5 ≤ m := Fact.out; omega⟩
      else 0 := rfl

@[simp] theorem bracket_f (x y : Mu3 R m k) (r : Fin (2 * k)) :
    ⁅x, y⁆.f r =
      if h : k ≤ r.1 then
        (x.e ⟨0, by have : 5 ≤ m := Fact.out; omega⟩ +
          x.e ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) * y.f ⟨r.1 - k, by omega⟩
      else 0 := rfl

/-- `RightLeibnizRing` instance on `Mu3 R m k`. -/
instance instRightLeibnizRing : RightLeibnizRing (Mu3 R m k) where
  add_lie x y z := by
    ext t
    · simp only [add_e, Pi.add_apply, bracket_e]
      split_ifs <;> ring
    · simp only [add_f, add_e, Pi.add_apply, bracket_f]
      split_ifs <;> ring
  lie_add x y z := by
    ext t
    · simp only [add_e, Pi.add_apply, bracket_e]
      split_ifs <;> ring
    · simp only [add_f, Pi.add_apply, bracket_f]
      split_ifs <;> ring
  lie_leibniz x y z := by
    have hm : 5 ≤ m := Fact.out
    ext t
    · simp only [bracket_e, sub_e, Pi.sub_apply]
      split_ifs <;> try omega
      all_goals ring
    · simp only [bracket_f, bracket_e, sub_f, Pi.sub_apply]
      split_ifs <;> try omega
      all_goals ring

/-- `RightLeibnizAlgebra R` instance on `Mu3 R m k`. -/
instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (Mu3 R m k) where
  smul_lie r x y := by
    ext t
    · simp only [smul_e, Pi.smul_apply, smul_eq_mul, bracket_e]
      split_ifs <;> ring
    · simp only [smul_f, smul_e, Pi.smul_apply, smul_eq_mul, bracket_f]
      split_ifs <;> ring
  lie_smul r x y := by
    ext t
    · simp only [smul_e, Pi.smul_apply, smul_eq_mul, bracket_e]
      split_ifs <;> ring
    · simp only [smul_f, Pi.smul_apply, smul_eq_mul, bracket_f]
      split_ifs <;> ring

/-- On `Mu3 R m k`, `⁅e 0, e 0⁆ = e 2`. -/
theorem bracket_eZero_eZero :
    (⁅eVec (R := R) (m := m) (k := k) ⟨0, by have : 5 ≤ m := Fact.out; omega⟩,
        eVec (R := R) (m := m) (k := k) ⟨0, by have : 5 ≤ m := Fact.out; omega⟩⁆ : Mu3 R m k) =
      eVec (R := R) (m := m) (k := k) ⟨2, by have : 5 ≤ m := Fact.out; omega⟩ := by
  have hm : 5 ≤ m := Fact.out
  ext t
  · simp only [bracket_e, eVec_e, Pi.single_apply, Fin.ext_iff]
    by_cases ht2 : t.1 = 2
    · simp [ht2]
    · by_cases hge : 2 ≤ t.1
      · simp [hge, ht2, show t.1 - 1 ≠ 0 by omega]
      · simp [hge, ht2]
  · simp

/-- On `Mu3 R m k`, `⁅e i, e 0⁆ = e (i + 1)` when `1 ≤ i` and `i + 1 < m`. -/
theorem bracket_eVec_eZero {i : ℕ} (hi1 : 1 ≤ i) (hi : i + 1 < m) :
    (⁅eVec (R := R) (m := m) (k := k) ⟨i, by omega⟩,
        eVec (R := R) (m := m) (k := k) ⟨0, by omega⟩⁆ : Mu3 R m k) =
      eVec (R := R) (m := m) (k := k) ⟨i + 1, hi⟩ := by
  have hm : 5 ≤ m := Fact.out
  ext t
  · simp only [bracket_e, eVec_e, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> simp_all <;> omega
  · simp

/-- On `Mu3 R m k`, `⁅e 0, f j⁆ = f (k + j)` for `j < k`. -/
theorem bracket_eZero_fVec {j : ℕ} (hj : j < k) :
    (⁅eVec (R := R) (m := m) (k := k) ⟨0, by have : 5 ≤ m := Fact.out; omega⟩,
        fVec (R := R) (m := m) (k := k) ⟨j, by omega⟩⁆ : Mu3 R m k) =
      fVec (R := R) (m := m) (k := k) ⟨k + j, by omega⟩ := by
  ext t
  · simp
  · simp only [bracket_f, eVec_e, fVec_f, Pi.single_apply, Fin.ext_iff]
    by_cases htj : t.1 = k + j
    · simp [htj]
    · by_cases htk : k ≤ t.1
      · simp [htk, htj, show t.1 - k ≠ j by omega]
      · simp [htk, htj]

/-- On `Mu3 R m k`, `⁅e 1, f j⁆ = f (k + j)` for `j < k`. -/
theorem bracket_eOne_fVec {j : ℕ} (hj : j < k) :
    (⁅eVec (R := R) (m := m) (k := k) ⟨1, by have : 5 ≤ m := Fact.out; omega⟩,
        fVec (R := R) (m := m) (k := k) ⟨j, by omega⟩⁆ : Mu3 R m k) =
      fVec (R := R) (m := m) (k := k) ⟨k + j, by omega⟩ := by
  ext t
  · simp
  · simp only [bracket_f, eVec_e, fVec_f, Pi.single_apply, Fin.ext_iff]
    by_cases htj : t.1 = k + j
    · simp [htj]
    · by_cases htk : k ≤ t.1
      · simp [htk, htj, show t.1 - k ≠ j by omega]
      · simp [htk, htj]

/-- Over any nontrivial commutative ring `R`, `Mu3 R m k` is not a Lie algebra since
`⁅e 0, e 0⁆ = e 2 ≠ 0`. -/
theorem exists_lie_self_ne_zero [Nontrivial R] :
    ∃ x : Mu3 R m k, ⁅x, x⁆ ≠ 0 := by
  have hm : 5 ≤ m := Fact.out
  refine ⟨eVec ⟨0, by omega⟩, fun h ↦ ?_⟩
  have h2 := congrFun (congrArg Mu3.e h) ⟨2, by omega⟩
  rw [bracket_eZero_eZero (R := R) (m := m) (k := k)] at h2
  simp [eVec] at h2

private theorem mem_lowerCentralSeries_coord {d : ℕ} {x : Mu3 R m k}
    (hx : x ∈ lowerCentralSeries R (Mu3 R m k) d) :
    (d = 0 ∨ ∀ i : Fin m, i.1 < d + 1 → x.e i = 0) ∧ (2 ≤ d → x.f = 0) := by
  have hm : 5 ≤ m := Fact.out
  induction d generalizing x with
  | zero => exact ⟨Or.inl rfl, fun h2 ↦ by omega⟩
  | succ d ih =>
    change x ∈ Submodule.span R _ at hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, hu, v, _, rfl⟩ := h
      obtain ⟨hue, _⟩ := ih hu
      refine ⟨Or.inr fun i hi ↦ ?_, fun hd ↦ ?_⟩
      · simp only [bracket_e]
        split_ifs with hge ht2
        · rcases hue with rfl | hue'
          · omega
          · rw [hue' ⟨i.1 - 1, by omega⟩ (by simp; omega),
              hue' ⟨0, by omega⟩ (by simp), add_zero, zero_mul]
        · rcases hue with rfl | hue'
          · omega
          · rw [hue' ⟨i.1 - 1, by omega⟩ (by simp; omega), add_zero, zero_mul]
        · rfl
      · funext r
        simp only [bracket_f, Pi.zero_apply]
        split_ifs with hrk
        · rcases hue with rfl | hue'
          · omega
          · rw [hue' ⟨0, by omega⟩ (by simp),
              hue' ⟨1, by omega⟩ (by simp; omega), add_zero, zero_mul]
        · rfl
    | zero => exact ⟨Or.inr fun _ _ ↦ rfl, fun _ ↦ rfl⟩
    | add _ _ _ _ ha hb =>
      refine ⟨Or.inr fun i hi ↦ ?_, fun hd ↦ by simp [ha.2 hd, hb.2 hd]⟩
      rcases ha.1 with h0 | ha1
      · omega
      · rcases hb.1 with h0 | hb1
        · omega
        · simp [ha1 i hi, hb1 i hi]
    | smul r _ _ ha =>
      refine ⟨Or.inr fun i hi ↦ ?_, fun hd ↦ by simp [ha.2 hd]⟩
      rcases ha.1 with h0 | ha1
      · omega
      · simp [ha1 i hi]

private theorem mem_lowerCentralSeries_one_f {x : Mu3 R m k}
    (hx : x ∈ lowerCentralSeries R (Mu3 R m k) 1) {j : Fin (2 * k)} (hjk : j.1 < k) :
    x.f j = 0 := by
  change x ∈ Submodule.span R _ at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    simp [bracket_f, Nat.not_le.mpr hjk]
  | zero => rfl
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

private theorem eVec_mem_lowerCentralSeries_of_two_le {i : ℕ} (hi2 : 2 ≤ i) (hi : i < m) :
    eVec (R := R) (m := m) (k := k) ⟨i, hi⟩ ∈ lowerCentralSeries R (Mu3 R m k) (i - 1) := by
  have hm : 5 ≤ m := Fact.out
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hi2
  induction c with
  | zero =>
    change eVec ⟨2, hi⟩ ∈ lowerCentralSeries R (Mu3 R m k) 1
    rw [lowerCentralSeries_succ, ← bracket_eZero_eZero (R := R) (m := m) (k := k)]
    exact lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
  | succ c ih =>
    have hidx : 2 + (c + 1) - 1 = (2 + c - 1) + 1 := by omega
    have hfin : (⟨2 + (c + 1), hi⟩ : Fin m) = ⟨(2 + c) + 1, hi⟩ := Fin.ext (by simp; omega)
    rw [hidx, lowerCentralSeries_succ, hfin,
      ← bracket_eVec_eZero (R := R) (m := m) (k := k) (i := 2 + c) (by omega) hi]
    exact lie_mem_bracketSubmodule (ih (by omega) (by omega)) Submodule.mem_top

private theorem fVec_upper_mem_lowerCentralSeries {j : Fin (2 * k)} (hj : k ≤ j.1) :
    fVec (R := R) (m := m) (k := k) j ∈ lowerCentralSeries R (Mu3 R m k) 1 := by
  have hm : 5 ≤ m := Fact.out
  have hjk : j.1 - k < k := by omega
  have heq : fVec (R := R) (m := m) (k := k) j =
      ⁅eVec (R := R) (m := m) (k := k) ⟨0, by omega⟩,
        fVec (R := R) (m := m) (k := k) ⟨j.1 - k, by omega⟩⁆ := by
    rw [bracket_eZero_fVec (R := R) (m := m) (k := k) hjk]
    congr 1
    exact Fin.ext (Nat.add_sub_of_le hj).symm
  rw [heq, lowerCentralSeries_succ]
  exact lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top

/-- Exact characterization of `lowerCentralSeries R (Mu3 R m k) d` in coordinates. -/
theorem mem_lowerCentralSeries_iff {d : ℕ} {x : Mu3 R m k} :
    x ∈ lowerCentralSeries R (Mu3 R m k) d ↔
      (d = 0 ∨ ∀ i : Fin m, i.1 < d + 1 → x.e i = 0) ∧
        (1 ≤ d → ∀ j : Fin (2 * k), j.1 < k → x.f j = 0) ∧
        (2 ≤ d → x.f = 0) := by
  refine ⟨fun hx ↦ ?_, fun ⟨he, hf1, hf2⟩ ↦ ?_⟩
  · obtain ⟨he, hf2⟩ := mem_lowerCentralSeries_coord hx
    exact ⟨he, fun hd1 j hjk ↦ mem_lowerCentralSeries_one_f (lowerCentralSeries_antitone hd1 hx)
      hjk, hf2⟩
  · by_cases hd0 : d = 0
    · subst hd0; exact Submodule.mem_top
    · have he' : ∀ i : Fin m, i.1 < d + 1 → x.e i = 0 := Or.resolve_left he hd0
      rw [eq_sum_eVec_add_sum_fVec x]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ ?_)
        (Submodule.sum_mem _ fun j _ ↦ ?_)
      · by_cases hid : i.1 < d + 1
        · rw [he' i hid, zero_smul]; exact Submodule.zero_mem _
        · have hi2 : 2 ≤ i.1 := by omega
          have hle : d ≤ i.1 - 1 := by omega
          exact Submodule.smul_mem _ _
            (lowerCentralSeries_antitone hle (eVec_mem_lowerCentralSeries_of_two_le hi2 i.2))
      · by_cases hd1 : d = 1
        · subst hd1
          by_cases hjk : j.1 < k
          · rw [hf1 le_rfl j hjk, zero_smul]; exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ _ (fVec_upper_mem_lowerCentralSeries (Nat.not_lt.mp hjk))
        · have hd2 : 2 ≤ d := by omega
          have hfj : x.f j = 0 := congrFun (hf2 hd2) j
          rw [hfj, zero_smul]; exact Submodule.zero_mem _

/-- Over any commutative ring `R`, `Mu3 R m k` is nilpotent (`γ_{m-1}(μ_3) = ⊥`). -/
theorem isNilpotent : IsNilpotent R (Mu3 R m k) := by
  have hm : 5 ≤ m := Fact.out
  refine ⟨m - 1, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  obtain ⟨he, _, hf2⟩ := mem_lowerCentralSeries_iff.mp hx
  have he' : ∀ i : Fin m, i.1 < (m - 1) + 1 → x.e i = 0 := Or.resolve_left he (by omega)
  rw [Submodule.mem_bot]
  ext t
  · exact he' t (by omega)
  · exact congrFun (hf2 (by omega)) t

/-- Over any commutative ring `R`, `Mu3 R m k` is solvable. -/
theorem isSolvable : IsSolvable R (Mu3 R m k) :=
  isNilpotent.isSolvable

private def gradSub (d : ℕ) : Submodule R (Mu3 R m k) where
  carrier := {x |
    (∀ i : Fin m, ¬ ((d = 0 ∧ i.1 ≤ 1) ∨ (1 ≤ d ∧ i.1 = d + 1)) → x.e i = 0) ∧
    (∀ j : Fin (2 * k), ¬ ((d = 0 ∧ j.1 < k) ∨ (d = 1 ∧ k ≤ j.1)) → x.f j = 0)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' ha hb := ⟨fun i hi ↦ by simp [ha.1 i hi, hb.1 i hi],
    fun j hj ↦ by simp [ha.2 j hj, hb.2 j hj]⟩
  smul_mem' r _ ha := ⟨fun i hi ↦ by simp [ha.1 i hi],
    fun j hj ↦ by simp [ha.2 j hj]⟩

private def gradProj (d : ℕ) : Mu3 R m k →ₗ[R] gradSub (R := R) (m := m) (k := k) d where
  toFun x :=
    ⟨{ e := fun i ↦ if (d = 0 ∧ i.1 ≤ 1) ∨ (1 ≤ d ∧ i.1 = d + 1) then x.e i else 0
       f := fun j ↦ if (d = 0 ∧ j.1 < k) ∨ (d = 1 ∧ k ≤ j.1) then x.f j else 0 },
     ⟨fun i hi ↦ by simp [hi], fun j hj ↦ by simp [hj]⟩⟩
  map_add' x y := by
    ext t
    · simp only [Submodule.coe_add, add_e, Pi.add_apply]; split_ifs <;> simp
    · simp only [Submodule.coe_add, add_f, Pi.add_apply]; split_ifs <;> simp
  map_smul' r x := by
    ext t
    · simp only [RingHom.id_apply, SetLike.val_smul, smul_e, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    · simp only [RingHom.id_apply, SetLike.val_smul, smul_f, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp

/-- Over any commutative ring `R`, `Mu3 R m k` is naturally graded. -/
theorem isNaturallyGraded : IsNaturallyGraded R (Mu3 R m k) := by
  have hm : 5 ≤ m := Fact.out
  let V := gradSub (R := R) (m := m) (k := k)
  let P := gradProj (R := R) (m := m) (k := k)
  have hsum : ∀ x : Mu3 R m k, x = ∑ d ∈ Finset.range (m - 1), (P d x).1 := by
    intro x
    ext t
    · rw [sum_e]
      by_cases ht1 : t.1 ≤ 1
      · have hcongr : ∀ d ∈ Finset.range (m - 1),
            ((P d x).1).e t = if 0 = d then x.e t else 0 := fun d _ ↦ by
          dsimp [P, gradProj]
          by_cases hd0 : 0 = d
          · subst hd0; simp [ht1]
          · have hfalse : ¬ ((d = 0 ∧ t.1 ≤ 1) ∨ (1 ≤ d ∧ t.1 = d + 1)) := by omega
            simp [hfalse, hd0]
        rw [Finset.sum_congr rfl hcongr, sum_range_ite_eq (by omega) (x.e t)]
      · have hcongr : ∀ d ∈ Finset.range (m - 1),
            ((P d x).1).e t = if t.1 - 1 = d then x.e t else 0 := fun d _ ↦ by
          dsimp [P, gradProj]
          by_cases htd : t.1 - 1 = d
          · have htrue : (d = 0 ∧ t.1 ≤ 1) ∨ (1 ≤ d ∧ t.1 = d + 1) := Or.inr ⟨by omega, by omega⟩
            simp [htrue, htd]
          · have hfalse : ¬ ((d = 0 ∧ t.1 ≤ 1) ∨ (1 ≤ d ∧ t.1 = d + 1)) := by omega
            simp [hfalse, htd]
        rw [Finset.sum_congr rfl hcongr, sum_range_ite_eq (by omega) (x.e t)]
    · rw [sum_f]
      by_cases htk : t.1 < k
      · have hcongr : ∀ d ∈ Finset.range (m - 1),
            ((P d x).1).f t = if 0 = d then x.f t else 0 := fun d _ ↦ by
          dsimp [P, gradProj]
          by_cases hd0 : 0 = d
          · subst hd0; simp [htk]
          · have hfalse : ¬ ((d = 0 ∧ t.1 < k) ∨ (d = 1 ∧ k ≤ t.1)) := by omega
            simp [hfalse, hd0]
        rw [Finset.sum_congr rfl hcongr, sum_range_ite_eq (by omega) (x.f t)]
      · have hcongr : ∀ d ∈ Finset.range (m - 1),
            ((P d x).1).f t = if 1 = d then x.f t else 0 := fun d _ ↦ by
          dsimp [P, gradProj]
          by_cases hd1 : 1 = d
          · subst hd1; simp [Nat.not_lt.mp htk]
          · have hfalse : ¬ ((d = 0 ∧ t.1 < k) ∨ (d = 1 ∧ k ≤ t.1)) := by omega
            simp [hfalse, hd1]
        rw [Finset.sum_congr rfl hcongr, sum_range_ite_eq (by omega) (x.f t)]
  have hint : DirectSum.IsInternal V :=
    isInternal_of_proj V (m - 1) P
      (fun d v ↦ by
        ext t
        · dsimp [P, gradProj]
          by_cases htd : (d = 0 ∧ t.1 ≤ 1) ∨ (1 ≤ d ∧ t.1 = d + 1)
          · simp [htd]
          · simp [htd, v.2.1 t htd]
        · dsimp [P, gradProj]
          by_cases htd : (d = 0 ∧ t.1 < k) ∨ (d = 1 ∧ k ≤ t.1)
          · simp [htd]
          · simp [htd, v.2.2 t htd])
      (fun {d₁ d₂} hne v ↦ by
        ext t
        · dsimp [P, gradProj]
          by_cases htd : (d₂ = 0 ∧ t.1 ≤ 1) ∨ (1 ≤ d₂ ∧ t.1 = d₂ + 1)
          · simp [htd, v.2.1 t (by omega)]
          · simp [htd]
        · dsimp [P, gradProj]
          by_cases htd : (d₂ = 0 ∧ t.1 < k) ∨ (d₂ = 1 ∧ k ≤ t.1)
          · simp [htd, v.2.2 t (by omega)]
          · simp [htd])
      hsum
  have hbr : ∀ i j : ℕ, bracketSubmodule R (Mu3 R m k) (V i) (V j) ≤ V (i + j + 1) := by
    intro i j
    rw [bracketSubmodule_le_iff]
    intro u hu v hv
    refine ⟨fun t ht ↦ ?_, fun r hr ↦ ?_⟩
    · simp only [bracket_e]
      split_ifs with hge ht2
      · by_cases hj0 : j = 0
        · subst hj0
          rw [hu.1 ⟨t.1 - 1, by omega⟩ (by simp; omega),
            hu.1 ⟨0, by omega⟩ (by simp; omega), add_zero, zero_mul]
        · rw [hv.1 ⟨0, by omega⟩ (by simp; omega), mul_zero]
      · by_cases hj0 : j = 0
        · subst hj0
          rw [hu.1 ⟨t.1 - 1, by omega⟩ (by simp; omega), add_zero, zero_mul]
        · rw [hv.1 ⟨0, by omega⟩ (by simp; omega), mul_zero]
      · rfl
    · simp only [bracket_f]
      split_ifs with hrk
      · by_cases hi0 : i = 0
        · subst hi0
          rw [hv.2 ⟨r.1 - k, by omega⟩ (by simp; omega), mul_zero]
        · rw [hu.1 ⟨0, by omega⟩ (by simp; omega), hu.1 ⟨1, by omega⟩ (by simp; omega),
            add_zero, zero_mul]
      · rfl
  have hlcs : ∀ d : ℕ, lowerCentralSeries R (Mu3 R m k) d = ⨆ (i : ℕ) (_ : d ≤ i), V i :=
    lcs_eq_biSup_of_proj V (m - 1) P hsum
      (fun i x hx ↦ mem_lowerCentralSeries_iff.mpr
        ⟨if hi0 : i = 0 then Or.inl hi0 else Or.inr fun t hti ↦ hx.1 t (by omega),
         fun hi1 r hrk ↦ hx.2 r (by omega),
         fun hi2 ↦ funext fun r ↦ hx.2 r (by omega)⟩)
      (fun {c d} hdc x hx ↦ by
        obtain ⟨he, hf1, hf2⟩ := mem_lowerCentralSeries_iff.mp hx
        have he' : ∀ i : Fin m, i.1 < c + 1 → x.e i = 0 := Or.resolve_left he (by omega)
        ext t
        · dsimp [P, gradProj]
          by_cases htd : (d = 0 ∧ t.1 ≤ 1) ∨ (1 ≤ d ∧ t.1 = d + 1)
          · simp [htd, he' t (by omega)]
          · simp [htd]
        · dsimp [P, gradProj]
          by_cases htd : (d = 0 ∧ t.1 < k) ∨ (d = 1 ∧ k ≤ t.1)
          · rcases htd with ⟨rfl, htk⟩ | ⟨rfl, hkt⟩
            · simp [htk, hf1 (by omega) t htk]
            · simp [hkt, congrFun (hf2 (by omega)) t]
          · simp [htd])
  exact isNaturallyGraded_of_internal_grading V hint hbr hlcs

end Bracket

section Field

variable {K : Type u} {m k : ℕ} [Field K] [Fact (5 ≤ m)]

/-- Over any field `K`, `Mu3 K m k` is $(2k+1)$-filiform (`n - p = (m + 2k) - (2k + 1) = m - 1`). -/
theorem isPFiliform : IsPFiliform K (Mu3 K m k) (2 * k + 1) := by
  have hm : 5 ≤ m := Fact.out
  let T (x : Mu3 K m k) : Module.End K (Mu3 K m k) := rightMul K (Mu3 K m k) x
  have hfin : Module.finrank K (Mu3 K m k) = (m - 1) + (2 * k + 1) := by
    rw [finrank_eq]; omega
  refine isPFiliform_of_rightMul_pow_eq_zero hfin (by omega) isNilpotent
    (fun x ↦ ?_) (fun x ↦ ?_) ⟨eVec ⟨0, by omega⟩, ?_, ?_⟩
  · have hpow_e : ∀ (d : ℕ) (y : Mu3 K m k) (i : Fin m),
        1 ≤ d → i.1 < d + 1 → (((T x) ^ d) y).e i = 0 := by
      intro d
      induction d with
      | zero => intro _ _ hd; omega
      | succ d ih =>
        intro y i _ hi
        rw [pow_succ', mul_apply_eq_comp]
        change ⁅((T x) ^ d) y, x⁆.e i = 0
        rw [bracket_e]
        split_ifs with hge ht2
        · by_cases hd0 : d = 0
          · omega
          · rw [ih y ⟨i.1 - 1, by omega⟩ (by omega) (by simp; omega),
              ih y ⟨0, by omega⟩ (by omega) (by simp), add_zero, zero_mul]
        · by_cases hd0 : d = 0
          · omega
          · rw [ih y ⟨i.1 - 1, by omega⟩ (by omega) (by simp; omega), add_zero, zero_mul]
        · rfl
    have hpow_f : ∀ (d : ℕ) (y : Mu3 K m k) (t : Fin (2 * k)),
        2 ≤ d → (((T x) ^ d) y).f t = 0 := by
      intro d y t hd2
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hd2
      rw [show 2 + c = (c + 1) + 1 by omega, pow_succ', mul_apply_eq_comp]
      change ⁅((T x) ^ (c + 1)) y, x⁆.f t = 0
      rw [bracket_f]
      split_ifs with htk
      · rw [hpow_e (c + 1) y ⟨0, by omega⟩ (by omega) (by simp),
          hpow_e (c + 1) y ⟨1, by omega⟩ (by omega) (by simp), add_zero, zero_mul]
      · rfl
    ext y t
    · exact hpow_e (m - 1) y t (by omega) (by omega)
    · exact hpow_f (m - 1) y t (by omega)
  · let eDiff : Mu3 K m k := eVec ⟨0, by omega⟩ - eVec ⟨1, by omega⟩
    let v : Fin (2 * k + 2) → LinearMap.ker (T x) := fun s ↦
      if hs : s.1 < 2 * k then
        ⟨fVec (R := K) (m := m) (k := k) ⟨s.1, hs⟩, by
          rw [LinearMap.mem_ker]
          dsimp [T]
          ext t <;> simp⟩
      else if hs2 : s.1 = 2 * k then
        ⟨eDiff, by
          rw [LinearMap.mem_ker]
          dsimp [T]
          ext t
          · simp only [bracket_e, eDiff, sub_e, eVec_e, Pi.sub_apply, Pi.single_apply,
              zero_e, Pi.zero_apply]
            split_ifs <;> simp_all; omega
          · simp only [bracket_f, eDiff, sub_e, eVec_e, Pi.sub_apply, Pi.single_apply,
              zero_f, Pi.zero_apply]
            split_ifs <;> simp_all⟩
      else
        ⟨eVec (R := K) (m := m) (k := k) ⟨m - 1, by omega⟩, by
          rw [LinearMap.mem_ker]
          dsimp [T]
          ext t
          · simp only [bracket_e, eVec_e, Pi.single_apply, Fin.ext_iff, zero_e, Pi.zero_apply]
            split_ifs <;> simp at * <;> omega
          · simp only [bracket_f, eVec_e, Pi.single_apply, Fin.ext_iff, zero_f, Pi.zero_apply]
            split_ifs <;> simp at * <;> omega⟩
    have hv_lt : ∀ (i : Fin (2 * k + 2)) (hi : i.1 < 2 * k),
        (v i).1 = fVec (R := K) (m := m) (k := k) ⟨i.1, hi⟩ := fun i hi ↦ by
      dsimp [v]; exact congrArg Subtype.val (dite_eq_left hi)
    have hv_eq : ∀ (i : Fin (2 * k + 2)) (hi : i.1 = 2 * k),
        (v i).1 = eDiff := fun i hi ↦ by
      have hnot : ¬ i.1 < 2 * k := by omega
      dsimp [v]
      rw [dite_eq_right hnot, dite_eq_left hi]
    have hv_top : ∀ (i : Fin (2 * k + 2)) (hi : i.1 = 2 * k + 1),
        (v i).1 = eVec (R := K) (m := m) (k := k) ⟨m - 1, by omega⟩ := fun i hi ↦ by
      have hnot1 : ¬ i.1 < 2 * k := by omega
      have hnot2 : ¬ i.1 = 2 * k := by omega
      dsimp [v]
      rw [dite_eq_right hnot1, dite_eq_right hnot2]
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg s
      have hsub : ∑ i : Fin (2 * k + 2), g i • (v i).1 = 0 := by
        simpa using congrArg Subtype.val hg
      by_cases hs : s.1 < 2 * k
      · have hf := congrFun (congrArg Mu3.f hsub) ⟨s.1, hs⟩
        rw [sum_f, zero_f, Pi.zero_apply] at hf
        have hterm : ∀ i : Fin (2 * k + 2),
            (g i • (v i).1).f ⟨s.1, hs⟩ = if i = s then g s else 0 := fun i ↦ by
          by_cases hi : i.1 < 2 * k
          · rw [hv_lt i hi]
            by_cases his : i = s
            · subst his; simp
            · have hne : (⟨s.1, hs⟩ : Fin (2 * k)) ≠ ⟨i.1, hi⟩ := fun heq ↦
                his (Fin.ext (Fin.mk.inj heq).symm)
              simp [his, hne]
          · by_cases hi2 : i.1 = 2 * k
            · rw [hv_eq i hi2]
              have his : i ≠ s := fun heq ↦ by have : i.1 = s.1 := congrArg Fin.val heq; omega
              simp [eDiff, his]
            · rw [hv_top i (by omega)]
              have his : i ≠ s := fun heq ↦ by have : i.1 = s.1 := congrArg Fin.val heq; omega
              simp [his]
        simpa [hterm] using hf
      · by_cases hs2 : s.1 = 2 * k
        · let sMid : Fin (2 * k + 2) := ⟨2 * k, by omega⟩
          have hs_eq : s = sMid := Fin.ext (by dsimp [sMid]; omega)
          rw [hs_eq]
          have he := congrFun (congrArg Mu3.e hsub) ⟨0, by omega⟩
          rw [sum_e, zero_e, Pi.zero_apply] at he
          have hterm : ∀ i : Fin (2 * k + 2),
              (g i • (v i).1).e ⟨0, by omega⟩ = if i = sMid then g sMid else 0 := fun i ↦ by
            by_cases hi : i.1 < 2 * k
            · rw [hv_lt i hi]
              have his : i ≠ sMid := fun heq ↦ by have : i.1 = 2 * k := congrArg Fin.val heq; omega
              simp [his]
            · by_cases hi2 : i.1 = 2 * k
              · rw [hv_eq i hi2]
                have his : i = sMid := Fin.ext (by dsimp [sMid]; omega)
                subst his
                simp [eDiff]
              · rw [hv_top i (by omega)]
                have his : i ≠ sMid := fun heq ↦ by
                  have : i.1 = 2 * k := congrArg Fin.val heq
                  omega
                have hne : m - 1 ≠ 0 := by omega
                simp [his, hne]
          simpa [hterm] using he
        · let sTop : Fin (2 * k + 2) := ⟨2 * k + 1, by omega⟩
          have hs_eq : s = sTop := Fin.ext (by dsimp [sTop]; omega)
          rw [hs_eq]
          have he := congrFun (congrArg Mu3.e hsub) ⟨m - 1, by omega⟩
          rw [sum_e, zero_e, Pi.zero_apply] at he
          have hterm : ∀ i : Fin (2 * k + 2),
              (g i • (v i).1).e ⟨m - 1, by omega⟩ = if i = sTop then g sTop else 0 := fun i ↦ by
            by_cases hi : i.1 < 2 * k
            · rw [hv_lt i hi]
              have his : i ≠ sTop := fun heq ↦ by
                have : i.1 = 2 * k + 1 := congrArg Fin.val heq
                omega
              simp [his]
            · by_cases hi2 : i.1 = 2 * k
              · rw [hv_eq i hi2]
                have his : i ≠ sTop := fun heq ↦ by
                  have : i.1 = 2 * k + 1 := congrArg Fin.val heq
                  omega
                have hne0 : (0 : ℕ) ≠ m - 1 := by omega
                have hne1 : (1 : ℕ) ≠ m - 1 := by omega
                simp [eDiff, his, hne0, hne1]
              · rw [hv_top i (by omega)]
                have his : i = sTop := Fin.ext (by dsimp [sTop]; omega)
                subst his
                simp
          simpa [hterm] using he
    have hcard : (2 * k + 1) + 1 = 2 * k + 2 := by omega
    rw [hcard]
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  · intro hmem
    obtain ⟨he, _, _⟩ := mem_lowerCentralSeries_iff.mp hmem
    have he' := Or.resolve_left he (by omega)
    have h0 := he' ⟨0, by omega⟩ (by simp)
    simp [eVec] at h0
  · intro hpow
    let e0 : Mu3 K m k := eVec ⟨0, by omega⟩
    have hstep : ∀ d : ℕ, 1 ≤ d → ∀ (hd : d + 1 < m),
        (((T e0) ^ d) e0) = eVec ⟨d + 1, hd⟩ := by
      intro d hd1
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hd1
      induction c with
      | zero =>
        intro hd
        rw [pow_one]
        change ⁅e0, e0⁆ = eVec ⟨2, hd⟩
        exact bracket_eZero_eZero (R := K) (m := m) (k := k)
      | succ c ih =>
        intro hd
        have hpow_eq : (T e0) ^ (1 + (c + 1)) = (T e0) ^ ((1 + c) + 1) := by congr 1
        rw [hpow_eq, pow_succ', mul_apply_eq_comp]
        change ⁅((T e0) ^ (1 + c)) e0, e0⁆ = eVec ⟨(1 + c + 1) + 1, hd⟩
        rw [ih (by omega) (by omega)]
        exact bracket_eVec_eZero (R := K) (m := m) (k := k) (i := 1 + c + 1) (by omega) hd
    have heval := LinearMap.congr_fun hpow e0
    change (((T e0) ^ ((m - 1) - 1)) e0) = 0 at heval
    rw [hstep ((m - 1) - 1) (by omega) (by omega)] at heval
    have hm1 := congrFun (congrArg Mu3.e heval) ⟨(m - 1) - 1 + 1, by omega⟩
    simp [eVec] at hm1

end Field

end Mu3

end Papers.arxiv_2306_11111
