module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "A higher-order
   generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
   $\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry",
   arXiv:2312.16431 (v3), https://arxiv.org/abs/2312.16431. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_16431.Defs
public import Papers.arxiv_2312_16431.StaircaseReduction
public import Mathlib.Algebra.Field.Subfield.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Staircase Coupling Equations and Rationality over $\mathcal{K}(f_1, \dots, f_{2N})$

Formalizes the algebraic coupling system expressing $(g_1, \dots, g_{2N})$ as unique rational
functions of $(f_1, \dots, f_{2N})$ and the rationality of $f(l)$ and $g(l)$ over
$K(a_1, \dots, a_{2N}, b, c, t)(f_1, \dots, f_{2N})$ for Nobutaka Nakazono, *"A higher-order
generalization of an $A_4^{(1)}$-surface type $q$-Painlev\'e equation with
$\widetilde{W}\left((A_{2N}\rtimes A_1)^{(1)}\times A_1^{(1)}\right)$ symmetry"*,
`arXiv:2312.16431v3`.

## Main declarations

- `g1RhsSum`, `g1FEq`, `gOddFEq`, `gEvenFEq`, `EqnsGF`, `GFRegular`, `GFDenomNonzero`: algebraic
  coupling relations between $(g_1, \dots, g_{2N})$ and $(f_1, \dots, f_{2N})$ and denominator
  regularity predicates.
- `eqnsGF_of_finiteWindow`, `lemma_g_f`, `solveG1`, `solveGOdd`, `solveGEven`, `solveGTuple`,
  `eqns_g_f_unique`: finite-window and global derivation of `EqnsGF` and unique explicit rational
  solvability for $(g_1, \dots, g_{2N})$.
- `ratFuncSubfield`, `f_mem_ratFuncSubfield`, `solveGTuple_mem_ratFuncSubfield`,
  `g_mem_ratFuncSubfield`: rationality of all $f(l)$ and $g(l)$ ($l \in \mathbb{Z}$) over
  $K(a_1, \dots, a_{2N}, b, c, t)(f_1, \dots, f_{2N})$.

## Source correspondence

- Section 2.2 (`\label{lemma:g_f}`, `\eqref{eqns:g_f}`, `\eqref{eqn:g1_f}`,
  `\eqref{eqn:g2l+3_f}`, `\eqref{eqn:g2l+2_f}`): `EqnsGF`, `eqnsGF_of_finiteWindow`, `lemma_g_f`,
  `solveGTuple`, `eqns_g_f_unique`.
- Section 2.2 (rationality lemma over $\mathcal{K}$): `ratFuncSubfield`, `f_mem_ratFuncSubfield`,
  `solveGTuple_mem_ratFuncSubfield`, `g_mem_ratFuncSubfield`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_16431

section EqnsGF

variable {K : Type*} [Field K]

/-- Rational expression in $(a_0, \dots, a_{2N}, b, c, q)$ and $(f_1, \dots, f_{2N})$ appearing as
the inhomogeneous part of the fractional-linear relation for $g_1$. -/
def g1RhsSum (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q : K) (f : Fin (2 * N) → K) : K :=
  (∑ k : Fin (N - 1),
    ((∏ i : Fin (k.1 + 1), f ⟨2 * i.1, by omega⟩) /
      ((∏ i : Fin (2 * (k.1 + 1)), a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)) *
        c ^ (4 * (k.1 + 1)) * ∏ i : Fin (k.1 + 1), f ⟨2 * i.1 + 1, by omega⟩)) *
      (1 - f ⟨2 * (k.1 + 1), by omega⟩ /
        (a ⟨2 * (k.1 + 1) + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2))) +
  (a 0 ^ (2 * N + 1) /
    (q ^ (2 * N + 1) * c ^ (4 * N) * ∏ i : Fin N, f ⟨2 * i.1 + 1, by omega⟩)) *
    (q ^ (2 * N) * b * c / (∏ i : Fin (2 * N), a i.castSucc ^ (2 * N - i.1)) +
      ∏ i : Fin N, f ⟨2 * i.1, by omega⟩)

/-- Fractional-linear algebraic relation determining $g_1$ from $(f_1, \dots, f_{2N})$. -/
def g1FEq (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q ε : K) (f g : Fin (2 * N) → K) : Prop :=
  ∀ h0 : 0 < 2 * N,
    (1 - f ⟨0, h0⟩ / (a ⟨1, by omega⟩ ^ (2 * N + 1) * c ^ 2)) *
      ((f ⟨0, h0⟩ - ε ^ (2 * (N : ℤ) - 3) * c ^ (6 - 4 * (N : ℤ)) * g ⟨0, h0⟩) /
        (f ⟨0, h0⟩ - q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) * c ^ 4 * g ⟨0, h0⟩)) +
      g1RhsSum N a b c q f = 0

/-- Odd-index algebraic relation between $g_{2l_1+3}$ and $g_{2l_1+1}$ for $0 \le l_1 < N - 1$. -/
def gOddFEq (N : ℕ) (a : Fin (2 * N + 1) → K) (c ε : K) (f g : Fin (2 * N) → K)
    (l₁ : Fin (N - 1)) : Prop :=
  g ⟨2 * l₁.1 + 2, by omega⟩ *
      (ε ^ 2 * f ⟨2 * l₁.1, by omega⟩ - c ^ 4 * g ⟨2 * l₁.1, by omega⟩) *
      (a ⟨2 * l₁.1 + 3, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * l₁.1 + 2, by omega⟩) /
    (f ⟨2 * l₁.1 + 1, by omega⟩ *
      (ε ^ 2 * f ⟨2 * l₁.1 + 2, by omega⟩ - c ^ 4 * g ⟨2 * l₁.1 + 2, by omega⟩) *
      (a ⟨2 * l₁.1 + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * l₁.1, by omega⟩)) =
    ε ^ 2 * a ⟨2 * l₁.1 + 2, by omega⟩ ^ (2 * N + 1) * a ⟨2 * l₁.1 + 3, by omega⟩ ^ (2 * N + 1)

/-- Even-index algebraic relation between $g_{2l_2+2}$ and $g_{2l_2+1}$ for $0 \le l_2 < N$. -/
def gEvenFEq (N : ℕ) (a : Fin (2 * N + 1) → K) (c ε : K) (f g : Fin (2 * N) → K)
    (l₂ : Fin N) : Prop :=
  (c ^ 2 - ε ^ 2 * a ⟨2 * l₂.1 + 2, by omega⟩ ^ (2 * N + 1) * g ⟨2 * l₂.1 + 1, by omega⟩) *
      (ε ^ 2 * a ⟨2 * l₂.1 + 1, by omega⟩ ^ (2 * N + 1) - c ^ 2 * g ⟨2 * l₂.1, by omega⟩) /
    ((1 - a ⟨2 * l₂.1 + 2, by omega⟩ ^ (2 * N + 1) * c ^ 2 * f ⟨2 * l₂.1 + 1, by omega⟩) *
      (a ⟨2 * l₂.1 + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * l₂.1, by omega⟩)) = ε ^ 2

/-- Combined system of $2N$ algebraic relations coupling $(g_1, \dots, g_{2N})$ and
$(f_1, \dots, f_{2N})$. -/
def EqnsGF (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q ε : K) (f g : Fin (2 * N) → K) : Prop :=
  g1FEq N a b c q ε f g ∧ (∀ l₁ : Fin (N - 1), gOddFEq N a c ε f g l₁) ∧
    ∀ l₂ : Fin N, gEvenFEq N a c ε f g l₂

/-- Regularity condition on $(a, c, f)$ ensuring nonvanishing of the $f$-dependent denominators in
`EqnsGF`. -/
def GFRegular (N : ℕ) (a : Fin (2 * N + 1) → K) (c : K) (f : Fin (2 * N) → K) : Prop :=
  (∀ i : Fin (2 * N), f i ≠ 0) ∧
    ∀ k : Fin N, a ⟨2 * k.1 + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * k.1, by omega⟩ ≠ 0 ∧
      1 - a ⟨2 * k.1 + 2, by omega⟩ ^ (2 * N + 1) * c ^ 2 * f ⟨2 * k.1 + 1, by omega⟩ ≠ 0

/-- Nonvanishing of the $(f, g)$-dependent denominators in `g1FEq` and `gOddFEq`. -/
def GFDenomNonzero (N : ℕ) (c q ε : K) (f g : Fin (2 * N) → K) : Prop :=
  (∀ h0 : 0 < 2 * N,
    f ⟨0, h0⟩ - q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) * c ^ 4 * g ⟨0, h0⟩ ≠ 0) ∧
  ∀ l₁ : Fin (N - 1), ε ^ 2 * f ⟨2 * l₁.1 + 2, by omega⟩ - c ^ 4 * g ⟨2 * l₁.1 + 2, by omega⟩ ≠ 0

private def auxA (γ δ : K) (U V : ℤ → K) (l : ℕ) : K :=
  (γ * δ) ^ (2 * (l : ℤ) - 3) * V (2 * (l : ℤ)) /
    (γ ^ (4 * (l : ℤ) - 3) * (γ - δ) * U (2 * (l : ℤ)))

private theorem tel_sum_fin {G : Type*} [AddCommGroup G] (F : ℕ → G) :
    ∀ m : ℕ, (∑ k : Fin m, (F (k.1 + 1) - F k.1)) = F m - F 0
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    rw [tel_sum_fin F m]; abel

private theorem prod_even_ratio {N : ℕ} {U : ℤ → K}
    (hU : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → U m ≠ 0) :
    ∀ (m : ℕ) (_hm : m ≤ N), (∏ i : Fin m, seqRatio U (2 * (i.1 : ℤ) + 1)) = U 0 / U (2 * (m : ℤ))
  | 0, _ => by simp [div_self (hU 0 le_rfl (by omega))]
  | m + 1, hm => by
    rw [Fin.prod_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    rw [prod_even_ratio hU m (by omega), seqRatio_apply,
      show 2 * (m : ℤ) + 1 - 1 = 2 * (m : ℤ) by ring,
      show 2 * (m : ℤ) + 1 + 1 = 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      div_mul_div_cancel₀ (hU (2 * (m : ℤ)) (by omega) (by omega))]

private theorem prod_odd_ratio {N : ℕ} {U : ℤ → K}
    (hU : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → U m ≠ 0) :
    ∀ (m : ℕ) (_hm : m ≤ N),
      (∏ i : Fin m, seqRatio U (2 * (i.1 : ℤ) + 2)) = U 1 / U (2 * (m : ℤ) + 1)
  | 0, _ => by simp [div_self (hU 1 (by omega) (by omega))]
  | m + 1, hm => by
    rw [Fin.prod_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    rw [prod_odd_ratio hU m (by omega), seqRatio_apply,
      show 2 * (m : ℤ) + 2 - 1 = 2 * (m : ℤ) + 1 by ring,
      show 2 * (m : ℤ) + 2 + 1 = 2 * ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring,
      div_mul_div_cancel₀ (hU (2 * (m : ℤ) + 1) (by omega) (by omega))]

private theorem v_even_of_ce {α : ℤ → K} {γ δ : K} {U V : ℤ → K} {l : ℤ}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hU1 : U (2 * l + 1) ≠ 0) (hce : ode1DCe α γ δ U V l) :
    V (2 * l) = (δ ^ 3 * U (2 * l + 1) / γ ^ 3) *
      (U (2 * l) / V (2 * l + 1) + γ ^ 3 * (γ - δ) / ((γ * δ) ^ (2 * l) * α (2 * l))) := by
  have h0 : U (2 * l) / V (2 * l + 1) - γ ^ 3 * V (2 * l) / (δ ^ 3 * U (2 * l + 1)) +
      γ ^ 3 * (γ - δ) / ((γ * δ) ^ (2 * l) * α (2 * l)) = 0 := hce
  have h : γ ^ 3 * V (2 * l) / (δ ^ 3 * U (2 * l + 1)) =
      U (2 * l) / V (2 * l + 1) + γ ^ 3 * (γ - δ) / ((γ * δ) ^ (2 * l) * α (2 * l)) := by
    linear_combination -h0
  calc V (2 * l) = (δ ^ 3 * U (2 * l + 1) / γ ^ 3) *
        (γ ^ 3 * V (2 * l) / (δ ^ 3 * U (2 * l + 1))) := by field_simp
    _ = _ := by rw [h]

private theorem v_even_succ_of_co {α : ℤ → K} {γ δ : K} {U V : ℤ → K} {l : ℤ}
    (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hU1 : U (2 * l + 1) ≠ 0) (hco : ode1DCo α γ δ U V l) :
    V (2 * l + 2) = (δ * U (2 * l + 1) / γ) *
      (U (2 * l + 2) / V (2 * l + 1) + γ * (γ - δ) / ((γ * δ) ^ (2 * l) * α (2 * l + 1))) := by
  have h0 : U (2 * l + 2) / V (2 * l + 1) - γ * V (2 * l + 2) / (δ * U (2 * l + 1)) +
      γ * (γ - δ) / ((γ * δ) ^ (2 * l) * α (2 * l + 1)) = 0 := hco
  have h : γ * V (2 * l + 2) / (δ * U (2 * l + 1)) =
      U (2 * l + 2) / V (2 * l + 1) + γ * (γ - δ) / ((γ * δ) ^ (2 * l) * α (2 * l + 1)) := by
    linear_combination -h0
  calc V (2 * l + 2) = (δ * U (2 * l + 1) / γ) *
        (γ * V (2 * l + 2) / (δ * U (2 * l + 1))) := by field_simp
    _ = _ := by rw [h]

private theorem auxA_rat {N : ℕ} {P : StaircaseParams K N} (hP : P.Nonzero) (hγδ : P.γ ≠ P.δ)
    {U V : ℤ → K} (hU : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → U m ≠ 0)
    (hV : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → V m ≠ 0) (k : Fin N) :
    auxA P.γ P.δ U V k.1 / auxA P.γ P.δ U V (k.1 + 1) =
      P.c ^ 4 * seqRatio V (2 * (k.1 : ℤ) + 1) /
        ((P.γ * P.δ) ^ 2 * seqRatio U (2 * (k.1 : ℤ) + 1)) := by
  rcases (StaircaseParams.nonzero_def P).mp hP with ⟨_, hγ, hδ, _, _⟩
  have hε := mul_ne_zero hγ hδ; have hsub := sub_ne_zero.mpr hγδ
  dsimp only [auxA]; rw [seqRatio_apply, seqRatio_apply, P.c_eq]; push_cast
  rw [show 2 * ((k.1 : ℤ) + 1) - 3 = (2 * (k.1 : ℤ) - 3) + 2 by ring,
    show 4 * ((k.1 : ℤ) + 1) - 3 = (4 * (k.1 : ℤ) - 3) + 4 by ring,
    zpow_add₀ hε, zpow_add₀ hγ, zpow_ofNat, zpow_ofNat,
    show 2 * (k.1 : ℤ) + 1 - 1 = 2 * (k.1 : ℤ) by ring,
    show 2 * (k.1 : ℤ) + 1 + 1 = 2 * ((k.1 : ℤ) + 1) by ring]
  have := hU (2 * k.1) (by omega) (by omega); have := hU (2 * ((k.1 : ℤ) + 1)) (by omega) (by omega)
  have := hV (2 * k.1) (by omega) (by omega); have := hV (2 * ((k.1 : ℤ) + 1)) (by omega) (by omega)
  have := zpow_ne_zero (2 * (k.1 : ℤ) - 3) hε; have := zpow_ne_zero (4 * (k.1 : ℤ) - 3) hγ
  field_simp

private theorem auxA_diff {N : ℕ} {P : StaircaseParams K N} (hP : P.Nonzero) (hγδ : P.γ ≠ P.δ)
    {U V : ℤ → K} (hU : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → U m ≠ 0)
    (hV : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → V m ≠ 0)
    (hCe : ∀ l : ℤ, 0 ≤ l → l ≤ N → ode1DCe P.α P.γ P.δ U V l)
    (hCo : ∀ l : ℤ, 0 ≤ l → l < N → ode1DCo P.α P.γ P.δ U V l) (k : Fin N) :
    auxA P.γ P.δ U V (k.1 + 1) - auxA P.γ P.δ U V k.1 =
      -(U (2 * (k.1 : ℤ) + 1) / (P.α (2 * (k.1 : ℤ)) * P.γ ^ (4 * k.1) * U (2 * (k.1 : ℤ)))) *
        (1 - seqRatio U (2 * (k.1 : ℤ) + 1) /
          (P.a ⟨2 * k.1 + 1, by omega⟩ ^ (2 * N + 1) * P.c ^ 2)) := by
  rcases (StaircaseParams.nonzero_def P).mp hP with ⟨hα, hγ, hδ, _, _⟩
  have hε := mul_ne_zero hγ hδ; have hsub := sub_ne_zero.mpr hγδ
  dsimp only [auxA]; rw [seqRatio_apply, P.c_eq]; push_cast
  have ha1 := P.a_succ_pow ⟨2 * k.1, by omega⟩
  change P.a ⟨2 * k.1 + 1, _⟩ ^ (2 * N + 1) = P.α (2 * (k.1 : ℤ) + 1) / P.α (2 * (k.1 : ℤ)) at ha1
  rw [ha1, show 2 * ((k.1 : ℤ) + 1) - 3 = 2 * (k.1 : ℤ) - 1 by ring,
    show 2 * ((k.1 : ℤ) + 1) = 2 * (k.1 : ℤ) + 2 by ring,
    v_even_of_ce hγ hδ (hU _ (by omega) (by omega)) (hCe k.1 (by omega) (by omega)),
    v_even_succ_of_co hγ hδ (hU _ (by omega) (by omega)) (hCo k.1 (by omega) (by omega)),
    zpow_sub₀ hε, zpow_one, zpow_sub₀ hε, zpow_ofNat,
    show 4 * ((k.1 : ℤ) + 1) - 3 = 4 * (k.1 : ℤ) + 1 by ring, zpow_add_one₀ hγ, zpow_sub₀ hγ,
    zpow_ofNat, show (4 : ℤ) * k.1 = ((4 * k.1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
    show 2 * (k.1 : ℤ) + 1 - 1 = 2 * (k.1 : ℤ) by ring,
    show 2 * (k.1 : ℤ) + 1 + 1 = 2 * (k.1 : ℤ) + 2 by ring]
  have := zpow_ne_zero (2 * (k.1 : ℤ)) hε; have := pow_ne_zero (4 * k.1) hγ
  have := hU (2 * k.1) (by omega) (by omega); have := hU (2 * (k.1 : ℤ) + 2) (by omega) (by omega)
  have := hV (2 * (k.1 : ℤ) + 1) (by omega) (by omega)
  have := hα (2 * k.1); have := hα (2 * (k.1 : ℤ) + 1); field_simp; ring

private theorem auxA_bc {N : ℕ} {P : StaircaseParams K N} (hP : P.Nonzero) (hγδ : P.γ ≠ P.δ)
    {U V : ℤ → K} (hU : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → U m ≠ 0)
    (hV : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → V m ≠ 0)
    (hCeN : ode1DCe P.α P.γ P.δ U V N) (hBo0 : ode1DBo N P.β₀ P.γ P.δ U V 0) :
    auxA P.γ P.δ U V N - ((P.γ * P.δ) ^ (2 * (N : ℤ) - 1) / P.γ ^ (4 * (N : ℤ) - 2)) *
        auxA P.γ P.δ U V 0 =
      (U (2 * (N : ℤ) + 1) / (P.α (2 * (N : ℤ)) * P.γ ^ (4 * N) * U 0)) *
        (P.α (2 * (N : ℤ)) * P.β₀ * P.γ + U 0 / U (2 * (N : ℤ))) := by
  rcases (StaircaseParams.nonzero_def P).mp hP with ⟨hα, hγ, hδ, _, _⟩
  have hε := mul_ne_zero hγ hδ; have hsub := sub_ne_zero.mpr hγδ
  have hV0_bo : V 0 = (P.δ ^ 4 * U (2 * (N : ℤ) + 1) / P.γ ^ 4) *
      (U 0 / V (2 * (N : ℤ) + 1) -
        P.β₀ * P.γ ^ 4 * (P.γ - P.δ) / (P.γ * P.δ) ^ (2 * (N : ℤ))) := by
    have hb : U (2 * 0) / V (2 * 0 + 2 * (N : ℤ) + 1) -
        P.γ ^ 4 * V (2 * 0) / (P.δ ^ 4 * U (2 * 0 + 2 * (N : ℤ) + 1)) -
        P.β₀ * P.γ ^ 4 * (P.γ - P.δ) / (P.γ * P.δ) ^ (2 * (0 + (N : ℤ))) = 0 := hBo0
    simp only [mul_zero, zero_add] at hb
    have h1 : P.γ ^ 4 * V 0 / (P.δ ^ 4 * U (2 * (N : ℤ) + 1)) = U 0 / V (2 * (N : ℤ) + 1) -
        P.β₀ * P.γ ^ 4 * (P.γ - P.δ) / (P.γ * P.δ) ^ (2 * (N : ℤ)) := by linear_combination -hb
    have := hU (2 * (N : ℤ) + 1) (by omega) (by omega)
    calc V 0 = (P.δ ^ 4 * U (2 * (N : ℤ) + 1) / P.γ ^ 4) *
          (P.γ ^ 4 * V 0 / (P.δ ^ 4 * U (2 * (N : ℤ) + 1))) := by field_simp
      _ = _ := by rw [h1]
  dsimp only [auxA]; push_cast
  rw [v_even_of_ce hγ hδ (hU _ (by omega) (by omega)) hCeN, hV0_bo,
    zpow_sub₀ hε, zpow_ofNat, zpow_sub₀ hε, zpow_one, zpow_sub₀ hγ, zpow_ofNat,
    zpow_sub₀ hγ, zpow_ofNat, show (4 : ℤ) * N = ((4 * N : ℕ) : ℤ) by push_cast; rfl,
    zpow_natCast, zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat]
  have := zpow_ne_zero (2 * (N : ℤ)) hε; have := pow_ne_zero (4 * N) hγ
  have := hU 0 le_rfl (by omega); have := hU (2 * N) (by omega) (by omega)
  have := hV (2 * (N : ℤ) + 1) (by omega) (by omega); have := hα (2 * N); field_simp; ring

private theorem eqnsGF_gEven {N : ℕ} {P : StaircaseParams K N} (hP : P.Nonzero) {U V : ℤ → K}
    (hU : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → U m ≠ 0)
    (hV : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → V m ≠ 0)
    (hCe : ∀ l : ℤ, 0 ≤ l → l ≤ N → ode1DCe P.α P.γ P.δ U V l)
    (hCo : ∀ l : ℤ, 0 ≤ l → l < N → ode1DCo P.α P.γ P.δ U V l)
    (hReg : GFRegular N P.a P.c (fun i ↦ seqRatio U (i.1 + 1))) (l₂ : Fin N) :
    gEvenFEq N P.a P.c (P.γ * P.δ)
      (fun i ↦ seqRatio U (i.1 + 1)) (fun i ↦ seqRatio V (i.1 + 1)) l₂ := by
  rcases (StaircaseParams.nonzero_def P).mp hP with ⟨hα, hγ, hδ, _, _⟩
  have hε := mul_ne_zero hγ hδ; dsimp only [gEvenFEq]
  rw [div_eq_iff (mul_ne_zero (hReg.2 l₂).2 (hReg.2 l₂).1)]
  simp only [seqRatio_apply, P.c_eq]; push_cast
  rw [show 2 * (l₂.1 : ℤ) + 1 + 1 - 1 = 2 * (l₂.1 : ℤ) + 1 by ring,
    show 2 * (l₂.1 : ℤ) + 1 + 1 + 1 = 2 * (l₂.1 : ℤ) + 3 by ring,
    show 2 * (l₂.1 : ℤ) + 1 - 1 = 2 * (l₂.1 : ℤ) by ring,
    show 2 * (l₂.1 : ℤ) + 1 + 1 = 2 * (l₂.1 : ℤ) + 2 by ring]
  have hV2_ne := hV (2 * (l₂.1 : ℤ) + 2) (by omega) (by omega)
  apply (mul_left_inj' hV2_ne).mp
  have hV3_inv : V (2 * (l₂.1 : ℤ) + 1) / V (2 * (l₂.1 : ℤ) + 3) =
      (V (2 * (l₂.1 : ℤ) + 1) / U (2 * (l₂.1 : ℤ) + 2)) *
        (P.γ ^ 3 * V (2 * (l₂.1 : ℤ) + 2) / (P.δ ^ 3 * U (2 * (l₂.1 : ℤ) + 3)) -
          P.γ ^ 3 * (P.γ - P.δ) /
            ((P.γ * P.δ) ^ (2 * (l₂.1 : ℤ)) * (P.γ * P.δ) ^ 2 * P.α (2 * (l₂.1 : ℤ) + 2))) := by
    have h2 : U (2 * ((l₂.1 : ℤ) + 1)) / V (2 * ((l₂.1 : ℤ) + 1) + 1) -
        P.γ ^ 3 * V (2 * ((l₂.1 : ℤ) + 1)) / (P.δ ^ 3 * U (2 * ((l₂.1 : ℤ) + 1) + 1)) +
        P.γ ^ 3 * (P.γ - P.δ) /
          ((P.γ * P.δ) ^ (2 * ((l₂.1 : ℤ) + 1)) * P.α (2 * ((l₂.1 : ℤ) + 1))) = 0 :=
      hCe ((l₂.1 : ℤ) + 1) (by omega) (by omega)
    rw [show 2 * ((l₂.1 : ℤ) + 1) + 1 = 2 * (l₂.1 : ℤ) + 3 by ring,
      show 2 * ((l₂.1 : ℤ) + 1) = 2 * (l₂.1 : ℤ) + 2 by ring, zpow_add₀ hε, zpow_ofNat] at h2
    have h1 : U (2 * (l₂.1 : ℤ) + 2) / V (2 * (l₂.1 : ℤ) + 3) =
        P.γ ^ 3 * V (2 * (l₂.1 : ℤ) + 2) / (P.δ ^ 3 * U (2 * (l₂.1 : ℤ) + 3)) -
          P.γ ^ 3 * (P.γ - P.δ) /
            ((P.γ * P.δ) ^ (2 * (l₂.1 : ℤ)) * (P.γ * P.δ) ^ 2 * P.α (2 * (l₂.1 : ℤ) + 2)) := by
      linear_combination h2
    rw [← h1, div_mul_div_cancel₀ (hU (2 * (l₂.1 : ℤ) + 2) (by omega) (by omega))]
  have ha1 := P.a_succ_pow ⟨2 * l₂.1, by omega⟩
  have ha2 := P.a_succ_pow ⟨2 * l₂.1 + 1, by omega⟩
  change P.a ⟨2 * l₂.1 + 1, _⟩ ^ (2 * N + 1) =
    P.α (2 * (l₂.1 : ℤ) + 1) / P.α (2 * (l₂.1 : ℤ)) at ha1
  change P.a ⟨2 * l₂.1 + 2, _⟩ ^ (2 * N + 1) =
    P.α (2 * (l₂.1 : ℤ) + 2) / P.α (2 * (l₂.1 : ℤ) + 1) at ha2
  rw [show (P.γ ^ 2 - (P.γ * P.δ) ^ 2 * P.a ⟨2 * l₂.1 + 2, by omega⟩ ^ (2 * N + 1) *
        (V (2 * (l₂.1 : ℤ) + 1) / V (2 * (l₂.1 : ℤ) + 3))) *
      ((P.γ * P.δ) ^ 2 * P.a ⟨2 * l₂.1 + 1, by omega⟩ ^ (2 * N + 1) -
        P.γ ^ 2 * (V (2 * (l₂.1 : ℤ)) / V (2 * (l₂.1 : ℤ) + 2))) * V (2 * (l₂.1 : ℤ) + 2) =
      (P.γ ^ 2 - (P.γ * P.δ) ^ 2 * P.a ⟨2 * l₂.1 + 2, by omega⟩ ^ (2 * N + 1) *
        (V (2 * (l₂.1 : ℤ) + 1) / V (2 * (l₂.1 : ℤ) + 3))) *
      ((P.γ * P.δ) ^ 2 * P.a ⟨2 * l₂.1 + 1, by omega⟩ ^ (2 * N + 1) * V (2 * (l₂.1 : ℤ) + 2) -
        P.γ ^ 2 * V (2 * (l₂.1 : ℤ))) by field_simp,
    hV3_inv, v_even_of_ce hγ hδ (hU _ (by omega) (by omega)) (hCe l₂.1 (by omega) (by omega)),
    v_even_succ_of_co hγ hδ (hU _ (by omega) (by omega)) (hCo l₂.1 (by omega) (by omega)), ha1, ha2]
  have := zpow_ne_zero (2 * (l₂.1 : ℤ)) hε
  have := hU (2 * l₂.1) (by omega) (by omega); have := hU (2 * (l₂.1 : ℤ) + 2) (by omega) (by omega)
  have := hU (2 * (l₂.1 : ℤ) + 3) (by omega) (by omega)
  have := hV (2 * (l₂.1 : ℤ) + 1) (by omega) (by omega)
  have := hα (2 * l₂.1); have := hα (2 * (l₂.1 : ℤ) + 1); have := hα (2 * (l₂.1 : ℤ) + 2)
  field_simp; ring

private theorem eqnsGF_gOdd {N : ℕ} {P : StaircaseParams K N} (hP : P.Nonzero) (hγδ : P.γ ≠ P.δ)
    {U V : ℤ → K} (hU : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → U m ≠ 0)
    (hV : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → V m ≠ 0)
    (hCe : ∀ l : ℤ, 0 ≤ l → l ≤ N → ode1DCe P.α P.γ P.δ U V l)
    (hCo : ∀ l : ℤ, 0 ≤ l → l < N → ode1DCo P.α P.γ P.δ U V l)
    (hReg : GFRegular N P.a P.c (fun i ↦ seqRatio U (i.1 + 1)))
    (hfg_ne : ∀ k : Fin N, (P.γ * P.δ) ^ 2 * seqRatio U (2 * (k.1 : ℤ) + 1) -
      P.c ^ 4 * seqRatio V (2 * (k.1 : ℤ) + 1) ≠ 0) (l₁ : Fin (N - 1)) :
    gOddFEq N P.a P.c (P.γ * P.δ)
      (fun i ↦ seqRatio U (i.1 + 1)) (fun i ↦ seqRatio V (i.1 + 1)) l₁ := by
  rcases (StaircaseParams.nonzero_def P).mp hP with ⟨hα, hγ, hδ, _, ha⟩
  have hε := mul_ne_zero hγ hδ; have hsub := sub_ne_zero.mpr hγδ; have hc := P.c_eq ▸ hγ
  set f : Fin (2 * N) → K := fun i ↦ seqRatio U (i.1 + 1)
  set g : Fin (2 * N) → K := fun i ↦ seqRatio V (i.1 + 1)
  set k0 : Fin N := ⟨l₁.1, by omega⟩; set k1 : Fin N := ⟨l₁.1 + 1, by omega⟩
  have hf0 : seqRatio U (2 * (l₁.1 : ℤ) + 1) = f ⟨2 * l₁.1, by omega⟩ := by dsimp [f]
  have hg0 : seqRatio V (2 * (l₁.1 : ℤ) + 1) = g ⟨2 * l₁.1, by omega⟩ := by dsimp [g]
  have hk1_f : seqRatio U (2 * ((l₁.1 + 1 : ℕ) : ℤ) + 1) = f ⟨2 * l₁.1 + 2, by omega⟩ := by
    dsimp [f]; congr 1
  have hk1_g : seqRatio V (2 * ((l₁.1 + 1 : ℕ) : ℤ) + 1) = g ⟨2 * l₁.1 + 2, by omega⟩ := by
    dsimp [g]; congr 1
  have hA1 : auxA P.γ P.δ U V (l₁.1 + 1) ≠ 0 := div_ne_zero
    (mul_ne_zero (zpow_ne_zero _ hε) (hV _ (by omega) (by omega)))
    (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hγ) hsub) (hU _ (by omega) (by omega)))
  have hA2 : auxA P.γ P.δ U V (l₁.1 + 2) ≠ 0 := div_ne_zero
    (mul_ne_zero (zpow_ne_zero _ hε) (hV _ (by omega) (by omega)))
    (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hγ) hsub) (hU _ (by omega) (by omega)))
  have hr0 := auxA_rat hP hγδ hU hV k0; have hr1 := auxA_rat hP hγδ hU hV k1
  dsimp only [k0, k1] at hr0 hr1; rw [hf0, hg0] at hr0; rw [hk1_f, hk1_g] at hr1
  have hfg1 : (P.γ * P.δ) ^ 2 * f ⟨2 * l₁.1 + 2, by omega⟩ -
      P.c ^ 4 * g ⟨2 * l₁.1 + 2, by omega⟩ ≠ 0 := by
    have h := hfg_ne k1; dsimp only [k1] at h; rwa [hk1_f, hk1_g] at h
  have hdivA : (auxA P.γ P.δ U V (l₁.1 + 1) - auxA P.γ P.δ U V l₁.1) /
      (auxA P.γ P.δ U V (l₁.1 + 2) - auxA P.γ P.δ U V (l₁.1 + 1)) =
      P.c ^ 4 * g ⟨2 * l₁.1 + 2, by omega⟩ *
        ((P.γ * P.δ) ^ 2 * f ⟨2 * l₁.1, by omega⟩ - P.c ^ 4 * g ⟨2 * l₁.1, by omega⟩) /
      ((P.γ * P.δ) ^ 2 * f ⟨2 * l₁.1, by omega⟩ *
        ((P.γ * P.δ) ^ 2 * f ⟨2 * l₁.1 + 2, by omega⟩ - P.c ^ 4 * g ⟨2 * l₁.1 + 2, by omega⟩)) := by
    have hA0_eq : auxA P.γ P.δ U V l₁.1 = auxA P.γ P.δ U V (l₁.1 + 1) *
        (P.c ^ 4 * g ⟨2 * l₁.1, by omega⟩ / ((P.γ * P.δ) ^ 2 * f ⟨2 * l₁.1, by omega⟩)) := by
      rw [← hr0, mul_div_cancel₀ _ hA1]
    have hA2_eq : auxA P.γ P.δ U V (l₁.1 + 2) = auxA P.γ P.δ U V (l₁.1 + 1) *
        ((P.γ * P.δ) ^ 2 * f ⟨2 * l₁.1 + 2, by omega⟩ /
          (P.c ^ 4 * g ⟨2 * l₁.1 + 2, by omega⟩)) := by
      have h1 := congrArg (auxA P.γ P.δ U V (l₁.1 + 2) * ·) hr1; rw [mul_div_cancel₀ _ hA2] at h1
      have : g ⟨2 * l₁.1 + 2, by omega⟩ ≠ 0 :=
        div_ne_zero (hV _ (by omega) (by omega)) (hV _ (by omega) (by omega))
      have := hReg.1 ⟨2 * l₁.1 + 2, by omega⟩; field_simp at h1 ⊢; linear_combination -h1
    rw [hA0_eq, hA2_eq]; have := hReg.1 ⟨2 * l₁.1, by omega⟩
    have : g ⟨2 * l₁.1 + 2, by omega⟩ ≠ 0 :=
      div_ne_zero (hV _ (by omega) (by omega)) (hV _ (by omega) (by omega))
    field_simp
  have hdivU : (auxA P.γ P.δ U V (l₁.1 + 1) - auxA P.γ P.δ U V l₁.1) /
      (auxA P.γ P.δ U V (l₁.1 + 2) - auxA P.γ P.δ U V (l₁.1 + 1)) =
      P.c ^ 4 * P.a ⟨2 * l₁.1 + 2, by omega⟩ ^ (2 * N + 1) *
        P.a ⟨2 * l₁.1 + 3, by omega⟩ ^ (2 * N + 1) *
        (f ⟨2 * l₁.1 + 1, by omega⟩ / f ⟨2 * l₁.1, by omega⟩) *
        (P.a ⟨2 * l₁.1 + 1, by omega⟩ ^ (2 * N + 1) * P.c ^ 2 - f ⟨2 * l₁.1, by omega⟩) /
        (P.a ⟨2 * l₁.1 + 3, by omega⟩ ^ (2 * N + 1) * P.c ^ 2 - f ⟨2 * l₁.1 + 2, by omega⟩) := by
    have hd0 := auxA_diff hP hγδ hU hV hCe hCo k0; have hd1 := auxA_diff hP hγδ hU hV hCe hCo k1
    dsimp only [k0, k1] at hd0 hd1
    have ha_idx : (⟨2 * (l₁.1 + 1) + 1, by omega⟩ : Fin (2 * N + 1)) =
        ⟨2 * l₁.1 + 3, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hf0] at hd0; rw [hk1_f, ha_idx] at hd1; rw [hd0, hd1]
    have ha1 := P.a_succ_pow ⟨2 * l₁.1, by omega⟩; have ha2 := P.a_succ_pow ⟨2 * l₁.1 + 1, by omega⟩
    change P.a ⟨2 * l₁.1 + 1, _⟩ ^ (2 * N + 1) =
      P.α (2 * (l₁.1 : ℤ) + 1) / P.α (2 * (l₁.1 : ℤ)) at ha1
    change P.a ⟨2 * l₁.1 + 2, _⟩ ^ (2 * N + 1) =
      P.α (2 * (l₁.1 : ℤ) + 2) / P.α (2 * (l₁.1 : ℤ) + 1) at ha2
    have hα_rel : P.α (2 * ((l₁.1 + 1 : ℕ) : ℤ)) = P.α (2 * (l₁.1 : ℤ)) *
        P.a ⟨2 * l₁.1 + 1, by omega⟩ ^ (2 * N + 1) *
          P.a ⟨2 * l₁.1 + 2, by omega⟩ ^ (2 * N + 1) := by
      rw [ha1, ha2, show (2 : ℤ) * ↑(l₁.1 + 1) = 2 * (l₁.1 : ℤ) + 2 by push_cast; ring]
      have := hα (2 * l₁.1); have := hα (2 * (l₁.1 : ℤ) + 1); field_simp
    have hf_rel : f ⟨2 * l₁.1 + 1, by omega⟩ / f ⟨2 * l₁.1, by omega⟩ =
        (U (2 * (l₁.1 : ℤ) + 1) / U (2 * ((l₁.1 + 1 : ℕ) : ℤ) + 1)) *
          (U (2 * (l₁.1 : ℤ) + 2) / U (2 * (l₁.1 : ℤ))) := by
      dsimp only [f]; simp only [seqRatio_apply]; push_cast
      rw [show 2 * (l₁.1 : ℤ) + 1 + 1 - 1 = 2 * (l₁.1 : ℤ) + 1 by ring,
        show 2 * (l₁.1 : ℤ) + 1 + 1 + 1 = 2 * ((l₁.1 : ℤ) + 1) + 1 by ring,
        show 2 * (l₁.1 : ℤ) + 1 - 1 = 2 * (l₁.1 : ℤ) by ring,
        show 2 * (l₁.1 : ℤ) + 1 + 1 = 2 * (l₁.1 : ℤ) + 2 by ring]
      have := hU (2 * l₁.1) (by omega) (by omega)
      have := hU (2 * (l₁.1 : ℤ) + 2) (by omega) (by omega)
      have := hU (2 * ((l₁.1 : ℤ) + 1) + 1) (by omega) (by omega); field_simp
    rw [hα_rel, hf_rel, show 4 * (l₁.1 + 1) = 4 * l₁.1 + 4 by ring, pow_add P.γ (4 * l₁.1) 4,
      show (2 : ℤ) * ↑(l₁.1 + 1) = 2 * (l₁.1 : ℤ) + 2 by push_cast; ring, P.c_eq]
    have := hU (2 * l₁.1) (by omega) (by omega)
    have := hU (2 * (l₁.1 : ℤ) + 2) (by omega) (by omega)
    have := hU (2 * (l₁.1 : ℤ) + 2 + 1) (by omega) (by omega)
    have := hα (2 * l₁.1); have := pow_ne_zero (4 * l₁.1) hγ
    have := ha ⟨2 * l₁.1 + 1, by omega⟩; have := ha ⟨2 * l₁.1 + 2, by omega⟩
    have := ha ⟨2 * l₁.1 + 3, by omega⟩
    have hr0' : P.a ⟨2 * l₁.1 + 1, by omega⟩ ^ (2 * N + 1) * P.γ ^ 2 -
        f ⟨2 * l₁.1, by omega⟩ ≠ 0 := P.c_eq ▸ (hReg.2 k0).1
    have hr1' : P.a ⟨2 * l₁.1 + 3, by omega⟩ ^ (2 * N + 1) * P.γ ^ 2 -
        f ⟨2 * l₁.1 + 2, by omega⟩ ≠ 0 := by
      have h := (hReg.2 k1).1; dsimp only [k1] at h
      have hfe : (⟨2 * (l₁.1 + 1), by omega⟩ : Fin (2 * N)) = ⟨2 * l₁.1 + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [hfe, ha_idx, P.c_eq] at h
    field_simp
  have heq := hdivA.symm.trans hdivU
  have hf0_ne := hReg.1 ⟨2 * l₁.1, by omega⟩; have hf1_ne := hReg.1 ⟨2 * l₁.1 + 1, by omega⟩
  have hr0_ne : P.a ⟨2 * l₁.1 + 1, by omega⟩ ^ (2 * N + 1) * P.c ^ 2 -
      f ⟨2 * l₁.1, by omega⟩ ≠ 0 := (hReg.2 k0).1
  have hr1_ne : P.a ⟨2 * l₁.1 + 3, by omega⟩ ^ (2 * N + 1) * P.c ^ 2 -
      f ⟨2 * l₁.1 + 2, by omega⟩ ≠ 0 := by
    have h := (hReg.2 k1).1; dsimp only [k1] at h
    have hfe : (⟨2 * (l₁.1 + 1), by omega⟩ : Fin (2 * N)) = ⟨2 * l₁.1 + 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have ha_idx : (⟨2 * (l₁.1 + 1) + 1, by omega⟩ : Fin (2 * N + 1)) =
        ⟨2 * l₁.1 + 3, by omega⟩ := Fin.ext (by dsimp; omega)
    rwa [hfe, ha_idx] at h
  dsimp only [gOddFEq]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero hf1_ne hfg1) hr0_ne)]
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hε) hf0_ne) hfg1) hr1_ne] at heq
  apply (mul_left_inj' (mul_ne_zero (pow_ne_zero 4 hc) hf0_ne)).mp
  have h1 := congrArg (· * f ⟨2 * l₁.1, by omega⟩) heq
  have hdiv : f ⟨2 * l₁.1 + 1, by omega⟩ / f ⟨2 * l₁.1, by omega⟩ * f ⟨2 * l₁.1, by omega⟩ =
      f ⟨2 * l₁.1 + 1, by omega⟩ := div_mul_cancel₀ _ hf0_ne
  linear_combination h1 + P.c ^ 4 * P.a ⟨2 * l₁.1 + 2, by omega⟩ ^ (2 * N + 1) *
    P.a ⟨2 * l₁.1 + 3, by omega⟩ ^ (2 * N + 1) *
    (P.a ⟨2 * l₁.1 + 1, by omega⟩ ^ (2 * N + 1) * P.c ^ 2 - f ⟨2 * l₁.1, by omega⟩) *
    ((P.γ * P.δ) ^ 2 * f ⟨2 * l₁.1, by omega⟩ *
      ((P.γ * P.δ) ^ 2 * f ⟨2 * l₁.1 + 2, by omega⟩ - P.c ^ 4 * g ⟨2 * l₁.1 + 2, by omega⟩)) * hdiv

/-- Finite-window derivation of `EqnsGF` and `GFDenomNonzero` from `ode1DCe` on `[0, N]`,
`ode1DCo` on `[0, N - 1]`, and `ode1DBo` at `0`. -/
theorem eqnsGF_of_finiteWindow {N : ℕ} (hN : 1 ≤ N) {P : StaircaseParams K N} (hP : P.Nonzero)
    (hγδ : P.γ ≠ P.δ) {U V : ℤ → K}
    (hU : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → U m ≠ 0)
    (hV : ∀ m : ℤ, 0 ≤ m → m ≤ 2 * (N : ℤ) + 1 → V m ≠ 0)
    (hCe : ∀ l : ℤ, 0 ≤ l → l ≤ N → ode1DCe P.α P.γ P.δ U V l)
    (hCo : ∀ l : ℤ, 0 ≤ l → l < N → ode1DCo P.α P.γ P.δ U V l)
    (hBo0 : ode1DBo N P.β₀ P.γ P.δ U V 0)
    (hReg : GFRegular N P.a P.c (fun i ↦ seqRatio U (i.1 + 1))) :
    EqnsGF N P.a P.b P.c P.q (P.γ * P.δ)
        (fun i ↦ seqRatio U (i.1 + 1)) (fun i ↦ seqRatio V (i.1 + 1)) ∧
      GFDenomNonzero N P.c P.q (P.γ * P.δ)
        (fun i ↦ seqRatio U (i.1 + 1)) (fun i ↦ seqRatio V (i.1 + 1)) := by
  rcases (StaircaseParams.nonzero_def P).mp hP with ⟨hα, hγ, hδ, _, ha⟩
  have hε := mul_ne_zero hγ hδ; have hsub := sub_ne_zero.mpr hγδ
  set f : Fin (2 * N) → K := fun i ↦ seqRatio U (i.1 + 1)
  set g : Fin (2 * N) → K := fun i ↦ seqRatio V (i.1 + 1)
  set A := auxA P.γ P.δ U V
  have hA_ne : ∀ l ≤ N, A l ≠ 0 := fun l hl ↦ div_ne_zero
    (mul_ne_zero (zpow_ne_zero _ hε) (hV _ (by omega) (by omega)))
    (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hγ) hsub) (hU _ (by omega) (by omega)))
  have h1m_ne : ∀ k : Fin N, 1 - seqRatio U (2 * (k.1 : ℤ) + 1) /
      (P.a ⟨2 * k.1 + 1, by omega⟩ ^ (2 * N + 1) * P.c ^ 2) ≠ 0 := fun k ↦ by
    have hc := P.c_eq ▸ hγ; have hak := ha ⟨2 * k.1 + 1, by omega⟩
    rw [one_sub_div (mul_ne_zero (pow_ne_zero _ hak) (pow_ne_zero _ hc))]
    have hr : P.a ⟨2 * k.1 + 1, by omega⟩ ^ (2 * N + 1) * P.c ^ 2 -
        seqRatio U (2 * (k.1 : ℤ) + 1) ≠ 0 := by
      have h := (hReg.2 k).1
      rwa [show f ⟨2 * k.1, by omega⟩ = seqRatio U (2 * (k.1 : ℤ) + 1) by dsimp [f]] at h
    exact div_ne_zero hr (mul_ne_zero (pow_ne_zero _ hak) (pow_ne_zero _ hc))
  have hAdiff_ne : ∀ k : Fin N, A (k.1 + 1) - A k.1 ≠ 0 := fun k ↦ by
    rw [auxA_diff hP hγδ hU hV hCe hCo k]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (hU _ (by omega) (by omega))
      (mul_ne_zero (mul_ne_zero (hα _) (pow_ne_zero _ hγ))
        (hU _ (by omega) (by omega))))) (h1m_ne k)
  have hfg_ne : ∀ k : Fin N, (P.γ * P.δ) ^ 2 * seqRatio U (2 * (k.1 : ℤ) + 1) -
      P.c ^ 4 * seqRatio V (2 * (k.1 : ℤ) + 1) ≠ 0 := fun k h0 ↦ by
    have hr := auxA_rat hP hγδ hU hV k
    have hf_ne : seqRatio U (2 * (k.1 : ℤ) + 1) ≠ 0 :=
      div_ne_zero (hU _ (by omega) (by omega)) (hU _ (by omega) (by omega))
    rw [← sub_eq_zero.mp h0, div_self (mul_ne_zero (pow_ne_zero 2 hε) hf_ne)] at hr
    exact hAdiff_ne k (sub_eq_zero.mpr ((div_eq_one_iff_eq (hA_ne _ (by omega))).mp hr).symm)
  have hden0 : ∀ h0 : 0 < 2 * N,
      f ⟨0, h0⟩ - P.q ^ (2 * N + 1) * (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) *
        P.c ^ 4 * g ⟨0, h0⟩ ≠ 0 := by
    intro h0 heq
    have hqp : P.q ^ (2 * N + 1) * (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) = ((P.γ * P.δ) ^ 2)⁻¹ := by
      rw [P.q_pow_eq_eps_zpow, ← zpow_add₀ hε,
        show (1 - 2 * (N : ℤ)) + (2 * (N : ℤ) - 3) = -2 by ring, zpow_neg, zpow_ofNat]
    rw [hqp] at heq; exact hfg_ne ⟨0, hN⟩ (by
      have hm := congrArg ((P.γ * P.δ) ^ 2 * ·) heq; rw [mul_zero] at hm
      simpa [f, g] using (show (P.γ * P.δ) ^ 2 * f ⟨0, h0⟩ - P.c ^ 4 * g ⟨0, h0⟩ = 0 by
        rw [← hm]; field_simp))
  have hg1 : g1FEq N P.a P.b P.c P.q (P.γ * P.δ) f g := fun h0 ↦ by
    have hbc := auxA_bc hP hγδ hU hV (hCe N (by omega) le_rfl) hBo0
    have htel : A N - A 1 = ∑ k : Fin (N - 1), (A (k.1 + 2) - A (k.1 + 1)) := by
      have ht := tel_sum_fin (fun m ↦ A (m + 1)) (N - 1)
      rwa [show N - 1 + 1 = N by omega, zero_add, eq_comm] at ht
    have hA10 : A 1 - ((P.γ * P.δ) ^ (2 * (N : ℤ) - 1) / P.γ ^ (4 * (N : ℤ) - 2)) * A 0 =
        -(∑ k : Fin (N - 1), (A (k.1 + 2) - A (k.1 + 1))) +
          (U (2 * (N : ℤ) + 1) / (P.α (2 * (N : ℤ)) * P.γ ^ (4 * N) * U 0)) *
            (P.α (2 * (N : ℤ)) * P.β₀ * P.γ + U 0 / U (2 * (N : ℤ))) := by
      linear_combination hbc - htel
    have hlhs : (1 - f ⟨0, h0⟩ / (P.a ⟨1, by omega⟩ ^ (2 * N + 1) * P.c ^ 2)) *
        ((f ⟨0, h0⟩ - (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) * P.c ^ (6 - 4 * (N : ℤ)) * g ⟨0, h0⟩) /
          (f ⟨0, h0⟩ - P.q ^ (2 * N + 1) * (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) * P.c ^ 4 * g ⟨0, h0⟩)) =
        -(P.α 0 * U 0 / U 1) *
          (A 1 - ((P.γ * P.δ) ^ (2 * (N : ℤ) - 1) / P.γ ^ (4 * (N : ℤ) - 2)) * A 0) := by
      have hd0 := auxA_diff hP hγδ hU hV hCe hCo ⟨0, hN⟩
      have hr0 := auxA_rat hP hγδ hU hV ⟨0, hN⟩
      simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one, zero_add] at hd0 hr0
      have hA0_eq : A 0 = A 1 * (P.c ^ 4 * g ⟨0, h0⟩ / ((P.γ * P.δ) ^ 2 * f ⟨0, h0⟩)) := by
        have hr0' : A 0 / A 1 = P.c ^ 4 * g ⟨0, h0⟩ / ((P.γ * P.δ) ^ 2 * f ⟨0, h0⟩) := by
          simpa [f, g] using hr0
        rw [← hr0', mul_div_cancel₀ _ (hA_ne 1 hN)]
      have hqp : P.q ^ (2 * N + 1) * (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) = ((P.γ * P.δ) ^ 2)⁻¹ := by
        rw [P.q_pow_eq_eps_zpow, ← zpow_add₀ hε,
          show (1 - 2 * (N : ℤ)) + (2 * (N : ℤ) - 3) = -2 by ring, zpow_neg, zpow_ofNat]
      have hcp : ((P.γ * P.δ) ^ (2 * (N : ℤ) - 1) / P.γ ^ (4 * (N : ℤ) - 2)) *
          (P.c ^ 4 / (P.γ * P.δ) ^ 2) =
          (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) * P.c ^ (6 - 4 * (N : ℤ)) := by
        rw [P.c_eq, div_mul_div_comm,
          div_eq_iff (mul_ne_zero (zpow_ne_zero _ hγ) (pow_ne_zero _ hε))]
        have he1 : (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) * (P.γ * P.δ) ^ 2 =
            (P.γ * P.δ) ^ (2 * (N : ℤ) - 1) := by
          rw [← zpow_ofNat (P.γ * P.δ) 2, ← zpow_add₀ hε]; congr 1; ring
        have hg1' : P.γ ^ (6 - 4 * (N : ℤ)) * P.γ ^ (4 * (N : ℤ) - 2) = P.γ ^ 4 := by
          rw [← zpow_add₀ hγ, show (6 - 4 * (N : ℤ)) + (4 * (N : ℤ) - 2) = 4 by ring, zpow_ofNat]
        linear_combination -(P.γ ^ 4) * he1 -
          (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) * (P.γ * P.δ) ^ 2 * hg1'
      have hfrac : (f ⟨0, h0⟩ - (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) * P.c ^ (6 - 4 * (N : ℤ)) *
          g ⟨0, h0⟩) / (f ⟨0, h0⟩ - P.q ^ (2 * N + 1) * (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) *
          P.c ^ 4 * g ⟨0, h0⟩) =
          (A 1 - ((P.γ * P.δ) ^ (2 * (N : ℤ) - 1) / P.γ ^ (4 * (N : ℤ) - 2)) * A 0) /
            (A 1 - A 0) := by
        rw [hA0_eq, hqp, ← hcp]
        have := hReg.1 ⟨0, h0⟩; have := hA_ne 1 hN; have := hAdiff_ne ⟨0, hN⟩
        have hd0_ne := hden0 h0; rw [hqp] at hd0_ne; field_simp
      rw [hfrac]; change _ * (_ / (A 1 - A 0)) = _
      have hd0' : A 1 - A 0 = -(U 1 / (P.α 0 * U 0)) *
          (1 - f ⟨0, h0⟩ / (P.a ⟨1, by omega⟩ ^ (2 * N + 1) * P.c ^ 2)) := by
        simpa [f] using hd0
      rw [hd0']; have h1m : 1 - f ⟨0, h0⟩ / (P.a ⟨1, by omega⟩ ^ (2 * N + 1) * P.c ^ 2) ≠ 0 := by
        simpa [f] using h1m_ne ⟨0, hN⟩
      have := hα 0; have := hU 0 le_rfl (by omega); have := hU 1 (by omega) (by omega); field_simp
    have hsum_eq : ∑ k : Fin (N - 1), (P.α 0 * U 0 / U 1) * -(A (k.1 + 2) - A (k.1 + 1)) =
        ∑ k : Fin (N - 1),
          ((∏ i : Fin (k.1 + 1), f ⟨2 * i.1, by omega⟩) /
            ((∏ i : Fin (2 * (k.1 + 1)), P.a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)) *
              P.c ^ (4 * (k.1 + 1)) * ∏ i : Fin (k.1 + 1), f ⟨2 * i.1 + 1, by omega⟩)) *
            (1 - f ⟨2 * (k.1 + 1), by omega⟩ /
              (P.a ⟨2 * (k.1 + 1) + 1, by omega⟩ ^ (2 * N + 1) * P.c ^ 2)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hdk := auxA_diff hP hγδ hU hV hCe hCo ⟨k.1 + 1, by omega⟩; dsimp only at hdk
      change (P.α 0 * U 0 / U 1) * -(A (k.1 + 1 + 1) - A (k.1 + 1)) = _; rw [hdk]
      have hf_ev : (∏ i : Fin (k.1 + 1), f ⟨2 * i.1, by omega⟩) =
          U 0 / U (2 * ((k.1 + 1 : ℕ) : ℤ)) := by
        simpa [f] using prod_even_ratio hU (k.1 + 1) (by omega)
      have hf_od : (∏ i : Fin (k.1 + 1), f ⟨2 * i.1 + 1, by omega⟩) =
          U 1 / U (2 * ((k.1 + 1 : ℕ) : ℤ) + 1) :=
        (Finset.prod_congr rfl fun i _ ↦ by dsimp [f]; ring_nf).trans
          (prod_odd_ratio hU (k.1 + 1) (by omega))
      have hfk : seqRatio U (2 * ((k.1 + 1 : ℕ) : ℤ) + 1) = f ⟨2 * (k.1 + 1), by omega⟩ := by
        dsimp [f]
      rw [hfk, hf_ev, hf_od, P.c_eq, show (2 : ℤ) * ↑(k.1 + 1) = ((2 * (k.1 + 1) : ℕ) : ℤ) by
        push_cast; rfl, P.alpha_natCast_eq hP (2 * (k.1 + 1)) (by omega)]
      have := hα 0; have := hU 1 (by omega) (by omega)
      have := hU ((2 * (k.1 + 1) : ℕ)) (by omega) (by omega)
      have := hU (((2 * (k.1 + 1) : ℕ) : ℤ) + 1) (by omega) (by omega)
      have hp_a : (∏ i : Fin (2 * (k.1 + 1)), P.a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (ha _)
      have := pow_ne_zero (4 * (k.1 + 1)) hγ; field_simp
    have hbc_term : (P.α 0 * U 0 / U 1) *
        ((U (2 * (N : ℤ) + 1) / (P.α (2 * (N : ℤ)) * P.γ ^ (4 * N) * U 0)) *
          (P.α (2 * (N : ℤ)) * P.β₀ * P.γ + U 0 / U (2 * (N : ℤ)))) =
        (P.a 0 ^ (2 * N + 1) /
          (P.q ^ (2 * N + 1) * P.c ^ (4 * N) * ∏ i : Fin N, f ⟨2 * i.1 + 1, by omega⟩)) *
          (P.q ^ (2 * N) * P.b * P.c / (∏ i : Fin (2 * N), P.a i.castSucc ^ (2 * N - i.1)) +
            ∏ i : Fin N, f ⟨2 * i.1, by omega⟩) := by
      have hf_ev : (∏ i : Fin N, f ⟨2 * i.1, by omega⟩) = U 0 / U (2 * (N : ℤ)) := by
        simpa [f] using prod_even_ratio hU N le_rfl
      have hf_od : (∏ i : Fin N, f ⟨2 * i.1 + 1, by omega⟩) = U 1 / U (2 * (N : ℤ) + 1) :=
        (Finset.prod_congr rfl fun i _ ↦ by dsimp [f]; ring_nf).trans
          (prod_odd_ratio hU N le_rfl)
      have hα0_eq : P.α 0 = P.a 0 ^ (2 * N + 1) / P.q ^ (2 * N + 1) * P.α (2 * (N : ℤ)) := by
        have ha0 : P.α 0 / P.α (2 * (N : ℤ)) = P.a 0 ^ (2 * N + 1) / P.q ^ (2 * N + 1) := by
          rw [P.a0_pow hP, P.q_pow_eq_eps_zpow, mul_div_cancel_left₀ _ (zpow_ne_zero _ hε)]
        rw [← ha0, div_mul_cancel₀ _ (hα _)]
      rw [hf_ev, hf_od, P.c_eq, P.alpha_twoN_mul_beta0 hP, hα0_eq]
      have := hU 0 le_rfl (by omega); have := hU 1 (by omega) (by omega)
      have := hU (2 * (N : ℤ)) (by omega)
      have := hU (2 * (N : ℤ) + 1) (by omega) (by omega)
      have := hα (2 * (N : ℤ)); have := P.q_ne_zero hP; have := pow_ne_zero (4 * N) hγ
      have hp_a : (∏ i : Fin (2 * N), P.a i.castSucc ^ (2 * N - i.1)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (ha _)
      field_simp
    rw [hlhs, hA10, g1RhsSum, ← hsum_eq, ← hbc_term, ← Finset.mul_sum, ← Finset.sum_neg_distrib]
    ring
  refine ⟨⟨hg1, eqnsGF_gOdd hP hγδ hU hV hCe hCo hReg hfg_ne, eqnsGF_gEven hP hU hV hCe hCo hReg⟩,
    hden0, fun l₁ ↦ ?_⟩
  have h := hfg_ne ⟨l₁.1 + 1, by omega⟩; dsimp only at h
  have hf' : seqRatio U (2 * ((l₁.1 + 1 : ℕ) : ℤ) + 1) = f ⟨2 * l₁.1 + 2, by omega⟩ := by
    dsimp [f]; ring_nf
  have hg' : seqRatio V (2 * ((l₁.1 + 1 : ℕ) : ℤ) + 1) = g ⟨2 * l₁.1 + 2, by omega⟩ := by
    dsimp [g]; ring_nf
  rwa [hf', hg'] at h

/-- Every regular nonvanishing solution of `Lattice1DODE` satisfies the algebraic relations
`EqnsGF` between $(g_1, \dots, g_{2N})$ and $(f_1, \dots, f_{2N})$. -/
theorem lemma_g_f {N : ℕ} (hN : 1 ≤ N) {P : StaircaseParams K N} (hP : P.Nonzero)
    (hγδ : P.γ ≠ P.δ) {U V : ℤ → K} (hU : ∀ k : ℤ, U k ≠ 0) (hV : ∀ k : ℤ, V k ≠ 0)
    (hODE : Lattice1DODE N P.α P.β₀ P.γ P.δ U V)
    (hReg : GFRegular N P.a P.c (fun i ↦ seqRatio U (i.1 + 1))) :
    EqnsGF N P.a P.b P.c P.q (P.γ * P.δ)
      (fun i ↦ seqRatio U (i.1 + 1)) (fun i ↦ seqRatio V (i.1 + 1)) := by
  rw [lattice1DODE_def] at hODE
  exact (eqnsGF_of_finiteWindow hN hP hγδ (fun m _ _ ↦ hU m) (fun m _ _ ↦ hV m)
    (fun l _ _ ↦ (hODE l).2.2.2.2.1) (fun l _ _ ↦ (hODE l).2.2.2.2.2) (hODE 0).2.2.2.1 hReg).1

/-- Explicit rational formula solving `g1FEq` for $g_1$ in terms of $(f_1, \dots, f_{2N})$. -/
def solveG1 (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q ε : K) (f : Fin (2 * N) → K) : K :=
  if h0 : 0 < 2 * N then
    let L₁ := 1 - f ⟨0, h0⟩ / (a ⟨1, by omega⟩ ^ (2 * N + 1) * c ^ 2)
    let S := g1RhsSum N a b c q f
    (L₁ + S) * f ⟨0, h0⟩ /
      (L₁ * (ε ^ (2 * (N : ℤ) - 3) * c ^ (6 - 4 * (N : ℤ))) +
        S * (q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) * c ^ 4))
  else 0

/-- Sequential rational solver computing $g_{2k+1}$ ($0 \le k < N$) from $(f_1, \dots, f_{2N})$. -/
def solveGOdd (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q ε : K) (f : Fin (2 * N) → K) :
    ∀ k : ℕ, k < N → K
  | 0, _ => solveG1 N a b c q ε f
  | k + 1, hk =>
    let gp := solveGOdd N a b c q ε f k (by omega)
    let Un := (ε ^ 2 * f ⟨2 * k, by omega⟩ - c ^ 4 * gp) *
      (a ⟨2 * k + 3, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * k + 2, by omega⟩)
    let Df := f ⟨2 * k + 1, by omega⟩ *
      (a ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * k, by omega⟩)
    let Rr := ε ^ 2 * a ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1) *
      a ⟨2 * k + 3, by omega⟩ ^ (2 * N + 1)
    Rr * Df * ε ^ 2 * f ⟨2 * k + 2, by omega⟩ / (Un + Rr * Df * c ^ 4)

/-- Explicit rational solver computing $g_{2k+2}$ ($0 \le k < N$) from $(f_1, \dots, f_{2N})$. -/
def solveGEven (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q ε : K) (f : Fin (2 * N) → K)
    (k : ℕ) (hk : k < N) : K :=
  let go := solveGOdd N a b c q ε f k hk
  let De := (1 - a ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1) * c ^ 2 * f ⟨2 * k + 1, by omega⟩) *
    (a ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * k, by omega⟩)
  let M := ε ^ 2 * a ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) - c ^ 2 * go
  (c ^ 2 - ε ^ 2 * De / M) / (ε ^ 2 * a ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1))

/-- Combined rational solver tuple $(g_1, \dots, g_{2N})$ expressed in terms of
$(f_1, \dots, f_{2N})$. -/
def solveGTuple (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q ε : K) (f : Fin (2 * N) → K) :
    Fin (2 * N) → K :=
  fun i ↦ if Even i.1 then solveGOdd N a b c q ε f (i.1 / 2) (by omega)
    else solveGEven N a b c q ε f (i.1 / 2) (by omega)

/-- Uniqueness of solutions to `EqnsGF`: any regular solution tuple $g$ coincides with
`solveGTuple N a b c q ε f`. -/
theorem eqns_g_f_unique {N : ℕ} (hN : 1 ≤ N) {a : Fin (2 * N + 1) → K} {b c q ε : K}
    {f g : Fin (2 * N) → K} (hc : c ≠ 0) (hε : ε ≠ 0)
    (hqp : q ^ (2 * N + 1) = ε ^ (1 - 2 * (N : ℤ))) (ha : ∀ i, a i ≠ 0)
    (hαβ : ε ^ (2 * (N : ℤ) - 3) * c ^ (6 - 4 * (N : ℤ)) ≠
      q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) * c ^ 4)
    (hReg : GFRegular N a c f) (hDen : GFDenomNonzero N c q ε f g)
    (hGF : EqnsGF N a b c q ε f g) :
    g = solveGTuple N a b c q ε f := by
  have h0 : 0 < 2 * N := by omega
  have hg_odd : ∀ k : ℕ, (hk : k < N) → g ⟨2 * k, by omega⟩ = solveGOdd N a b c q ε f k hk := by
    intro k hk; induction k with
    | zero =>
      dsimp only [solveGOdd, solveG1]; simp only [h0, ↓reduceDIte]
      set L₁ := 1 - f ⟨0, h0⟩ / (a ⟨1, by omega⟩ ^ (2 * N + 1) * c ^ 2)
      set S := g1RhsSum N a b c q f
      set α₁ := ε ^ (2 * (N : ℤ) - 3) * c ^ (6 - 4 * (N : ℤ))
      set β₁ := q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) * c ^ 4
      have h1 := hGF.1 h0
      change L₁ * ((f ⟨0, h0⟩ - α₁ * g ⟨0, h0⟩) / (f ⟨0, h0⟩ - β₁ * g ⟨0, h0⟩)) + S = 0 at h1
      have hlin : (L₁ * α₁ + S * β₁) * g ⟨0, h0⟩ = (L₁ + S) * f ⟨0, h0⟩ := by
        rw [← mul_div_assoc, add_eq_zero_iff_eq_neg, div_eq_iff (hDen.1 h0)] at h1
        linear_combination -h1
      have hL_ne : L₁ ≠ 0 := by
        dsimp only [L₁]
        rw [one_sub_div (mul_ne_zero (pow_ne_zero _ (ha _)) (pow_ne_zero _ hc))]
        exact div_ne_zero (hReg.2 ⟨0, hN⟩).1
          (mul_ne_zero (pow_ne_zero _ (ha _)) (pow_ne_zero _ hc))
      have hcoef_ne : L₁ * α₁ + S * β₁ ≠ 0 := fun hc0 ↦ by
        have hid : (L₁ * α₁ + S * β₁) * (f ⟨0, h0⟩ - β₁ * g ⟨0, h0⟩) =
            L₁ * (α₁ - β₁) * f ⟨0, h0⟩ := by linear_combination -β₁ * hlin
        rw [hc0, zero_mul] at hid
        exact mul_ne_zero (mul_ne_zero hL_ne (sub_ne_zero.mpr hαβ)) (hReg.1 ⟨0, h0⟩) hid.symm
      exact eq_div_of_mul_eq hcoef_ne (by rw [mul_comm]; exact hlin)
    | succ k ih =>
      dsimp only [solveGOdd]; rw [← ih (by omega)]
      have hod := hGF.2.1 ⟨k, by omega⟩; dsimp only [gOddFEq] at hod
      set gp := g ⟨2 * k, by omega⟩; set gn := g ⟨2 * k + 2, by omega⟩
      set Un := (ε ^ 2 * f ⟨2 * k, by omega⟩ - c ^ 4 * gp) *
        (a ⟨2 * k + 3, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * k + 2, by omega⟩)
      set Df := f ⟨2 * k + 1, by omega⟩ *
        (a ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * k, by omega⟩)
      set Rr := ε ^ 2 * a ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1) *
        a ⟨2 * k + 3, by omega⟩ ^ (2 * N + 1)
      have hDf_ne : Df ≠ 0 := mul_ne_zero (hReg.1 _) (hReg.2 ⟨k, by omega⟩).1
      have hdn_ne : ε ^ 2 * f ⟨2 * k + 2, by omega⟩ - c ^ 4 * gn ≠ 0 := hDen.2 ⟨k, by omega⟩
      have hdp_ne : ε ^ 2 * f ⟨2 * k, by omega⟩ - c ^ 4 * gp ≠ 0 := by
        by_cases hk0 : k = 0
        · subst hk0; intro h00; apply hDen.1 h0
          rw [show q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) = (ε ^ 2)⁻¹ by
            rw [hqp, ← zpow_add₀ hε, show (1 - 2 * (N : ℤ)) + (2 * (N : ℤ) - 3) = -2 by ring,
              zpow_neg, zpow_ofNat]]
          field_simp; linear_combination h00
        · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          dsimp only [gp]; simpa [Nat.mul_add] using hDen.2 ⟨m, by omega⟩
      have hUn_ne : Un ≠ 0 := mul_ne_zero hdp_ne (hReg.2 ⟨k + 1, hk⟩).1
      have hod' : gn * Un / (Df * (ε ^ 2 * f ⟨2 * k + 2, by omega⟩ - c ^ 4 * gn)) = Rr := by
        rw [← hod]; exact congrArg₂ (· / ·) (by dsimp [Un]; ring) (by dsimp [Df]; ring)
      rw [div_eq_iff (mul_ne_zero hDf_ne hdn_ne)] at hod'
      have hcoef_ne : Un + Rr * Df * c ^ 4 ≠ 0 := fun hc0 ↦ by
        have hid : (Un + Rr * Df * c ^ 4) * (ε ^ 2 * f ⟨2 * k + 2, by omega⟩ - c ^ 4 * gn) =
            Un * ε ^ 2 * f ⟨2 * k + 2, by omega⟩ := by linear_combination -c ^ 4 * hod'
        rw [hc0, zero_mul] at hid
        exact mul_ne_zero (mul_ne_zero hUn_ne (pow_ne_zero 2 hε)) (hReg.1 _) hid.symm
      exact eq_div_of_mul_eq hcoef_ne (by linear_combination hod')
  have hg_even : ∀ k : ℕ, (hk : k < N) →
      g ⟨2 * k + 1, by omega⟩ = solveGEven N a b c q ε f k hk := fun k hk ↦ by
    dsimp only [solveGEven]; rw [← hg_odd k hk]
    have hev := hGF.2.2 ⟨k, hk⟩; dsimp only [gEvenFEq] at hev
    set De := (1 - a ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1) * c ^ 2 * f ⟨2 * k + 1, by omega⟩) *
      (a ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * k, by omega⟩)
    set M := ε ^ 2 * a ⟨2 * k + 1, by omega⟩ ^ (2 * N + 1) - c ^ 2 * g ⟨2 * k, by omega⟩
    have hDe_ne : De ≠ 0 := mul_ne_zero (hReg.2 ⟨k, hk⟩).2 (hReg.2 ⟨k, hk⟩).1
    change (c ^ 2 - ε ^ 2 * a ⟨2 * k + 2, by omega⟩ ^ (2 * N + 1) * g ⟨2 * k + 1, by omega⟩) *
      M / De = ε ^ 2 at hev
    rw [div_eq_iff hDe_ne] at hev
    have hM_ne : M ≠ 0 := fun hM0 ↦ by
      rw [hM0, mul_zero] at hev; exact mul_ne_zero (pow_ne_zero 2 hε) hDe_ne hev.symm
    apply eq_div_of_mul_eq (mul_ne_zero (pow_ne_zero 2 hε) (pow_ne_zero _ (ha _)))
    apply (mul_left_inj' hM_ne).mp
    rw [sub_mul, div_mul_cancel₀ _ hM_ne]; linear_combination -hev
  ext i; dsimp only [solveGTuple]
  by_cases hi : Even i.1
  · simp only [hi, ↓reduceIte]
    exact (congrArg g (Fin.ext (by obtain ⟨k, hk⟩ := hi; omega : i.1 = 2 * (i.1 / 2)))).trans
      (hg_odd (i.1 / 2) (by omega))
  · simp only [hi, ↓reduceIte]
    exact (congrArg g (Fin.ext (by
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hi; omega : i.1 = 2 * (i.1 / 2) + 1))).trans
      (hg_even (i.1 / 2) (by omega))


theorem g1RhsSum_def (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q : K) (f : Fin (2 * N) → K) :
    g1RhsSum N a b c q f =
      (∑ k : Fin (N - 1),
        ((∏ i : Fin (k.1 + 1), f ⟨2 * i.1, by omega⟩) /
          ((∏ i : Fin (2 * (k.1 + 1)), a ⟨i.1 + 1, by omega⟩ ^ (2 * N + 1)) *
            c ^ (4 * (k.1 + 1)) * ∏ i : Fin (k.1 + 1), f ⟨2 * i.1 + 1, by omega⟩)) *
          (1 - f ⟨2 * (k.1 + 1), by omega⟩ /
            (a ⟨2 * (k.1 + 1) + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2))) +
      (a 0 ^ (2 * N + 1) /
        (q ^ (2 * N + 1) * c ^ (4 * N) * ∏ i : Fin N, f ⟨2 * i.1 + 1, by omega⟩)) *
        (q ^ (2 * N) * b * c / (∏ i : Fin (2 * N), a i.castSucc ^ (2 * N - i.1)) +
          ∏ i : Fin N, f ⟨2 * i.1, by omega⟩) := by rfl

theorem g1FEq_def (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q ε : K) (f g : Fin (2 * N) → K) :
    g1FEq N a b c q ε f g ↔
      ∀ h0 : 0 < 2 * N,
        (1 - f ⟨0, h0⟩ / (a ⟨1, by omega⟩ ^ (2 * N + 1) * c ^ 2)) *
          ((f ⟨0, h0⟩ - ε ^ (2 * (N : ℤ) - 3) * c ^ (6 - 4 * (N : ℤ)) * g ⟨0, h0⟩) /
            (f ⟨0, h0⟩ - q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) * c ^ 4 * g ⟨0, h0⟩)) +
          g1RhsSum N a b c q f = 0 := by rfl

theorem gOddFEq_def (N : ℕ) (a : Fin (2 * N + 1) → K) (c ε : K) (f g : Fin (2 * N) → K)
    (l₁ : Fin (N - 1)) :
    gOddFEq N a c ε f g l₁ ↔
      g ⟨2 * l₁.1 + 2, by omega⟩ *
          (ε ^ 2 * f ⟨2 * l₁.1, by omega⟩ - c ^ 4 * g ⟨2 * l₁.1, by omega⟩) *
          (a ⟨2 * l₁.1 + 3, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * l₁.1 + 2, by omega⟩) /
        (f ⟨2 * l₁.1 + 1, by omega⟩ *
          (ε ^ 2 * f ⟨2 * l₁.1 + 2, by omega⟩ - c ^ 4 * g ⟨2 * l₁.1 + 2, by omega⟩) *
          (a ⟨2 * l₁.1 + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * l₁.1, by omega⟩)) =
        ε ^ 2 * a ⟨2 * l₁.1 + 2, by omega⟩ ^ (2 * N + 1) *
          a ⟨2 * l₁.1 + 3, by omega⟩ ^ (2 * N + 1) := by rfl

theorem gEvenFEq_def (N : ℕ) (a : Fin (2 * N + 1) → K) (c ε : K) (f g : Fin (2 * N) → K)
    (l₂ : Fin N) :
    gEvenFEq N a c ε f g l₂ ↔
      (c ^ 2 - ε ^ 2 * a ⟨2 * l₂.1 + 2, by omega⟩ ^ (2 * N + 1) * g ⟨2 * l₂.1 + 1, by omega⟩) *
          (ε ^ 2 * a ⟨2 * l₂.1 + 1, by omega⟩ ^ (2 * N + 1) - c ^ 2 * g ⟨2 * l₂.1, by omega⟩) /
        ((1 - a ⟨2 * l₂.1 + 2, by omega⟩ ^ (2 * N + 1) * c ^ 2 * f ⟨2 * l₂.1 + 1, by omega⟩) *
          (a ⟨2 * l₂.1 + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * l₂.1, by omega⟩)) = ε ^ 2 :=
  Iff.rfl

theorem eqnsGF_def (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q ε : K) (f g : Fin (2 * N) → K) :
    EqnsGF N a b c q ε f g ↔
      g1FEq N a b c q ε f g ∧ (∀ l₁ : Fin (N - 1), gOddFEq N a c ε f g l₁) ∧
        ∀ l₂ : Fin N, gEvenFEq N a c ε f g l₂ := by rfl

theorem gfRegular_def (N : ℕ) (a : Fin (2 * N + 1) → K) (c : K) (f : Fin (2 * N) → K) :
    GFRegular N a c f ↔
      (∀ i : Fin (2 * N), f i ≠ 0) ∧
        ∀ k : Fin N, a ⟨2 * k.1 + 1, by omega⟩ ^ (2 * N + 1) * c ^ 2 - f ⟨2 * k.1, by omega⟩ ≠ 0 ∧
          1 - a ⟨2 * k.1 + 2, by omega⟩ ^ (2 * N + 1) * c ^ 2 * f ⟨2 * k.1 + 1, by omega⟩ ≠ 0 :=
  Iff.rfl

theorem gfDenomNonzero_def (N : ℕ) (c q ε : K) (f g : Fin (2 * N) → K) :
    GFDenomNonzero N c q ε f g ↔
      (∀ h0 : 0 < 2 * N,
        f ⟨0, h0⟩ - q ^ (2 * N + 1) * ε ^ (2 * (N : ℤ) - 3) * c ^ 4 * g ⟨0, h0⟩ ≠ 0) ∧
      ∀ l₁ : Fin (N - 1),
        ε ^ 2 * f ⟨2 * l₁.1 + 2, by omega⟩ - c ^ 4 * g ⟨2 * l₁.1 + 2, by omega⟩ ≠ 0 := by rfl

theorem solveGTuple_even (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q ε : K) (f : Fin (2 * N) → K)
    {i : Fin (2 * N)} (hi : Even i.1) :
    solveGTuple N a b c q ε f i = solveGOdd N a b c q ε f (i.1 / 2) (by omega) := by
  simp [solveGTuple, hi]

theorem solveGTuple_odd (N : ℕ) (a : Fin (2 * N + 1) → K) (b c q ε : K) (f : Fin (2 * N) → K)
    {i : Fin (2 * N)} (hi : ¬ Even i.1) :
    solveGTuple N a b c q ε f i = solveGEven N a b c q ε f (i.1 / 2) (by omega) := by
  simp [solveGTuple, hi]

end EqnsGF

section RatFuncSubfield

/-- Subfield generated over `K` by the parameters `{a_1, ..., a_{2N}, b, c, t}` and initial ratio
values `{f_1, ..., f_{2N}}`. -/
def ratFuncSubfield (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L] {N : ℕ}
    (P : StaircaseParams L N) (f : Fin (2 * N) → L) : Subfield L :=
  Subfield.closure (Set.range (algebraMap K L) ∪
    Set.range (fun i : Fin (2 * N) ↦ P.a i.succ) ∪ {P.b, P.c, P.t} ∪ Set.range f)

private theorem a_mem_ratFuncSubfield (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    {N : ℕ} {P : StaircaseParams L N} (hP : P.Nonzero) (f : Fin (2 * N) → L)
    (i : Fin (2 * N + 1)) : P.a i ∈ ratFuncSubfield K P f := by
  have ht : P.t ∈ ratFuncSubfield K P f := Subfield.subset_closure (by simp)
  have hsucc : ∀ j : Fin (2 * N), P.a j.succ ∈ ratFuncSubfield K P f := fun j ↦
    Subfield.subset_closure (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  refine Fin.cases ?_ hsucc i
  have hp_ne : (∏ j : Fin (2 * N), P.a j.succ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ ((StaircaseParams.nonzero_def P).mp hP).2.2.2.2 j.succ
  rw [eq_div_of_mul_eq hp_ne (by rw [← Fin.prod_univ_succ, P.prod_a] : P.a 0 * _ = P.q)]
  exact div_mem (P.q_eq ▸ zpow_mem ht _) (prod_mem fun j _ ↦ hsucc j)

private theorem seq_mem_of_redFOdeEq {L : Type*} [Field L] {S : Subfield L} {N : ℕ} (_hN : 1 ≤ N)
    {aExt : ℤ → L} {b c q : L} {h : ℤ → L} (ha : ∀ k, aExt k ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hq : q ∈ S) (hh_ne : ∀ k, h k ≠ 0) (hinit : ∀ i : Fin (2 * N), h (i.1 + 1) ∈ S)
    (heq : ∀ l, redFOdeEq N aExt b c q h l) : ∀ l : ℤ, h l ∈ S := by
  have hgam : ∀ l, gammaSeq c l ∈ S := fun l ↦ by
    by_cases hl : Even l <;> [rw [gammaSeq_even hl]; rw [gammaSeq_odd hl]]
    exacts [hc, inv_mem hc]
  have hrhs : ∀ s : ℤ, -(q ^ (s + 2 * (N : ℤ)) * aExt s * b * gammaSeq c s ^ 3 /
      ∏ j ∈ Finset.Icc 1 (2 * N - 1), aExt (s + (j : ℤ)) ^ (2 * N - j)) ∈ S := fun s ↦
    neg_mem (div_mem (mul_mem (mul_mem (mul_mem (zpow_mem hq _) (ha _)) hb) (pow_mem (hgam _) _))
      (prod_mem fun _ _ ↦ pow_mem (ha _) _))
  have hfwd : ∀ m k : ℕ, 1 ≤ k → k ≤ m + 2 * N → h k ∈ S := fun m ↦ by
    induction m with
    | zero =>
      intro k hk1 hkm
      exact (show (((k - 1 : ℕ) : ℤ) + 1) = (k : ℤ) by omega) ▸ hinit ⟨k - 1, by omega⟩
    | succ m ih =>
      intro k hk1 hkm
      by_cases hlt : k ≤ m + 2 * N
      · exact ih k hk1 hlt
      · obtain rfl : k = m + 2 * N + 1 := by omega
        have hr := (redFOdeEq_def N aExt b c q h m).mp (heq m)
        have hd : h ((m : ℤ) + 1) * (∏ j ∈ Finset.Icc 1 (N - 1), h ((m : ℤ) + 2 * j + 1)) ≠ 0 :=
          mul_ne_zero (hh_ne _) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hh_ne _)
        have hsol : h ((m : ℤ) + 2 * (N : ℤ) + 1) =
            (-(q ^ ((m : ℤ) + 2 * (N : ℤ)) * aExt m * b * gammaSeq c m ^ 3 /
              ∏ j ∈ Finset.Icc 1 (2 * N - 1), aExt ((m : ℤ) + (j : ℤ)) ^ (2 * N - j)) -
              gammaSeq c m ^ 4 * ∏ j ∈ Finset.Icc 1 N, h ((m : ℤ) + 2 * (j : ℤ))) /
            (h ((m : ℤ) + 1) * ∏ j ∈ Finset.Icc 1 (N - 1), h ((m : ℤ) + 2 * (j : ℤ) + 1)) :=
          eq_div_of_mul_eq hd (by linear_combination hr)
        rw [show ((m + 2 * N + 1 : ℕ) : ℤ) = (m : ℤ) + 2 * (N : ℤ) + 1 by push_cast; ring, hsol]
        refine div_mem (sub_mem (hrhs m) (mul_mem (pow_mem (hgam _) _) (prod_mem fun j hj ↦ ?_)))
          (mul_mem (by simpa [Nat.cast_add] using ih (m + 1) (by omega) (by omega))
            (prod_mem fun j hj ↦ ?_))
        · rw [Finset.mem_Icc] at hj
          simpa [Nat.cast_add, Nat.cast_mul] using ih (m + 2 * j) (by omega) (by omega)
        · rw [Finset.mem_Icc] at hj
          simpa [Nat.cast_add, Nat.cast_mul] using ih (m + 2 * j + 1) (by omega) (by omega)
  have hbwd : ∀ m : ℕ, ∀ l : ℤ, -(m : ℤ) < l → h l ∈ S := fun m ↦ by
    induction m with
    | zero =>
      intro l hl
      have H := hfwd l.toNat l.toNat (by omega) (by omega)
      rwa [Int.toNat_of_nonneg (by omega)] at H
    | succ m ih =>
      intro l hl
      by_cases hgt : -(m : ℤ) < l
      · exact ih l hgt
      · obtain rfl : l = -(m : ℤ) := by omega
        set s : ℤ := -(m : ℤ) - 1
        have hr := (redFOdeEq_def N aExt b c q h s).mp (heq s)
        rw [show s + 1 = -(m : ℤ) by dsimp [s]; ring] at hr
        have hd : h (s + 2 * (N : ℤ) + 1) * (∏ j ∈ Finset.Icc 1 (N - 1), h (s + 2 * j + 1)) ≠ 0 :=
          mul_ne_zero (hh_ne _) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hh_ne _)
        have hsol : h (-(m : ℤ)) =
            (-(q ^ (s + 2 * (N : ℤ)) * aExt s * b * gammaSeq c s ^ 3 /
              ∏ j ∈ Finset.Icc 1 (2 * N - 1), aExt (s + (j : ℤ)) ^ (2 * N - j)) -
              gammaSeq c s ^ 4 * ∏ j ∈ Finset.Icc 1 N, h (s + 2 * (j : ℤ))) /
            (h (s + 2 * (N : ℤ) + 1) * ∏ j ∈ Finset.Icc 1 (N - 1), h (s + 2 * (j : ℤ) + 1)) :=
          eq_div_of_mul_eq hd (by linear_combination hr)
        rw [hsol]
        refine div_mem (sub_mem (hrhs s) (mul_mem (pow_mem (hgam _) _) (prod_mem fun j hj ↦ ?_)))
          (mul_mem (ih _ (by dsimp [s]; omega)) (prod_mem fun j hj ↦ ?_)) <;>
          (rw [Finset.mem_Icc] at hj; exact ih _ (by dsimp [s]; omega))
  exact fun l ↦ hbwd ((-l).toNat + 1) l (by omega)

private theorem aExt_mem_ratFuncSubfield (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    {N : ℕ} {P : StaircaseParams L N} (hP : P.Nonzero) (f : Fin (2 * N) → L) (k : ℤ) :
    P.aExt k ∈ ratFuncSubfield K P f := by
  have hmul : ∀ r q : ℤ, P.aExt (r + (2 * (N : ℤ) + 1) * q) = P.aExt r := fun r q ↦ by
    induction q using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show r + (2 * (N : ℤ) + 1) * (m + 1) =
        (r + (2 * (N : ℤ) + 1) * m) + (2 * (N : ℤ) + 1) by ring, P.aExt_add_period, ih]
    | pred m ih =>
      rw [show r + (2 * (N : ℤ) + 1) * (-(m : ℤ) - 1) =
        (r + (2 * (N : ℤ) + 1) * (-m)) - (2 * (N : ℤ) + 1) by ring, P.aExt_sub_period, ih]
  set M : ℤ := 2 * (N : ℤ) + 1
  have hM : 0 < M := by omega
  have hr_lt : (k % M).toNat < 2 * N + 1 := by
    have := Int.emod_nonneg k (ne_of_gt hM); have := Int.emod_lt_of_pos k hM; omega
  have hk : k = ((k % M).toNat : ℤ) + M * (k / M) := by
    have := Int.toNat_of_nonneg (Int.emod_nonneg k (ne_of_gt hM))
    linarith [Int.emod_add_mul_ediv k M]
  rw [hk, hmul, P.aExt_natCast hr_lt]
  exact a_mem_ratFuncSubfield K hP f ⟨(k % M).toNat, hr_lt⟩

/-- For every $l \in \mathbb{Z}$, $f(l)$ belongs to the rational function subfield generated over
`K` by `{a_1, ..., a_{2N}, b, c, t}` and `{f_1, ..., f_{2N}}`. -/
theorem f_mem_ratFuncSubfield (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    {N : ℕ} (hN : 1 ≤ N) {P : StaircaseParams L N} (hP : P.Nonzero) {fSeq : ℤ → L}
    (hf_ne : ∀ l, fSeq l ≠ 0) (hF : ∀ l, redFOdeEq N P.aExt P.b P.c P.q fSeq l) :
    ∀ l : ℤ, fSeq l ∈ ratFuncSubfield K P (fun i ↦ fSeq (i.1 + 1)) := by
  set f : Fin (2 * N) → L := fun i ↦ fSeq (i.1 + 1)
  have ht : P.t ∈ ratFuncSubfield K P f := Subfield.subset_closure (by simp)
  have hb : P.b ∈ ratFuncSubfield K P f := Subfield.subset_closure (by simp)
  have hc : P.c ∈ ratFuncSubfield K P f := Subfield.subset_closure (by simp)
  have hq : P.q ∈ ratFuncSubfield K P f := P.q_eq ▸ zpow_mem ht _
  exact seq_mem_of_redFOdeEq hN (aExt_mem_ratFuncSubfield K hP f) hb hc hq hf_ne
    (fun i ↦ Subfield.subset_closure (Or.inr ⟨i, rfl⟩)) hF

/-- Every entry of `solveGTuple` belongs to `ratFuncSubfield K P f`. -/
theorem solveGTuple_mem_ratFuncSubfield (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    {N : ℕ} {P : StaircaseParams L N} (hP : P.Nonzero) (f : Fin (2 * N) → L) (i : Fin (2 * N)) :
    solveGTuple N P.a P.b P.c P.q (P.γ * P.δ) f i ∈ ratFuncSubfield K P f := by
  set S := ratFuncSubfield K P f
  have ha : ∀ j, P.a j ∈ S := a_mem_ratFuncSubfield K hP f
  have hb : P.b ∈ S := Subfield.subset_closure (by simp)
  have hc : P.c ∈ S := Subfield.subset_closure (by simp)
  have ht : P.t ∈ S := Subfield.subset_closure (by simp)
  have hq : P.q ∈ S := P.q_eq ▸ zpow_mem ht _
  have hε : P.γ * P.δ ∈ S := P.eps_eq ▸ zpow_mem ht _
  have hf : ∀ j, f j ∈ S := fun j ↦ Subfield.subset_closure (Or.inr ⟨j, rfl⟩)
  have hSsum : g1RhsSum N P.a P.b P.c P.q f ∈ S := add_mem
    (sum_mem fun k _ ↦ mul_mem (div_mem (prod_mem fun _ _ ↦ hf _)
      (mul_mem (mul_mem (prod_mem fun _ _ ↦ pow_mem (ha _) _) (pow_mem hc _))
        (prod_mem fun _ _ ↦ hf _)))
      (sub_mem S.one_mem (div_mem (hf _) (mul_mem (pow_mem (ha _) _) (pow_mem hc _)))))
    (mul_mem (div_mem (pow_mem (ha _) _)
      (mul_mem (mul_mem (pow_mem hq _) (pow_mem hc _)) (prod_mem fun _ _ ↦ hf _)))
      (add_mem (div_mem (mul_mem (mul_mem (pow_mem hq _) hb) hc)
        (prod_mem fun _ _ ↦ pow_mem (ha _) _)) (prod_mem fun _ _ ↦ hf _)))
  have hg1 : solveG1 N P.a P.b P.c P.q (P.γ * P.δ) f ∈ S := by
    dsimp only [solveG1]; split_ifs with h0
    · exact div_mem (mul_mem (add_mem (sub_mem S.one_mem
        (div_mem (hf _) (mul_mem (pow_mem (ha _) _) (pow_mem hc _)))) hSsum) (hf _))
        (add_mem (mul_mem (sub_mem S.one_mem
          (div_mem (hf _) (mul_mem (pow_mem (ha _) _) (pow_mem hc _))))
          (mul_mem (zpow_mem hε _) (zpow_mem hc _)))
          (mul_mem hSsum (mul_mem (mul_mem (pow_mem hq _) (zpow_mem hε _)) (pow_mem hc _))))
    · exact zero_mem S
  have hodd : ∀ k hk, solveGOdd N P.a P.b P.c P.q (P.γ * P.δ) f k hk ∈ S := fun k hk ↦ by
    induction k with
    | zero => exact hg1
    | succ k ih =>
      dsimp only [solveGOdd]
      exact div_mem (mul_mem (mul_mem (mul_mem
        (mul_mem (mul_mem (pow_mem hε _) (pow_mem (ha _) _)) (pow_mem (ha _) _))
        (mul_mem (hf _) (sub_mem (mul_mem (pow_mem (ha _) _) (pow_mem hc _)) (hf _))))
        (pow_mem hε _)) (hf _))
        (add_mem (mul_mem (sub_mem (mul_mem (pow_mem hε _) (hf _))
          (mul_mem (pow_mem hc _) (ih (by omega))))
          (sub_mem (mul_mem (pow_mem (ha _) _) (pow_mem hc _)) (hf _)))
          (mul_mem (mul_mem (mul_mem (mul_mem (pow_mem hε _) (pow_mem (ha _) _))
            (pow_mem (ha _) _))
            (mul_mem (hf _) (sub_mem (mul_mem (pow_mem (ha _) _) (pow_mem hc _)) (hf _))))
            (pow_mem hc _)))
  dsimp only [solveGTuple]; split_ifs with hi
  · exact hodd _ _
  · dsimp only [solveGEven]
    exact div_mem (sub_mem (pow_mem hc _) (div_mem (mul_mem (pow_mem hε _)
      (mul_mem (sub_mem S.one_mem (mul_mem (mul_mem (pow_mem (ha _) _) (pow_mem hc _)) (hf _)))
        (sub_mem (mul_mem (pow_mem (ha _) _) (pow_mem hc _)) (hf _))))
      (sub_mem (mul_mem (pow_mem hε _) (pow_mem (ha _) _)) (mul_mem (pow_mem hc _) (hodd _ _)))))
      (mul_mem (pow_mem hε _) (pow_mem (ha _) _))

/-- For every $l \in \mathbb{Z}$, $g(l)$ belongs to the rational function subfield generated over
`K` by `{a_1, ..., a_{2N}, b, c, t}` and `{f_1, ..., f_{2N}}`. -/
theorem g_mem_ratFuncSubfield (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K L]
    {N : ℕ} (hN : 1 ≤ N) {P : StaircaseParams L N} (hP : P.Nonzero) (hγδ : P.γ ≠ P.δ)
    (hαβ : (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) * P.c ^ (6 - 4 * (N : ℤ)) ≠
      P.q ^ (2 * N + 1) * (P.γ * P.δ) ^ (2 * (N : ℤ) - 3) * P.c ^ 4)
    {U V : ℤ → L} (hU : ∀ k, U k ≠ 0) (hV : ∀ k, V k ≠ 0)
    (hODE : Lattice1DODE N P.α P.β₀ P.γ P.δ U V)
    (hReg : GFRegular N P.a P.c (fun i ↦ seqRatio U (i.1 + 1))) :
    ∀ l : ℤ, seqRatio V l ∈ ratFuncSubfield K P (fun i ↦ seqRatio U (i.1 + 1)) := by
  set f : Fin (2 * N) → L := fun i ↦ seqRatio U (i.1 + 1)
  set S := ratFuncSubfield K P f
  have hGF := eqnsGF_of_finiteWindow hN hP hγδ (fun m _ _ ↦ hU m) (fun m _ _ ↦ hV m)
    (fun l _ _ ↦ ((lattice1DODE_def _ _ _ _ _ _ _).mp hODE l).2.2.2.2.1)
    (fun l _ _ ↦ ((lattice1DODE_def _ _ _ _ _ _ _).mp hODE l).2.2.2.2.2)
    ((lattice1DODE_def _ _ _ _ _ _ _).mp hODE 0).2.2.2.1 hReg
  rcases (StaircaseParams.nonzero_def P).mp hP with ⟨_, hγ, hδ, _, ha⟩
  have hg_eq := eqns_g_f_unique hN (P.c_eq ▸ hγ) (mul_ne_zero hγ hδ) P.q_pow_eq_eps_zpow ha
    hαβ hReg hGF.2 hGF.1
  have ht : P.t ∈ S := Subfield.subset_closure (by simp)
  have hb : P.b ∈ S := Subfield.subset_closure (by simp)
  have hc : P.c ∈ S := Subfield.subset_closure (by simp)
  have hq : P.q ∈ S := P.q_eq ▸ zpow_mem ht _
  have hg_ode : ∀ l, redFOdeEq N P.aExt P.b ((P.γ * P.δ) / P.c) P.q (seqRatio V) l := fun l ↦ by
    have hr := (lemma_f_l_g_l hN hP hU hV hODE l).2
    rwa [redFOdeEq_def, gammaSeq_div_eq_deltaSeq, ← redGOdeEq_def]
  exact seq_mem_of_redFOdeEq hN (aExt_mem_ratFuncSubfield K hP f) hb
    (div_mem (P.eps_eq ▸ zpow_mem ht _) hc) hq (fun _ ↦ div_ne_zero (hV _) (hV _))
    (fun i ↦ by rw [congrFun hg_eq i]; exact solveGTuple_mem_ratFuncSubfield K hP f i) hg_ode

end RatFuncSubfield

end Papers.arxiv_2312_16431
