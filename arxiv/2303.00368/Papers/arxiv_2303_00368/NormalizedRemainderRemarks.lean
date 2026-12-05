module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2303_00368.NormalizedRemainder

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Resultant, Normal-Form, and Unnested Product Forms of `R(f)`

This module formalizes Remark `\label{rem:R(f)}` (items 1, 2, and 4) and the accompanying nested
radical counterexample (`main.tex`, Section 3) under standard Lean
axioms; item 3 (algebra norm and field norm power) is formalized in
`Papers.«arxiv-2303.00368».NormalizedRemainderNorm`:

1. **Nested resultants** (Remark `\label{rem:R(f)}`, item 1):
   `remStep_conjProd_eq_resultant` and `resultant_isolateDeltaEquiv_eq_remStep_conjProd`.
2. **Normal-form invariance** (Remark `\label{rem:R(f)}`, item 2):
   `normRemNFStage`, `normRemNF`, and `normRemNF_eq_normRem`.
3. **Unnested product formula** (Remark `\label{rem:R(f)}`, item 4):
   `multiConj` and `liftTPoly_normRem_eq_normalForm_prod_of_unnested`.
4. **Nested counterexample** (Example following Remark `\label{rem:R(f)}`):
   `nestedProdTower`, `nestedProdF`, `nestedProd_normalForm_fullProd`, `nestedProd_normRem`,
   and `nestedProd_normRem_ne_normalForm_fullProd`.
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial

public section

namespace RadicalTower

/-! ### 1. Resultant characterization (`\label{rem:R(f)}`, item 1) -/

section Resultant

/-- Conjugates `rootOfUnity e ^ r * α` are pairwise distinct for `α ≠ 0` and `0 < e`. -/
theorem rootOfUnity_pow_mul_injective {e : ℕ} (he : 0 < e) {α : ℂ} (hα0 : α ≠ 0) :
    Function.Injective fun r : Fin e ↦ rootOfUnity e ^ r.1 * α := by
  intro r₁ r₂ heq
  have hpow : rootOfUnity e ^ r₁.1 = rootOfUnity e ^ r₂.1 := mul_right_cancel₀ hα0 heq
  wlog hle : r₁.1 ≤ r₂.1 generalizing r₁ r₂
  · exact (this heq.symm hpow.symm (le_of_not_ge hle)).symm
  have hdiff : rootOfUnity e ^ (r₂.1 - r₁.1) = 1 :=
    mul_left_cancel₀ (pow_ne_zero _ (rootOfUnity_ne_zero e))
      (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hpow])
  have hzero := Nat.eq_zero_of_dvd_of_lt ((rootOfUnity_pow_eq_one_iff he _).mp hdiff) (by omega)
  exact Fin.ext (by omega)

private lemma isCoprime_X_sub_C_complex {x y : ℂ} (hne : x ≠ y) :
    IsCoprime (Polynomial.X - Polynomial.C x) (Polynomial.X - Polynomial.C y) := by
  refine ⟨Polynomial.C (y - x)⁻¹, -Polynomial.C (y - x)⁻¹, ?_⟩
  rw [show Polynomial.C (y - x)⁻¹ * (Polynomial.X - Polynomial.C x) +
      -Polynomial.C (y - x)⁻¹ * (Polynomial.X - Polynomial.C y) =
      Polynomial.C ((y - x)⁻¹ * (y - x)) by simp only [map_mul, map_sub]; ring,
    inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), map_one]

private lemma X_pow_sub_C_eq_prod_roots (e : ℕ) (he : 0 < e) (a α : ℂ) (hα : α ^ e = a) :
    Polynomial.X ^ e - Polynomial.C a =
      ∏ r : Fin e, (Polynomial.X - Polynomial.C (rootOfUnity e ^ r.1 * α)) := by
  by_cases hα0 : α = 0
  · subst hα0; have ha : a = 0 := by simpa [zero_pow he.ne'] using hα.symm
    subst ha; simp [Finset.prod_const]
  · set P : Polynomial ℂ := Polynomial.X ^ e - Polynomial.C a
    set Q : Polynomial ℂ := ∏ r : Fin e, (Polynomial.X - Polynomial.C (rootOfUnity e ^ r.1 * α))
    have hP_mon : P.Monic := Polynomial.monic_X_pow_sub_C a he.ne'
    have hQ_mon : Q.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hQ_deg : Q.natDegree = e := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      exact (Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _).trans (by simp)
    obtain ⟨u, hu⟩ : Q ∣ P := Finset.prod_dvd_of_coprime
      (fun _ _ _ _ hne ↦ isCoprime_X_sub_C_complex fun h ↦
        hne (rootOfUnity_pow_mul_injective he hα0 h))
      fun r _ ↦ Polynomial.dvd_iff_isRoot.mpr (by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, mul_pow, ← pow_mul, mul_comm r.1 e, pow_mul,
          rootOfUnity_pow_self he.ne', one_pow, one_mul, hα, sub_self])
    have hu_deg : u.natDegree = 0 := by
      have h := congrArg Polynomial.natDegree hu
      rw [Polynomial.natDegree_X_pow_sub_C a, Polynomial.natDegree_mul hQ_mon.ne_zero
        (fun h0 ↦ hP_mon.ne_zero (by rw [hu, h0, mul_zero])), hQ_deg] at h; omega
    have hu_lc : u.leadingCoeff = 1 := by
      have h := congrArg Polynomial.leadingCoeff hu
      rwa [hP_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_mon.leadingCoeff, one_mul,
        eq_comm] at h
    rw [hu, Polynomial.eq_C_of_natDegree_eq_zero hu_deg,
      show u.coeff 0 = 1 by simpa [Polynomial.leadingCoeff, hu_deg] using hu_lc, map_one, mul_one]

/-- Resultant of `X^e - a` with `g` over `ℂ` equals the product of `g` at the `e`-th roots
of `a`. -/
theorem resultant_X_pow_sub_C_complex {e : ℕ} (he : 0 < e) (a α : ℂ) (hα : α ^ e = a)
    (g : Polynomial ℂ) {n : ℕ} (hn : g.natDegree ≤ n) :
    (Polynomial.X ^ e - Polynomial.C a).resultant g e n =
      ∏ r : Fin e, g.eval (rootOfUnity e ^ r.1 * α) := by
  have hres := Polynomial.resultant_prod_left Finset.univ
    (fun r : Fin e ↦ Polynomial.X - Polynomial.C (rootOfUnity e ^ r.1 * α)) g n
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by
      rw [(Polynomial.monic_X_sub_C _).leadingCoeff]; exact one_ne_zero) hn
  rw [← X_pow_sub_C_eq_prod_roots e he a α hα, Polynomial.natDegree_X_pow_sub_C a] at hres
  rw [hres]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hn]

private lemma eval_map_isolateDeltaEquiv {m : ℕ} (k : Fin m) (v : TowerVar m → ℂ) (z : ℂ)
    (f : MvPolynomial (TowerVar m) ℂ) :
    ((isolateDeltaEquiv m k f).map (eval fun w : {w : TowerVar m // w ≠ .delta k} ↦ v w.1)).eval z =
      eval (Function.update v (.delta k) z) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w hp =>
    rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; congr 1
    by_cases hw : w = .delta k
    · subst hw; simp
    · rw [isolateDeltaEquiv_X_of_ne k hw, Polynomial.map_C, Polynomial.eval_C, eval_X, eval_X,
        Function.update_of_ne hw]

private lemma eval_eq_of_degreeOf_eq_zero {m : ℕ} {w : TowerVar m} {f : MvPolynomial (TowerVar m) ℂ}
    (hf : f.degreeOf w = 0) (v : TowerVar m → ℂ) (z : ℂ) :
    eval (Function.update v w z) f = eval v f := by
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun d hd ↦ congrArg _ (Finset.prod_congr rfl fun u _ ↦ ?_)
  by_cases huw : u = w
  · subst huw; simp [Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp hf.le) d hd)]
  · rw [Function.update_of_ne huw]

private lemma eval_conjVar {m : ℕ} (T : RadicalTower m) (k : Fin m) (j : ℕ)
    (v : TowerVar m → ℂ) (f : MvPolynomial (TowerVar m) ℂ) :
    eval v (T.conjVar k j f) =
      eval (Function.update v (.delta k) (rootOfUnity (T.e k) ^ j * v (.delta k))) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [T.conjVar_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p w hp =>
    rw [map_mul, map_mul, map_mul, hp]; congr 1
    cases w with
    | t => simp [Function.update_of_ne]
    | delta i =>
      by_cases hik : i = k
      · subst hik; simp [T.conjVar_X_delta_self]
      · simp [T.conjVar_X_delta_of_ne k j hik,
          Function.update_of_ne (show (TowerVar.delta i : TowerVar m) ≠ .delta k from
            fun h ↦ hik (TowerVar.delta.inj h))]

/-- The `Δ_k`-degree of `T.E k` equals `T.e k`. -/
theorem natDegree_isolateDeltaEquiv_E {m : ℕ} (T : RadicalTower m) (k : Fin m) :
    (isolateDeltaEquiv m k (T.E k)).natDegree = T.e k :=
  Polynomial.natDegree_eq_of_degree_eq_some (T.degree_isolateDeltaEquiv_E k)

/-- **Remark `\label{rem:R(f)}` (item 1)**: each single-variable elimination step
`T.remStep k (T.conjProd k f)` equals the univariate resultant of `T.E k` and `f` with respect to
`Δ_k`. -/
theorem remStep_conjProd_eq_resultant {m : ℕ} (T : RadicalTower m) (k : Fin m)
    (f : MvPolynomial (TowerVar m) ℂ) :
    T.remStep k (T.conjProd k f) =
      rename Subtype.val ((isolateDeltaEquiv m k (T.E k)).resultant (isolateDeltaEquiv m k f)) := by
  apply MvPolynomial.funext
  intro v
  let a : {w : TowerVar m // w ≠ .delta k} → ℂ := fun w ↦ v w.1
  let φ : MvPolynomial {w : TowerVar m // w ≠ .delta k} ℂ →+* ℂ := eval a
  set g0 := (isolateDeltaEquiv m k (T.g k)).coeff 0
  have hg0 : rename Subtype.val g0 = T.g k := by
    rw [← isolateDeltaEquiv_symm_C k g0,
      ← isolateDeltaEquiv_eq_C_of_degreeOf_eq_zero k (T.g_vars k k le_rfl),
      AlgEquiv.symm_apply_apply]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (φ g0) (T.e_pos k)
  let vα : TowerVar m → ℂ := Function.update v (.delta k) α
  have hcomp : vα ∘ Subtype.val = a := funext fun w ↦ by
    change Function.update v (.delta k) α w.1 = v w.1; exact Function.update_of_ne w.2 α v
  have hE0 : aeval vα (T.E k) = 0 := by
    change eval vα (T.E k) = 0
    rw [E_def, map_sub, map_pow, eval_X, show vα (.delta k) = α from Function.update_self _ _ _,
      hα, ← hg0, eval_rename, hcomp, sub_self]
  have hlhs : eval v (T.remStep k (T.conjProd k f)) =
      ∏ r : Fin (T.e k),
        ((isolateDeltaEquiv m k f).map φ).eval (rootOfUnity (T.e k) ^ r.1 * α) := by
    rw [← eval_eq_of_degreeOf_eq_zero
      (T.degreeOf_remStep_eq_zero_of_dvd k (T.dvd_of_mem_support_conjProd k f)) v α]
    change aeval vα (T.remStep k (T.conjProd k f)) = _
    rw [T.aeval_remStep_of_E_eq_zero k hE0, T.conjProd_eq_prod_fin, map_prod]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    change eval vα (T.conjVar k r.1 f) = _
    rw [T.eval_conjVar k r.1 vα f, show vα (.delta k) = α from Function.update_self _ _ _,
      show Function.update vα (.delta k) (rootOfUnity (T.e k) ^ r.1 * α) =
        Function.update v (.delta k) (rootOfUnity (T.e k) ^ r.1 * α) from Function.update_idem ..,
      ← eval_map_isolateDeltaEquiv k v _ f]
  have hrhs : eval v (rename Subtype.val
        ((isolateDeltaEquiv m k (T.E k)).resultant (isolateDeltaEquiv m k f))) =
      ∏ r : Fin (T.e k),
        ((isolateDeltaEquiv m k f).map φ).eval (rootOfUnity (T.e k) ^ r.1 * α) := by
    rw [eval_rename]
    change φ ((isolateDeltaEquiv m k (T.E k)).resultant (isolateDeltaEquiv m k f)
      (isolateDeltaEquiv m k (T.E k)).natDegree (isolateDeltaEquiv m k f).natDegree) = _
    rw [← Polynomial.resultant_map_map (φ := φ), T.natDegree_isolateDeltaEquiv_E k,
      T.isolateDeltaEquiv_E k, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    exact resultant_X_pow_sub_C_complex (T.e_pos k) (φ g0) α hα _ Polynomial.natDegree_map_le
  rw [hlhs, hrhs]

/-- Swapped-order resultant form of Remark `\label{rem:R(f)}` (item 1):
`\mathrm{res}_{\Delta_k}(f, E_k) = (-1)^{\deg_{\Delta_k}(f) \cdot e_k} \mathrm{rem}(F_k, E_k)`. -/
theorem resultant_isolateDeltaEquiv_eq_remStep_conjProd {m : ℕ} (T : RadicalTower m) (k : Fin m)
    (f : MvPolynomial (TowerVar m) ℂ) :
    rename Subtype.val ((isolateDeltaEquiv m k f).resultant (isolateDeltaEquiv m k (T.E k))) =
      (-1 : ℂ) ^ (f.degreeOf (.delta k) * T.e k) • T.remStep k (T.conjProd k f) := by
  rw [Polynomial.resultant_comm, map_mul, map_pow, map_neg, map_one,
    ← T.remStep_conjProd_eq_resultant k f, natDegree_isolateDeltaEquiv_eq_degreeOf,
    T.natDegree_isolateDeltaEquiv_E k]
  simp [smul_eq_C_mul]

end Resultant

/-! ### 2. Tower restriction and normal-form invariance (`\label{rem:R(f)}`, item 2) -/

section TowerRestrict

/-- Variable inclusion `TowerVar k ↪ TowerVar m` for `k ≤ m`. -/
def embTowerVarLe {k m : ℕ} (hk : k ≤ m) : TowerVar k ↪ TowerVar m where
  toFun
    | .t => .t
    | .delta i => .delta ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  inj' a b h := by
    cases a <;> cases b <;> dsimp only at h
    · rfl
    · cases h
    · cases h
    · exact congrArg TowerVar.delta (Fin.ext (congrArg (Fin.val (n := m)) (TowerVar.delta.inj h)))

@[simp]
theorem embTowerVarLe_t {k m : ℕ} (hk : k ≤ m) :
    embTowerVarLe hk .t = .t := by rfl

@[simp]
theorem embTowerVarLe_delta {k m : ℕ} (hk : k ≤ m) (i : Fin k) :
    embTowerVarLe hk (.delta i) = .delta ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by rfl

/-- Projection `ℂ[t, Δ₀, …, Δ_{m-1}] →ₐ[ℂ] ℂ[t, Δ₀, …, Δ_{k-1}]` zeroing `Δ_j` for `j ≥ k`.
-/
noncomputable def projTowerVar {m : ℕ} (k : ℕ) :
    MvPolynomial (TowerVar m) ℂ →ₐ[ℂ] MvPolynomial (TowerVar k) ℂ :=
  aeval fun v ↦ match v with
    | .t => X .t | .delta j => if h : j.1 < k then X (.delta ⟨j.1, h⟩) else 0

/-- Re-embedding `projTowerVar k p` recovers `p` when `p` is independent of `Δ_j` (`j ≥ k`).
-/
theorem rename_embTowerVarLe_proj {k m : ℕ} (hk : k ≤ m) {p : MvPolynomial (TowerVar m) ℂ}
    (hp : ∀ j : Fin m, k ≤ j.1 → p.degreeOf (.delta j) = 0) :
    rename (embTowerVarLe hk) (projTowerVar k p) = p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [monomial_eq, map_mul, map_mul, projTowerVar, aeval_C, algebraMap_eq, rename_C,
    map_finsuppProd, map_finsuppProd]
  congr 1; refine Finset.prod_congr rfl fun w hw ↦ ?_
  dsimp only; rw [map_pow, map_pow]; congr 1
  cases w with
  | t => rw [aeval_X, rename_X, embTowerVarLe_t]
  | delta j =>
    have hj : j.1 < k := by
      by_contra hge
      exact (Finsupp.mem_support_iff.mp hw)
        (Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp (hp j (not_lt.mp hge)).le) d hd))
    rw [aeval_X]; simp only [hj, ↓reduceDIte, rename_X, embTowerVarLe_delta]

/-- Variable inclusion `embTowerVarLe` preserves `degreeOf` in `Δ_i` for `i < k`. -/
theorem degreeOf_rename_embTowerVarLe_lt {k m : ℕ} (hk : k ≤ m)
    (p : MvPolynomial (TowerVar k) ℂ) (i : Fin k) :
    (rename (embTowerVarLe hk) p).degreeOf (.delta ⟨i.1, lt_of_lt_of_le i.2 hk⟩) =
      p.degreeOf (.delta i) := by
  classical
  change (rename (embTowerVarLe hk) p).degreeOf (embTowerVarLe hk (.delta i)) =
    p.degreeOf (.delta i)
  rw [degreeOf_eq_sup, degreeOf_eq_sup,
    support_rename_of_injective (embTowerVarLe hk).injective, Finset.sup_image]
  exact Finset.sup_congr rfl fun d _ ↦
    Finsupp.mapDomain_apply_of_injective (embTowerVarLe hk).injective d (.delta i)

private lemma degreeOf_rename_embTowerVarLe_ge {k m : ℕ} (hk : k ≤ m)
    (p : MvPolynomial (TowerVar k) ℂ) (j : Fin m) (hjk : k ≤ j.1) :
    (rename (embTowerVarLe hk) p).degreeOf (.delta j) = 0 := by
  refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun d hd ↦ ?_)
  rw [support_rename_of_injective (embTowerVarLe hk).injective, Finset.mem_image] at hd
  obtain ⟨c, -, rfl⟩ := hd
  refine le_of_eq (Finsupp.mapDomain_of_notMem_range c (TowerVar.delta j : TowerVar m) ?_)
  rintro ⟨v, hv⟩; cases v with
  | t => dsimp only [embTowerVarLe] at hv; cases hv
  | delta i =>
    have hval := congrArg Fin.val (TowerVar.delta.inj hv); dsimp only [embTowerVarLe] at hval; omega

/-- Truncation of a radical tower `T : RadicalTower m` to its first `k ≤ m` levels. -/
noncomputable def restrictTower {m : ℕ} (T : RadicalTower m) (k : ℕ) (hk : k ≤ m) :
    RadicalTower k :=
  have hg (i : Fin k) :
      rename (embTowerVarLe hk) (projTowerVar k (T.g ⟨i.1, lt_of_lt_of_le i.2 hk⟩)) =
        T.g ⟨i.1, lt_of_lt_of_le i.2 hk⟩ :=
    rename_embTowerVarLe_proj hk fun j hj ↦
      T.g_vars ⟨i.1, lt_of_lt_of_le i.2 hk⟩ j (Fin.mk_le_mk.mpr (le_trans i.2.le hj))
  RadicalTower.mk (fun i ↦ T.e ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    (fun i ↦ projTowerVar k (T.g ⟨i.1, lt_of_lt_of_le i.2 hk⟩))
    (fun i ↦ T.e_pos ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
    (fun i h0 ↦ T.g_ne_zero _ (by rw [← hg i, h0, map_zero]))
    (fun i j hij ↦ by
      rw [← degreeOf_rename_embTowerVarLe_lt hk, hg i]; exact T.g_vars _ _ (Fin.mk_le_mk.mpr hij))
    (fun i j hji ↦ by
      rw [← degreeOf_rename_embTowerVarLe_lt hk, hg i]; exact T.g_deg_lt _ _ (Fin.mk_lt_mk.mpr hji))

@[simp]
theorem restrictTower_e {m : ℕ} (T : RadicalTower m) (k : ℕ) (hk : k ≤ m) (i : Fin k) :
    (T.restrictTower k hk).e i = T.e ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by rfl

private lemma rename_restrictTower_g {m : ℕ} (T : RadicalTower m) (k : ℕ) (hk : k ≤ m)
    (i : Fin k) :
    rename (embTowerVarLe hk) ((T.restrictTower k hk).g i) =
      T.g ⟨i.1, lt_of_lt_of_le i.2 hk⟩ :=
  rename_embTowerVarLe_proj hk fun j hj ↦
    T.g_vars ⟨i.1, lt_of_lt_of_le i.2 hk⟩ j (Fin.mk_le_mk.mpr (le_trans i.2.le hj))

/-- Embedding the `i`-th defining polynomial of `T.restrictTower k hk` yields `T.E i`. -/
theorem rename_restrictTower_E {m : ℕ} (T : RadicalTower m) (k : ℕ) (hk : k ≤ m)
    (i : Fin k) :
    rename (embTowerVarLe hk) ((T.restrictTower k hk).E i) =
      T.E ⟨i.1, lt_of_lt_of_le i.2 hk⟩ := by
  rw [E_def, E_def, map_sub, map_pow, rename_X, embTowerVarLe_delta, rename_restrictTower_g,
    restrictTower_e]

end TowerRestrict

section NormRemNF

variable {m : ℕ} (T : RadicalTower m)

private noncomputable def lowerIdeal (T : RadicalTower m) (k : ℕ) :
    Ideal (MvPolynomial (TowerVar m) ℂ) := Ideal.span (T.E '' {i : Fin m | i.1 < k})

private lemma lowerIdeal_le_ideal (k : ℕ) : T.lowerIdeal k ≤ T.ideal := by
  rw [lowerIdeal, ideal_def]; exact Ideal.span_mono (Set.image_subset_range _ _)

private lemma lowerIdeal_zero : T.lowerIdeal 0 = ⊥ := by
  rw [lowerIdeal, show T.E '' {i : Fin m | i.1 < 0} = ∅ by ext; simp, Ideal.span_empty]

private lemma normalForm_lower_properties (k : ℕ) (hk : k ≤ m) {p : MvPolynomial (TowerVar m) ℂ}
    (hp : ∀ j : Fin m, k ≤ j.1 → p.degreeOf (.delta j) = 0) :
    (∀ j : Fin m, k ≤ j.1 → (T.normalForm p).degreeOf (.delta j) = 0) ∧
      p - T.normalForm p ∈ T.lowerIdeal k := by
  let Tk := T.restrictTower k hk; let pk := projTowerVar k p
  let r := rename (embTowerVarLe hk) (Tk.normalForm pk)
  have hpr : p - r ∈ T.lowerIdeal k := by
    have hmap : Tk.ideal.map (rename (embTowerVarLe hk)).toRingHom ≤ T.lowerIdeal k := by
      rw [ideal_def, Ideal.map_span]; refine Ideal.span_le.mpr ?_
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change rename (embTowerVarLe hk) (Tk.E i) ∈ T.lowerIdeal k
      rw [T.rename_restrictTower_E k hk i]
      exact Ideal.subset_span ⟨⟨i.1, lt_of_lt_of_le i.2 hk⟩, i.2, rfl⟩
    simpa [r, pk, map_sub, rename_embTowerVarLe_proj hk hp] using
      hmap (Ideal.mem_map_of_mem _ (Tk.sub_normalForm_mem pk))
  have hr_deg : ∀ j : Fin m, r.degreeOf (.delta j) < T.e j := by
    intro j; by_cases hjk : j.1 < k
    · have hfin : (⟨j.1, lt_of_lt_of_le hjk hk⟩ : Fin m) = j := Fin.ext rfl
      rw [← hfin, ← T.restrictTower_e k hk ⟨j.1, hjk⟩]
      exact (degreeOf_rename_embTowerVarLe_lt hk (Tk.normalForm pk) ⟨j.1, hjk⟩).trans_lt
        (Tk.degreeOf_normalForm_lt pk ⟨j.1, hjk⟩)
    · rw [degreeOf_rename_embTowerVarLe_ge hk _ j (not_lt.mp hjk)]; exact T.e_pos j
  rw [T.normalForm_eq_iff.mpr ⟨hr_deg, T.lowerIdeal_le_ideal k hpr⟩]
  exact ⟨fun j hj ↦ degreeOf_rename_embTowerVarLe_ge hk _ j hj, hpr⟩

private lemma conjVar_eq_self_of_degreeOf_eq_zero (k : Fin m) (j : ℕ)
    {p : MvPolynomial (TowerVar m) ℂ} (hp : p.degreeOf (.delta k) = 0) :
    T.conjVar k j p = p := by
  ext d; rw [T.coeff_conjVar]
  by_cases hd : d ∈ p.support
  · simp [Nat.eq_zero_of_le_zero ((degreeOf_le_iff.mp hp.le) d hd)]
  · simp [notMem_support_iff.mp hd]

private lemma conjVar_E_of_le (k i : Fin m) (hik : i ≤ k) (j : ℕ) :
    T.conjVar k j (T.E i) = T.E i := by
  rw [E_def, map_sub, map_pow, T.conjVar_eq_self_of_degreeOf_eq_zero k j (T.g_vars i k hik)]
  congr 1; by_cases heq : i = k
  · subst heq
    rw [T.conjVar_X_delta_self, mul_pow, ← map_pow, ← pow_mul, mul_comm j (T.e i), pow_mul,
      rootOfUnity_pow_self (T.e_pos i).ne', one_pow, map_one, one_mul]
  · rw [T.conjVar_X_delta_of_ne k j heq]

private lemma conjVar_mem_lowerIdeal_succ {k : ℕ} (hk : k < m) (j : ℕ)
    {p : MvPolynomial (TowerVar m) ℂ} (hp : p ∈ T.lowerIdeal (k + 1)) :
    T.conjVar ⟨k, hk⟩ j p ∈ T.lowerIdeal (k + 1) := by
  have hle : (T.lowerIdeal (k + 1)).map (T.conjVar ⟨k, hk⟩ j).toRingHom ≤
      T.lowerIdeal (k + 1) := by
    rw [lowerIdeal, Ideal.map_span]; refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    change T.conjVar ⟨k, hk⟩ j (T.E i) ∈ T.lowerIdeal (k + 1)
    rw [T.conjVar_E_of_le ⟨k, hk⟩ i (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hi)) j]
    exact Ideal.subset_span ⟨i, hi, rfl⟩
  exact hle (Ideal.mem_map_of_mem _ hp)

private lemma prod_sub_prod_mem_ideal {ι : Type*} (s : Finset ι)
    (I : Ideal (MvPolynomial (TowerVar m) ℂ)) (a b : ι → MvPolynomial (TowerVar m) ℂ)
    (h : ∀ x ∈ s, a x - b x ∈ I) : (∏ x ∈ s, a x) - (∏ x ∈ s, b x) ∈ I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx,
      show a x * ∏ y ∈ s, a y - b x * ∏ y ∈ s, b y =
        (a x - b x) * ∏ y ∈ s, a y + b x * ((∏ y ∈ s, a y) - ∏ y ∈ s, b y) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (h x (Finset.mem_insert_self x s)))
      (Ideal.mul_mem_left _ _ (ih fun y hy ↦ h y (Finset.mem_insert_of_mem hy)))

private noncomputable def normRemNFStageAux (T : RadicalTower m) :
    (d : ℕ) → d ≤ m → MvPolynomial (TowerVar m) ℂ → MvPolynomial (TowerVar m) ℂ
  | 0, _, f => f
  | d + 1, hd, f =>
    T.normalForm (T.conjProd ⟨m - (d + 1), by omega⟩
      (normRemNFStageAux T d (Nat.le_of_succ_le hd) f))

private lemma normRemNFStageAux_congr {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h₁ : d₁ ≤ m) (h₂ : d₂ ≤ m)
    (f : MvPolynomial (TowerVar m) ℂ) :
    normRemNFStageAux T d₁ h₁ f = normRemNFStageAux T d₂ h₂ f := by subst hd; rfl

/-- Stage `k` of the normal-form variant of the recursive normalized remainder (Remark
`\label{rem:R(f)}`, item 2): `f_m = f` and `f_k = normalForm (conjProd k f_{k+1})` for `k < m`. -/
noncomputable def normRemNFStage (k : ℕ) (_hk : k ≤ m) (f : MvPolynomial (TowerVar m) ℂ) :
    MvPolynomial (TowerVar m) ℂ :=
  normRemNFStageAux T (m - k) (Nat.sub_le m k) f

@[simp]
theorem normRemNFStage_self (f : MvPolynomial (TowerVar m) ℂ) :
    T.normRemNFStage m le_rfl f = f := by
  rw [normRemNFStage, T.normRemNFStageAux_congr (Nat.sub_self m) (Nat.sub_le m m) (Nat.zero_le m)]
  rfl

theorem normRemNFStage_step {k : ℕ} (hk : k < m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.normRemNFStage k hk.le f =
      T.normalForm (T.conjProd ⟨k, hk⟩ (T.normRemNFStage (k + 1) hk f)) := by
  rw [normRemNFStage, T.normRemNFStageAux_congr (show m - k = (m - (k + 1)) + 1 by omega)
      (Nat.sub_le m k) (by omega), normRemNFStageAux,
    show (⟨m - (m - (k + 1) + 1), by omega⟩ : Fin m) = ⟨k, hk⟩ from Fin.ext (by dsimp; omega)]
  rfl

/-- Normal-form variant of `R(f)` (Remark `\label{rem:R(f)}`, item 2), obtained by replacing each
single-variable remainder `remStep` by the full normal form `normalForm`. -/
@[expose]
noncomputable def normRemNF (f : MvPolynomial (TowerVar m) ℂ) : Polynomial ℂ :=
  toTPoly m (T.normRemNFStage 0 (Nat.zero_le m) f)

theorem normRemNF_def (f : MvPolynomial (TowerVar m) ℂ) :
    T.normRemNF f = toTPoly m (T.normRemNFStage 0 (Nat.zero_le m) f) := rfl

/-- Descending induction from stage `m` down to any `k ≤ m`. -/
theorem descending_stage_induction {m : ℕ} {P : ∀ k : ℕ, k ≤ m → Prop}
    (hbase : P m le_rfl) (hstep : ∀ k (hk : k < m), P (k + 1) hk → P k hk.le) :
    ∀ k (hk : k ≤ m), P k hk := by
  suffices h : ∀ d (hd : d ≤ m), P (m - d) (Nat.sub_le m d) by
    intro k hk; simpa [Nat.sub_sub_self hk] using h (m - k) (Nat.sub_le m k)
  intro d; induction d with
  | zero => intro _; simpa using hbase
  | succ d ih =>
    intro hd
    exact hstep (m - (d + 1)) (by omega)
      (by simpa [show m - (d + 1) + 1 = m - d by omega] using ih (Nat.le_of_succ_le hd))

private lemma normRemNFStage_invariant (k : ℕ) (hk : k ≤ m) (f : MvPolynomial (TowerVar m) ℂ) :
    (∀ j : Fin m, k ≤ j.1 → (T.normRemNFStage k hk f).degreeOf (.delta j) = 0) ∧
      T.normRemNFStage k hk f - T.normRemStage k hk f ∈ T.lowerIdeal k := by
  induction k, hk using descending_stage_induction with
  | hbase => exact ⟨fun j hj ↦ absurd hj (Nat.not_le_of_gt j.2), by simp⟩
  | hstep k hk ih =>
    obtain ⟨ih_deg, ih_mem⟩ := ih
    set a := T.normRemNFStage (k + 1) hk f
    set b := T.normRemStage (k + 1) hk f
    set c := T.remStep ⟨k, hk⟩ (T.conjProd ⟨k, hk⟩ a)
    have hstep_nf : T.normRemNFStage k hk.le f = T.normalForm c := by
      rw [T.normRemNFStage_step hk]
      exact T.normalForm_eq_normalForm_iff.mpr (T.sub_remStep_mem_ideal ⟨k, hk⟩ _)
    have hc_deg : ∀ j : Fin m, k ≤ j.1 → c.degreeOf (.delta j) = 0 := by
      intro j hj
      by_cases hkj : k = j.1
      · rw [← show (⟨k, hk⟩ : Fin m) = j from Fin.ext hkj]
        exact T.degreeOf_remStep_eq_zero_of_dvd ⟨k, hk⟩ (T.dvd_of_mem_support_conjProd _ _)
      · exact T.degreeOf_remStep_eq_zero_of_lt ⟨k, hk⟩ j (Fin.mk_lt_mk.mpr (lt_of_le_of_ne hj hkj))
          (T.degreeOf_conjProd_eq_zero_of_eq_zero ⟨k, hk⟩
            (ih_deg j (Nat.succ_le_of_lt (lt_of_le_of_ne hj hkj))))
    have hdeg_goal : ∀ j : Fin m, k ≤ j.1 → (T.normRemNFStage k hk.le f).degreeOf (.delta j) = 0 :=
      by simpa [hstep_nf] using (T.normalForm_lower_properties k hk.le hc_deg).1
    refine ⟨hdeg_goal, ?_⟩
    have hprod_mem : T.conjProd ⟨k, hk⟩ a - T.conjProd ⟨k, hk⟩ b ∈ T.lowerIdeal (k + 1) := by
      rw [conjProd_def, conjProd_def]
      refine prod_sub_prod_mem_ideal _ (T.lowerIdeal (k + 1)) _ _ fun r _ ↦ ?_
      rw [← map_sub]; exact T.conjVar_mem_lowerIdeal_succ hk r ih_mem
    set d := T.normRemNFStage k hk.le f - T.normRemStage k hk.le f
    have hd_deg : ∀ j : Fin m, k ≤ j.1 → d.degreeOf (.delta j) = 0 := fun j hj ↦
      Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le (hdeg_goal j hj).le
        (T.degreeOf_normRemStage_eq_zero k hk.le f j hj).le))
    have hd_ideal : d ∈ T.ideal := by
      rw [show d = (T.normalForm (T.conjProd ⟨k, hk⟩ a) - T.conjProd ⟨k, hk⟩ a) +
          (T.conjProd ⟨k, hk⟩ a - T.conjProd ⟨k, hk⟩ b) +
          (T.conjProd ⟨k, hk⟩ b - T.remStep ⟨k, hk⟩ (T.conjProd ⟨k, hk⟩ b)) by
        simp only [d, T.normRemNFStage_step hk, T.normRemStage_step hk, a, b]; ring]
      refine Ideal.add_mem _ (Ideal.add_mem _ ?_ (T.lowerIdeal_le_ideal (k + 1) hprod_mem))
        (T.sub_remStep_mem_ideal ⟨k, hk⟩ _)
      simpa [neg_sub] using neg_mem (T.sub_normalForm_mem (T.conjProd ⟨k, hk⟩ a))
    simpa [T.normalForm_eq_zero_iff.mpr hd_ideal] using
      (T.normalForm_lower_properties k hk.le hd_deg).2

/-- **Remark `\label{rem:R(f)}` (item 2)**: computing the recursive normalized remainder using
`T.normalForm` at each stage produces the exact same polynomial `T.normRem f`. -/
theorem normRemNF_eq_normRem (f : MvPolynomial (TowerVar m) ℂ) :
    T.normRemNF f = T.normRem f := by
  have hmem := (T.normRemNFStage_invariant 0 (Nat.zero_le m) f).2
  rw [T.lowerIdeal_zero, Ideal.mem_bot, sub_eq_zero] at hmem
  rw [normRemNF_def, normRem_def, hmem]

end NormRemNF

/-! ### 3. Unnested product formula (`\label{rem:R(f)}`, item 4) -/

section Unnested

variable {m : ℕ} (T : RadicalTower m)

/-- Simultaneous conjugation automorphism on `ℂ[t, Δ]` fixing `t` and scaling each radical
variable `Δ_i` by `rootOfUnity (T.e i) ^ j i` (Remark `\label{rem:R(f)}`, item 4). -/
@[expose]
noncomputable def multiConj (j : Fin m → ℕ) :
    MvPolynomial (TowerVar m) ℂ →ₐ[ℂ] MvPolynomial (TowerVar m) ℂ :=
  scaleVars fun v ↦ match v with | .t => 1 | .delta i => rootOfUnity (T.e i) ^ j i

theorem multiConj_def (j : Fin m → ℕ) :
    T.multiConj j =
      scaleVars fun v ↦ match v with | .t => 1 | .delta i => rootOfUnity (T.e i) ^ j i := rfl

theorem multiConj_C (j : Fin m → ℕ) (c : ℂ) : T.multiConj j (C c) = C c := by
  rw [multiConj_def, scaleVars_C]

@[simp] theorem multiConj_X_t (j : Fin m → ℕ) :
    T.multiConj j (X (.t : TowerVar m)) = X (.t : TowerVar m) := by
  rw [multiConj_def, scaleVars_X]; simp

@[simp] theorem multiConj_X_delta (j : Fin m → ℕ) (i : Fin m) :
    T.multiConj j (X (.delta i : TowerVar m)) =
      C (rootOfUnity (T.e i) ^ j i) * X (.delta i : TowerVar m) := by
  rw [multiConj_def, scaleVars_X]

@[simp] theorem multiConj_liftTPoly (j : Fin m → ℕ) (p : Polynomial ℂ) :
    T.multiConj j (liftTPoly m p) = liftTPoly m p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftTPoly_C, liftTPoly_X,
      map_mul, map_pow, T.multiConj_C, T.multiConj_X_t]

@[simp] theorem multiConj_zero_index (f : MvPolynomial (TowerVar m) ℂ) :
    T.multiConj (fun _ ↦ 0) f = f := by
  have h : T.multiConj (fun _ ↦ 0) = AlgHom.id ℂ (MvPolynomial (TowerVar m) ℂ) :=
    MvPolynomial.algHom_ext fun v ↦ by cases v <;> simp
  exact AlgHom.congr_fun h f

theorem conjVar_multiConj (k : Fin m) (r : ℕ) (j : Fin m → ℕ)
    (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjVar k r (T.multiConj j f) = T.multiConj (Function.update j k (j k + r)) f := by
  have h : (T.conjVar k r).comp (T.multiConj j) =
      T.multiConj (Function.update j k (j k + r)) := by
    apply MvPolynomial.algHom_ext; intro v; cases v with
    | t => simp
    | delta i =>
      by_cases hik : i = k
      · subst hik
        simp only [AlgHom.comp_apply, T.multiConj_X_delta, map_mul, T.conjVar_C,
          T.conjVar_X_delta_self, Function.update_self]
        rw [← mul_assoc, ← map_mul, ← pow_add]
      · simp [T.conjVar_X_delta_of_ne k r hik, Function.update_of_ne hik]
  exact AlgHom.congr_fun h f

private lemma conjVar_mem_ideal_of_unnested
    (hunn : ∀ i : Fin m, ∃ q : Polynomial ℂ, T.g i = liftTPoly m q)
    (k : Fin m) (r : ℕ) {p : MvPolynomial (TowerVar m) ℂ} (hp : p ∈ T.ideal) :
    T.conjVar k r p ∈ T.ideal := by
  have hle : T.ideal.map (T.conjVar k r).toRingHom ≤ T.ideal := by
    rw [ideal_def, Ideal.map_span]; refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; change T.conjVar k r (T.E i) ∈ T.ideal
    obtain ⟨q, hq⟩ := hunn i; rw [E_def, hq, map_sub, map_pow, T.conjVar_liftTPoly]
    by_cases hik : i = k
    · subst hik
      rw [T.conjVar_X_delta_self, mul_pow, ← map_pow, ← pow_mul, mul_comm r (T.e i), pow_mul,
        rootOfUnity_pow_self (T.e_pos i).ne', one_pow, map_one, one_mul, ← hq, ← E_def]
      exact T.E_mem_ideal i
    · rw [T.conjVar_X_delta_of_ne k r hik, ← hq, ← E_def]; exact T.E_mem_ideal i
  exact hle (Ideal.mem_map_of_mem _ hp)

private lemma normRemStage_sub_tailProd_mem_ideal
    (hunn : ∀ i : Fin m, ∃ q : Polynomial ℂ, T.g i = liftTPoly m q)
    (k : ℕ) (hk : k ≤ m) (f : MvPolynomial (TowerVar m) ℂ) :
    T.normRemStage k hk f -
      ∏ j : (i : {i : Fin m // k ≤ i.1}) → Fin (T.e i.1),
        T.multiConj (fun i ↦ if h : k ≤ i.1 then (j ⟨i, h⟩).1 else 0) f ∈ T.ideal := by
  classical
  induction k, hk using descending_stage_induction with
  | hbase =>
    have _ : IsEmpty {i : Fin m // m ≤ i.1} := ⟨fun ⟨i, hi⟩ ↦ Nat.not_le_of_gt i.2 hi⟩
    rw [T.normRemStage_self, Fintype.prod_unique,
      show (fun i : Fin m ↦ if h : m ≤ i.1 then
        ((default : (i : {i : Fin m // m ≤ i.1}) → Fin (T.e i.1)) ⟨i, h⟩).1 else 0) =
        fun _ ↦ 0 from funext fun i ↦ by simp [Nat.not_le_of_gt i.2],
      T.multiConj_zero_index, sub_self]
    exact Ideal.zero_mem _
  | hstep k hk ih =>
    let Psucc := ∏ j : (i : {i : Fin m // k + 1 ≤ i.1}) → Fin (T.e i.1),
      T.multiConj (fun i ↦ if h : k + 1 ≤ i.1 then (j ⟨i, h⟩).1 else 0) f
    let Pcurr := ∏ j : (i : {i : Fin m // k ≤ i.1}) → Fin (T.e i.1),
      T.multiConj (fun i ↦ if h : k ≤ i.1 then (j ⟨i, h⟩).1 else 0) f
    have hconj_eq : T.conjProd ⟨k, hk⟩ Psucc = Pcurr := by
      rw [T.conjProd_eq_prod_fin]; simp only [Psucc, map_prod, T.conjVar_multiConj]
      rw [← Fintype.prod_prod_type']
      let eIdx : Fin (T.e ⟨k, hk⟩) × ((i : {i : Fin m // k + 1 ≤ i.1}) → Fin (T.e i.1)) ≃
          ((i : {i : Fin m // k ≤ i.1}) → Fin (T.e i.1)) :=
        { toFun := fun ⟨r, j⟩ i ↦
            if h : i.1.1 = k then
              cast (congrArg (fun x ↦ Fin (T.e x))
                (Fin.ext (show (⟨k, hk⟩ : Fin m).1 = i.1.1 from h.symm))) r
            else j ⟨i.1, Nat.succ_le_of_lt (lt_of_le_of_ne i.2 (Ne.symm h))⟩
          invFun := fun g ↦ ⟨g ⟨⟨k, hk⟩, le_rfl⟩, fun i ↦ g ⟨i.1, Nat.le_of_succ_le i.2⟩⟩
          left_inv := fun ⟨r, j⟩ ↦ by
            ext
            · simp
            · rename_i i; simp [Nat.ne_of_gt i.2]
          right_inv := fun g ↦ by
            funext ⟨i, hi⟩
            by_cases h : i.1 = k
            · have hi_eq : i = ⟨k, hk⟩ := Fin.ext h; subst hi_eq; simp
            · simp [h] }
      refine Fintype.prod_equiv eIdx _ _ fun ⟨r, j⟩ ↦ ?_
      congr 2; funext i
      by_cases hik : i = ⟨k, hk⟩
      · subst hik; simp [eIdx, show ¬ k + 1 ≤ k by omega]
      · have hne_val : i.1 ≠ k := fun h ↦ hik (Fin.ext h)
        rw [Function.update_of_ne hik]
        by_cases hle : k ≤ i.1
        · simp [eIdx, hle, show k + 1 ≤ i.1 by omega, hne_val]
        · simp [hle, show ¬ k + 1 ≤ i.1 by omega]
    have hprod_diff :
        T.conjProd ⟨k, hk⟩ (T.normRemStage (k + 1) hk f) - T.conjProd ⟨k, hk⟩ Psucc ∈ T.ideal := by
      rw [conjProd_def, conjProd_def]
      refine prod_sub_prod_mem_ideal _ T.ideal _ _ fun r _ ↦ ?_
      rw [← map_sub]; exact T.conjVar_mem_ideal_of_unnested hunn ⟨k, hk⟩ r ih
    rw [show T.normRemStage k hk.le f - Pcurr =
        (T.remStep ⟨k, hk⟩ (T.conjProd ⟨k, hk⟩ (T.normRemStage (k + 1) hk f)) -
          T.conjProd ⟨k, hk⟩ (T.normRemStage (k + 1) hk f)) +
        (T.conjProd ⟨k, hk⟩ (T.normRemStage (k + 1) hk f) - T.conjProd ⟨k, hk⟩ Psucc) by
      rw [T.normRemStage_step hk, hconj_eq]; ring]
    refine Ideal.add_mem _ ?_ hprod_diff
    simpa [neg_sub] using neg_mem (T.sub_remStep_mem_ideal ⟨k, hk⟩ _)

/-- **Remark `\label{rem:R(f)}` (item 4)**: when the radical tower is unnested (every `T.g i`
lies in `ℂ[t]`), `liftTPoly m (T.normRem f)` equals the normal form of the full simultaneous
multi-conjugate product `∏_j T.multiConj j f`. -/
theorem liftTPoly_normRem_eq_normalForm_prod_of_unnested
    (hunn : ∀ i : Fin m, ∃ q : Polynomial ℂ, T.g i = liftTPoly m q)
    (f : MvPolynomial (TowerVar m) ℂ) :
    liftTPoly m (T.normRem f) =
      T.normalForm (∏ j : ∀ i : Fin m, Fin (T.e i), T.multiConj (fun i ↦ (j i).1) f) := by
  have hmem := T.normRemStage_sub_tailProd_mem_ideal hunn 0 (Nat.zero_le m) f
  rw [← T.liftTPoly_normRem f] at hmem
  let e0 : ((i : {i : Fin m // 0 ≤ i.1}) → Fin (T.e i.1)) ≃ (∀ i : Fin m, Fin (T.e i)) :=
    ⟨fun g i ↦ g ⟨i, Nat.zero_le _⟩, fun g i ↦ g i.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.prod_equiv e0 _ (fun j : ∀ i : Fin m, Fin (T.e i) ↦
    T.multiConj (fun i ↦ (j i).1) f) fun _ ↦ by simp [e0]] at hmem
  rw [← T.normalForm_liftTPoly (T.normRem f)]
  exact T.normalForm_eq_normalForm_iff.mpr hmem

end Unnested

/-! ### 4. Nested radical counterexample to item 4 -/

section NestedExample

private lemma rootOfUnity_two : rootOfUnity 2 = -1 := by
  rw [rootOfUnity_def, show (2 * Real.pi * Complex.I / (2 : ℕ) : ℂ) = Real.pi * Complex.I by
    push_cast; ring, Complex.exp_pi_mul_I]

/-- The nested radical tower `E₀ = Δ₀² - t`, `E₁ = Δ₁² - Δ₀ - 1` from the example following
Remark `\label{rem:R(f)}`. -/
noncomputable def nestedProdTower : RadicalTower 2 :=
  RadicalTower.mk ![2, 2] ![X (.t : TowerVar 2), X (.delta 0 : TowerVar 2) + 1]
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by
      fin_cases i
      · exact X_ne_zero _
      · intro h0; have h := congrArg (aeval (TowerVar.elim (0 : ℂ) ![0, 0])) h0; simp at h)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      · simp [degreeOf_X_of_ne]
      · simp [degreeOf_X_of_ne]
      · exact absurd hij (by decide)
      · exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans
          (max_le (by simp [degreeOf_X_of_ne]) (by simp))))
    (fun i j hji ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd hji (by decide)
      · exact absurd hji (by decide)
      · exact lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt (by simp [degreeOf_X_self]) (by simp))
      · exact absurd hji (by decide))

/-- Test polynomial `f = Δ₀Δ₁ + t` for the nested radical counterexample following Remark
`\label{rem:R(f)}`. -/
@[expose]
noncomputable def nestedProdF : MvPolynomial (TowerVar 2) ℂ :=
  X (.delta 0 : TowerVar 2) * X (.delta 1 : TowerVar 2) + X (.t : TowerVar 2)

theorem nestedProdF_def :
    nestedProdF = X (.delta 0 : TowerVar 2) * X (.delta 1 : TowerVar 2) + X (.t : TowerVar 2) :=
  rfl

private lemma nestedProdTower_e0 : nestedProdTower.e 0 = 2 := rfl
private lemma nestedProdTower_e1 : nestedProdTower.e 1 = 2 := rfl

private lemma nestedProd_fullProd_eq :
    (∏ j : ∀ i : Fin 2, Fin (nestedProdTower.e i),
        nestedProdTower.multiConj (fun i ↦ (j i).1) nestedProdF) =
      (X (.t : TowerVar 2) ^ 2 -
        X (.delta 0 : TowerVar 2) ^ 2 * X (.delta 1 : TowerVar 2) ^ 2) ^ 2 := by
  let eFin : (∀ i : Fin 2, Fin (nestedProdTower.e i)) ≃ Fin 2 × Fin 2 :=
    ⟨fun g ↦ (g 0, g 1), fun p i ↦ match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2,
      fun g ↦ by funext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [Fintype.prod_equiv eFin _
    (fun p : Fin 2 × Fin 2 ↦
      C ((-1 : ℂ) ^ p.1.1 * (-1 : ℂ) ^ p.2.1) *
        X (.delta 0 : TowerVar 2) * X (.delta 1 : TowerVar 2) + X (.t : TowerVar 2))]
  · rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one, one_mul, map_one,
      map_neg, neg_mul, neg_neg]
    ring
  · intro g
    simp only [nestedProdF_def, map_add, map_mul, nestedProdTower.multiConj_X_delta,
      nestedProdTower.multiConj_X_t, nestedProdTower_e0, nestedProdTower_e1, rootOfUnity_two,
      eFin, Equiv.coe_fn_mk]
    ring

/-- **Example following Remark `\label{rem:R(f)}` (full product normal form)**:
`N(∏ f(t, ±Δ₀, ±Δ₁)) = (-2t³ + 2t²)Δ₀ + (t⁴ - t³ + t²)`. -/
theorem nestedProd_normalForm_fullProd :
    nestedProdTower.normalForm
      (∏ j : ∀ i : Fin 2, Fin (nestedProdTower.e i),
        nestedProdTower.multiConj (fun i ↦ (j i).1) nestedProdF) =
      liftTPoly 2 (-2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2) * X (.delta 0) +
        liftTPoly 2 (Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2) := by
  rw [nestedProd_fullProd_eq]
  set r : MvPolynomial (TowerVar 2) ℂ :=
    liftTPoly 2 (-2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2) * X (.delta 0) +
      liftTPoly 2 (Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2)
  refine nestedProdTower.normalForm_eq_iff.mpr ⟨?_, ?_⟩
  · intro i
    have he2 : nestedProdTower.e i = 2 := by fin_cases i <;> rfl
    rw [he2]
    refine lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt
      (lt_of_le_of_lt (degreeOf_mul_le _ _ _) ?_)
      (by rw [degreeOf_delta_liftTPoly]; norm_num))
    rw [degreeOf_delta_liftTPoly, zero_add]
    by_cases h : (TowerVar.delta i : TowerVar 2) = .delta 0
    · rw [h, degreeOf_X_self]; norm_num
    · rw [degreeOf_X_of_ne h]; norm_num
  · set x0 : MvPolynomial (TowerVar 2) ℂ := X (.delta 0 : TowerVar 2)
    set x1 : MvPolynomial (TowerVar 2) ℂ := X (.delta 1 : TowerVar 2)
    set t : MvPolynomial (TowerVar 2) ℂ := X (.t : TowerVar 2)
    have hr_exp : r = (-2 * t ^ 3 + 2 * t ^ 2) * x0 + (t ^ 4 - t ^ 3 + t ^ 2) := by
      simp [r, t, x0, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    have hE0 : nestedProdTower.E 0 = x0 ^ 2 - t := rfl
    have hE1 : nestedProdTower.E 1 = x1 ^ 2 - (x0 + 1) := rfl
    rw [show (t ^ 2 - x0 ^ 2 * x1 ^ 2) ^ 2 - r =
        (x0 ^ 4 * (x1 ^ 2 + (x0 + 1)) - 2 * t ^ 2 * x0 ^ 2) * nestedProdTower.E 1 +
        ((x0 ^ 2 + t) * (x0 + 1) ^ 2 - 2 * t ^ 2 * (x0 + 1) + t ^ 2) * nestedProdTower.E 0 by
      rw [hr_exp, hE0, hE1]; ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (nestedProdTower.E_mem_ideal 1))
      (Ideal.mul_mem_left _ _ (nestedProdTower.E_mem_ideal 0))

/-- **Example following Remark `\label{rem:R(f)}` (recursive normalized remainder)**:
`R(Δ₀Δ₁ + t) = t⁴ - 3t³ + t²`. -/
theorem nestedProd_normRem :
    nestedProdTower.normRem nestedProdF =
      Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
  set x0 : MvPolynomial (TowerVar 2) ℂ := X (.delta 0 : TowerVar 2)
  set x1 : MvPolynomial (TowerVar 2) ℂ := X (.delta 1 : TowerVar 2)
  set t : MvPolynomial (TowerVar 2) ℂ := X (.t : TowerVar 2)
  have hE0 : nestedProdTower.E 0 = x0 ^ 2 - t := rfl
  have hE1 : nestedProdTower.E 1 = x1 ^ 2 - (x0 + 1) := rfl
  have hstage1 : nestedProdTower.normRemStage 1 (by omega) nestedProdF =
      t ^ 2 - x0 ^ 3 - x0 ^ 2 := by
    rw [nestedProdTower.normRemStage_step (show 1 < 2 by omega),
      nestedProdTower.normRemStage_self]
    have hcp : nestedProdTower.conjProd 1 nestedProdF = t ^ 2 - x0 ^ 2 * x1 ^ 2 := by
      rw [nestedProdTower.conjProd_eq_prod_fin, nestedProdTower_e1, Fin.prod_univ_two]
      simp only [nestedProdF_def, Fin.val_zero, Fin.val_one, map_add, map_mul,
        nestedProdTower.conjVar_zero_index, nestedProdTower.conjVar_X_delta_self,
        nestedProdTower.conjVar_X_delta_of_ne 1 1 (i := 0) (by decide),
        nestedProdTower.conjVar_X_t, nestedProdTower_e1, rootOfUnity_two, pow_one,
        map_neg, map_one]
      change (x0 * x1 + t) * (x0 * (-1 * x1) + t) = t ^ 2 - x0 ^ 2 * x1 ^ 2; ring
    rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, hcp]
    refine (nestedProdTower.remStep_eq_iff 1).mpr ⟨?_, Ideal.mem_span_singleton.mpr ⟨-x0 ^ 2, ?_⟩⟩
    · rw [nestedProdTower_e1]
      refine lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt
        (lt_of_le_of_lt (degreeOf_sub_le _ _ _) (max_lt
          (lt_of_le_of_lt (degreeOf_pow_le _ _ _) (by simp [t, degreeOf_X_of_ne]))
          (lt_of_le_of_lt (degreeOf_pow_le _ _ _) (by simp [x0, degreeOf_X_of_ne]))))
        (lt_of_le_of_lt (degreeOf_pow_le _ _ _) (by simp [x0, degreeOf_X_of_ne])))
    · rw [hE1]; ring
  have hstage0 : nestedProdTower.normRemStage 0 (Nat.zero_le 2) nestedProdF =
      liftTPoly 2 (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 + Polynomial.X ^ 2) := by
    rw [nestedProdTower.normRemStage_step (show 0 < 2 by omega), hstage1]
    have hcp : nestedProdTower.conjProd 0 (t ^ 2 - x0 ^ 3 - x0 ^ 2) =
        (t ^ 2 - x0 ^ 2) ^ 2 - x0 ^ 6 := by
      rw [nestedProdTower.conjProd_eq_prod_fin, nestedProdTower_e0, Fin.prod_univ_two]
      simp only [Fin.val_zero, Fin.val_one, map_sub, map_pow, nestedProdTower.conjVar_zero_index,
        nestedProdTower.conjVar_X_delta_self, nestedProdTower.conjVar_X_t, nestedProdTower_e0,
        rootOfUnity_two, pow_one, map_neg, map_one, t, x0]
      ring
    rw [show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, hcp]
    refine (nestedProdTower.remStep_eq_iff 0).mpr
      ⟨(by rw [degreeOf_delta_liftTPoly, nestedProdTower_e0]; norm_num),
        Ideal.mem_span_singleton.mpr ⟨-x0 ^ 4 + (1 - t) * x0 ^ 2 + (-3 * t ^ 2 + t), ?_⟩⟩
    have hl : liftTPoly 2 (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 3 + Polynomial.X ^ 2) =
        t ^ 4 - 3 * t ^ 3 + t ^ 2 := by
      simp [t, map_add, map_sub, map_mul, map_pow, map_ofNat]
    rw [hl, hE0]; ring
  rw [normRem_def, hstage0, toTPoly_liftTPoly]

/-- **Example following Remark `\label{rem:R(f)}` (failure of item 4 in the nested case)**:
`liftTPoly 2 (R(f)) ≠ N(∏ f(t, ±Δ₀, ±Δ₁))`. -/
theorem nestedProd_normRem_ne_normalForm_fullProd :
    liftTPoly 2 (nestedProdTower.normRem nestedProdF) ≠
      nestedProdTower.normalForm
        (∏ j : ∀ i : Fin 2, Fin (nestedProdTower.e i),
          nestedProdTower.multiConj (fun i ↦ (j i).1) nestedProdF) := by
  rw [nestedProd_normRem, nestedProd_normalForm_fullProd]; intro heq
  have hev := congrArg (aeval (TowerVar.elim (2 : ℂ) ![1, 0])) heq
  simp [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat] at hev; norm_num at hev

end NestedExample

end RadicalTower

end

end Papers.arxiv_2303_00368
