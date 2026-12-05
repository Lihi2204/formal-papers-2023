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

public import PaperLib.FieldTheory.IsAlgClosed.Nullstellensatz
public import PaperLib.RingTheory.Groebner.BlockElimination
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Carriers and Ideals for Radical Towers and Curve Parametrizations

This module introduces the canonical polynomial, tower, parametrization, and geometric locus
carriers for radical curve parametrizations over `ℂ` (`main.tex`):

- `TowerVar m`: variables `t, Δ₀, …, Δ_{m-1}` of `ℂ[t, Δ]`, ordered by the elimination
  lexicographic order `towerLex m` (`Δ_{m-1} > … > Δ₀ > t`).
- `IsRadicalTower` / `RadicalTower m`: radical tower `eᵢ > 0`, nonzero radicands
  `gᵢ ∈ ℂ[t, Δ₀, …, Δ_{i-1}]` with `deg_{Δⱼ}(gᵢ) < eⱼ` (`j < i`), defining polynomials
  `Eᵢ = Δᵢ^{eᵢ} - gᵢ`, and defining ideal `RadicalTower.ideal`.
- `liftTPoly` / `toTPoly`: the canonical inclusion `ℂ[t] →ₐ[ℂ] ℂ[t, Δ]` and evaluation section.
- `IsRadicalParam` / `RadicalParam T n`: radical parametrization `(p₁/q₁, …, pₙ/qₙ)` with `qⱼ ≠ 0`,
  image `XP`, Zariski closure `XPBar`, surjectivity `IsSurjective`, branch decomposition
  (`IsTowerBranch`, `branchEval`, `XP_eq_iUnion_branchImage`), incidence variety `DP`, intermediate
  closure `AP`, indetermination ideal `indetIdeal` (`Iᵢ(P)`), the Closure Theorem
  `XPBar_eq_zeroLocus_vanishingIdeal`, and the Geometric Extension Theorem
  `exists_mem_zeroLocus_extension`.

## Main declarations

* `Papers.«arxiv-2303.00368».TowerVar`, `Papers.«arxiv-2303.00368».towerLex`.
* `Papers.«arxiv-2303.00368».IsRadicalTower`, `Papers.«arxiv-2303.00368».RadicalTower`.
* `Papers.«arxiv-2303.00368».IsRadicalParam`, `Papers.«arxiv-2303.00368».RadicalParam`.
* `Papers.«arxiv-2303.00368».RadicalParam.XP`, `Papers.«arxiv-2303.00368».RadicalParam.XPBar`,
  `Papers.«arxiv-2303.00368».RadicalParam.IsSurjective`,
  `Papers.«arxiv-2303.00368».RadicalParam.DP`,
  `Papers.«arxiv-2303.00368».RadicalParam.AP`, `Papers.«arxiv-2303.00368».RadicalParam.indetIdeal`.
* `Papers.«arxiv-2303.00368».RadicalParam.DP_proj_eq_XP`,
  `Papers.«arxiv-2303.00368».RadicalParam.XPBar_eq_zeroLocus_vanishingIdeal`,
  `Papers.«arxiv-2303.00368».exists_mem_zeroLocus_extension`.

## Source correspondence

* Section 2 (`\label{sec:previos}`): `\label{eq:P}` (`RadicalParam`), `\label{def:sup}`
  (`RadicalParam.XP`, `RadicalParam.IsSurjective`), `\label{eq-DP}` (`RadicalParam.DP`,
  `RadicalParam.DP_proj_eq_XP`, `RadicalParam.XPBar`), Remark L204–206 (`IsTowerBranch`,
  `branchEval`, `XP_eq_iUnion_branchImage`), `\label{th:extension}`
  (`exists_mem_zeroLocus_extension`).
* Section 3 (`\label{sec-suff}`): `RadicalParam.AP`, `RadicalParam.indetIdeal`.
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial
open scoped MonomialOrder

/-! ### 1. Variables and the elimination monomial order -/

public section

/-- Variables `t, Δ₀, …, Δ_{m-1}` of the polynomial ring `ℂ[t, Δ]` attached to a radical
tower of height `m` (`0`-based indexing `0 ≤ i < m`). -/
inductive TowerVar (m : ℕ) : Type
  | t
  | delta (i : Fin m)
  deriving DecidableEq

namespace TowerVar

variable {m : ℕ}

/-- Evaluates variables of `TowerVar m` at base parameter `t₀` and radical values `δ : Fin m → α`.
-/
@[expose]
def elim {α : Type*} (t₀ : α) (δ : Fin m → α) : TowerVar m → α
  | .t => t₀
  | .delta i => δ i

@[simp]
theorem elim_t {α : Type*} (t₀ : α) (δ : Fin m → α) : elim t₀ δ .t = t₀ := rfl

@[simp]
theorem elim_delta {α : Type*} (t₀ : α) (δ : Fin m → α) (i : Fin m) :
    elim t₀ δ (.delta i) = δ i := rfl

/-- Bijection `TowerVar m ≃ Fin (m + 1)` ordering `Δ_{m-1} ↦ 0, …, Δ₀ ↦ m - 1, t ↦ m` so that
`MonomialOrder.lex` gives `Δ_{m-1} > … > Δ₀ > t`. -/
@[expose]
def toFinEquiv (m : ℕ) : TowerVar m ≃ Fin (m + 1) where
  toFun
    | .t => ⟨m, Nat.lt_succ_self m⟩
    | .delta i => ⟨m - 1 - i.1, by omega⟩
  invFun k :=
    if hk : k.1 < m then .delta ⟨m - 1 - k.1, by omega⟩ else .t
  left_inv v := by
    cases v with
    | t => simp
    | delta i =>
      dsimp only
      have hi : m - 1 - i.1 < m := by omega
      simp only [hi, dite_true]
      congr 1
      exact Fin.ext (by dsimp only; omega)
  right_inv k := by
    ext
    dsimp only
    by_cases hk : k.1 < m
    · simp only [hk, dite_true]
      omega
    · simp only [hk, dite_false]
      omega

instance instFintype (m : ℕ) : Fintype (TowerVar m) :=
  Fintype.ofEquiv (Fin (m + 1)) (toFinEquiv m).symm

@[simp]
theorem card (m : ℕ) : Fintype.card (TowerVar m) = m + 1 := by
  rw [Fintype.card_congr (toFinEquiv m), Fintype.card_fin]

@[simp]
theorem toFinEquiv_t (m : ℕ) : toFinEquiv m .t = ⟨m, Nat.lt_succ_self m⟩ := rfl

@[simp]
theorem toFinEquiv_delta (m : ℕ) (i : Fin m) :
    toFinEquiv m (.delta i) = ⟨m - 1 - i.1, by omega⟩ := rfl

end TowerVar

/-- Elimination lexicographical monomial order `Δ_{m-1} > … > Δ₀ > t` on `TowerVar m`. -/
@[expose]
noncomputable def towerLex (m : ℕ) : MonomialOrder (TowerVar m) where
  syn := Lex (Fin (m + 1) →₀ ℕ)
  toSyn := (Finsupp.domCongr (TowerVar.toFinEquiv m)).trans
    { toEquiv := toLex, map_add' := toLex_add }
  toSyn_monotone a b hab := by
    change toLex (a.equivMapDomain (TowerVar.toFinEquiv m)) ≤
      toLex (b.equivMapDomain (TowerVar.toFinEquiv m))
    exact Finsupp.toLex_monotone fun k ↦ by
      simpa [Finsupp.equivMapDomain_apply] using hab _

/-- Definitional specification of `towerLex`. -/
theorem towerLex_def (m : ℕ) (a : TowerVar m →₀ ℕ) :
    (towerLex m).toSyn a = toLex (a.equivMapDomain (TowerVar.toFinEquiv m)) :=
  rfl

theorem towerLex_lt_iff {m : ℕ} {a b : TowerVar m →₀ ℕ} :
    a ≺[towerLex m] b ↔
      toLex (a.equivMapDomain (TowerVar.toFinEquiv m)) <
        toLex (b.equivMapDomain (TowerVar.toFinEquiv m)) :=
  Iff.rfl

theorem towerLex_le_iff {m : ℕ} {a b : TowerVar m →₀ ℕ} :
    a ≼[towerLex m] b ↔
      toLex (a.equivMapDomain (TowerVar.toFinEquiv m)) ≤
        toLex (b.equivMapDomain (TowerVar.toFinEquiv m)) :=
  Iff.rfl

private lemma equivMapDomain_single {α β : Type*} (e : α ≃ β) (a : α) (n : ℕ) :
    (Finsupp.single a n).equivMapDomain e = Finsupp.single (e a) n := by
  ext b
  simp

theorem towerLex_single_t_lt_delta (m : ℕ) (i : Fin m) :
    Finsupp.single (TowerVar.t : TowerVar m) 1 ≺[towerLex m] Finsupp.single (.delta i) 1 := by
  rw [towerLex_lt_iff, equivMapDomain_single, equivMapDomain_single]
  refine ⟨⟨m - 1 - i.1, by omega⟩, fun j hj ↦ ?_, ?_⟩
  · have hj1 : j.1 < m - 1 - i.1 := hj
    have hj_ne1 : j ≠ ⟨m - 1 - i.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
    have hj_ne2 : j ≠ ⟨m, Nat.lt_succ_self m⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
    simp [hj_ne1, hj_ne2]
  · simp [Fin.ext_iff, show m - 1 - i.1 ≠ m by omega]

theorem towerLex_single_delta_lt_of_lt {m : ℕ} {i j : Fin m} (hij : i < j) :
    Finsupp.single (.delta i : TowerVar m) 1 ≺[towerLex m] Finsupp.single (.delta j) 1 := by
  rw [towerLex_lt_iff, equivMapDomain_single, equivMapDomain_single]
  refine ⟨⟨m - 1 - j.1, by omega⟩, fun k hk ↦ ?_, ?_⟩
  · have hk1 : k.1 < m - 1 - j.1 := hk
    have hk_ne1 : k ≠ ⟨m - 1 - i.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
    have hk_ne2 : k ≠ ⟨m - 1 - j.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp only; omega)
    simp [hk_ne1, hk_ne2]
  · have hne : (⟨m - 1 - j.1, by omega⟩ : Fin (m + 1)) ≠ ⟨m - 1 - i.1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp only; omega)
    simp [hne]

/-! ### 2. Radical towers and univariate polynomial lifting -/

/-- Inclusion `ℂ[t] →ₐ[ℂ] ℂ[t, Δ]` sending `Polynomial.X` to `X .t`. -/
@[expose]
noncomputable def liftTPoly (m : ℕ) : Polynomial ℂ →ₐ[ℂ] MvPolynomial (TowerVar m) ℂ :=
  Polynomial.aeval (X (.t : TowerVar m))

theorem liftTPoly_def (m : ℕ) (p : Polynomial ℂ) :
    liftTPoly m p = Polynomial.aeval (X (.t : TowerVar m)) p :=
  rfl

@[simp]
theorem liftTPoly_X (m : ℕ) : liftTPoly m Polynomial.X = X (.t : TowerVar m) := by
  simp [liftTPoly_def]

@[simp]
theorem liftTPoly_C (m : ℕ) (c : ℂ) : liftTPoly m (Polynomial.C c) = C c := by
  simp [liftTPoly_def]

/-- Evaluation projection `ℂ[t, Δ] →ₐ[ℂ] ℂ[t]` setting all `Δᵢ` to `0` and sending `X .t` to
`Polynomial.X`. -/
@[expose]
noncomputable def toTPoly (m : ℕ) : MvPolynomial (TowerVar m) ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun v ↦ match v with
    | .t => Polynomial.X
    | .delta _ => 0

theorem toTPoly_def (m : ℕ) (f : MvPolynomial (TowerVar m) ℂ) :
    toTPoly m f = aeval (fun v ↦ match v with | .t => Polynomial.X | .delta _ => 0) f :=
  rfl

theorem toTPoly_C (m : ℕ) (c : ℂ) : toTPoly m (C c) = Polynomial.C c := by
  simp

@[simp]
theorem toTPoly_X_t (m : ℕ) : toTPoly m (X (.t : TowerVar m)) = Polynomial.X := by
  rw [toTPoly_def, aeval_X]

@[simp]
theorem toTPoly_X_delta (m : ℕ) (i : Fin m) : toTPoly m (X (.delta i : TowerVar m)) = 0 := by
  rw [toTPoly_def, aeval_X]

@[simp]
theorem toTPoly_liftTPoly (m : ℕ) (p : Polynomial ℂ) : toTPoly m (liftTPoly m p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    simp [liftTPoly_def, toTPoly_def, Polynomial.C_mul_X_pow_eq_monomial]

theorem liftTPoly_injective (m : ℕ) : Function.Injective (liftTPoly m) :=
  Function.LeftInverse.injective (toTPoly_liftTPoly m)

@[simp]
theorem liftTPoly_eq_zero_iff (m : ℕ) (p : Polynomial ℂ) :
    liftTPoly m p = 0 ↔ p = 0 :=
  map_eq_zero_iff _ (liftTPoly_injective m)

@[simp]
theorem degreeOf_delta_liftTPoly (m : ℕ) (i : Fin m) (p : Polynomial ℂ) :
    (liftTPoly m p).degreeOf (.delta i) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le hp.le hq.le))
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, liftTPoly_C, liftTPoly_X]
    refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
    rw [degreeOf_C, zero_add]
    exact (degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X_of_ne (by simp), mul_zero])

/-- Defining predicate for a radical tower `(e, g)` of height `m`: `eᵢ > 0`, `gᵢ ≠ 0`,
`gᵢ ∈ ℂ[t, Δ₀, …, Δ_{i-1}]`, and `deg_{Δⱼ}(gᵢ) < eⱼ` for `j < i`. -/
@[expose]
def IsRadicalTower {m : ℕ} (e : Fin m → ℕ) (g : Fin m → MvPolynomial (TowerVar m) ℂ) : Prop :=
  (∀ i : Fin m, 0 < e i) ∧
  (∀ i : Fin m, g i ≠ 0) ∧
  (∀ i j : Fin m, i ≤ j → (g i).degreeOf (.delta j) = 0) ∧
  (∀ i j : Fin m, j < i → (g i).degreeOf (.delta j) < e j)

theorem isRadicalTower_def {m : ℕ} (e : Fin m → ℕ) (g : Fin m → MvPolynomial (TowerVar m) ℂ) :
    IsRadicalTower e g ↔
      (∀ i : Fin m, 0 < e i) ∧
      (∀ i : Fin m, g i ≠ 0) ∧
      (∀ i j : Fin m, i ≤ j → (g i).degreeOf (.delta j) = 0) ∧
      (∀ i j : Fin m, j < i → (g i).degreeOf (.delta j) < e j) :=
  Iff.rfl

/-- A radical tower `𝔽₀ ⊆ 𝔽₁ ⊆ … ⊆ 𝔽_m` over `ℂ(t)` presented by positive exponents `eᵢ` and
nonzero reduced radicands `gᵢ ∈ ℂ[t, Δ₀, …, Δ_{i-1}]`. -/
@[expose]
def RadicalTower (m : ℕ) : Type :=
  {eg : (Fin m → ℕ) × (Fin m → MvPolynomial (TowerVar m) ℂ) // IsRadicalTower eg.1 eg.2}

namespace RadicalTower

variable {m : ℕ}

/-- Constructs a `RadicalTower m` from exponents `e` and radicands `g` satisfying the radical tower
conditions. -/
@[expose]
def mk (e : Fin m → ℕ) (g : Fin m → MvPolynomial (TowerVar m) ℂ)
    (he : ∀ i : Fin m, 0 < e i) (hg : ∀ i : Fin m, g i ≠ 0)
    (hvars : ∀ i j : Fin m, i ≤ j → (g i).degreeOf (.delta j) = 0)
    (hdeg : ∀ i j : Fin m, j < i → (g i).degreeOf (.delta j) < e j) : RadicalTower m :=
  ⟨(e, g), he, hg, hvars, hdeg⟩

/-- Radical exponents `eᵢ > 0` for `i : Fin m`. -/
@[expose]
def e (T : RadicalTower m) : Fin m → ℕ := T.1.1

/-- Radicand polynomials `gᵢ ∈ ℂ[t, Δ₀, …, Δ_{i-1}]`. -/
@[expose]
def g (T : RadicalTower m) : Fin m → MvPolynomial (TowerVar m) ℂ := T.1.2

@[simp]
theorem mk_e (e : Fin m → ℕ) (g : Fin m → MvPolynomial (TowerVar m) ℂ)
    (he : ∀ i, 0 < e i) (hg : ∀ i, g i ≠ 0)
    (hvars : ∀ i j, i ≤ j → (g i).degreeOf (.delta j) = 0)
    (hdeg : ∀ i j, j < i → (g i).degreeOf (.delta j) < e j) :
    (mk e g he hg hvars hdeg).e = e := rfl

@[simp]
theorem mk_g (e : Fin m → ℕ) (g : Fin m → MvPolynomial (TowerVar m) ℂ)
    (he : ∀ i, 0 < e i) (hg : ∀ i, g i ≠ 0)
    (hvars : ∀ i j, i ≤ j → (g i).degreeOf (.delta j) = 0)
    (hdeg : ∀ i j, j < i → (g i).degreeOf (.delta j) < e j) :
    (mk e g he hg hvars hdeg).g = g := rfl

@[ext]
theorem ext {T₁ T₂ : RadicalTower m} (he : T₁.e = T₂.e) (hg : T₁.g = T₂.g) : T₁ = T₂ :=
  Subtype.ext (Prod.ext he hg)

theorem e_pos (T : RadicalTower m) (i : Fin m) : 0 < T.e i := T.2.1 i

theorem g_ne_zero (T : RadicalTower m) (i : Fin m) : T.g i ≠ 0 := T.2.2.1 i

theorem g_vars (T : RadicalTower m) (i j : Fin m) (hij : i ≤ j) :
    (T.g i).degreeOf (.delta j) = 0 := T.2.2.2.1 i j hij

theorem g_deg_lt (T : RadicalTower m) (i j : Fin m) (hij : j < i) :
    (T.g i).degreeOf (.delta j) < T.e j := T.2.2.2.2 i j hij

/-- Constructs an unnested radical tower from univariate nonzero radicands `gᵢ ∈ ℂ[t]`. -/
@[expose]
noncomputable def ofUnnested (e : Fin m → ℕ) (he : ∀ i, 0 < e i)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) : RadicalTower m :=
  mk e (fun i ↦ liftTPoly m (g i)) he
    (fun i ↦ mt (liftTPoly_eq_zero_iff m _).mp (hg i))
    (fun i j _ ↦ degreeOf_delta_liftTPoly m j (g i))
    (fun i j _ ↦ by rw [degreeOf_delta_liftTPoly]; exact he j)

@[simp]
theorem ofUnnested_e (e : Fin m → ℕ) (he : ∀ i, 0 < e i)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) :
    (ofUnnested e he g hg).e = e := rfl

@[simp]
theorem ofUnnested_g (e : Fin m → ℕ) (he : ∀ i, 0 < e i)
    (g : Fin m → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) (i : Fin m) :
    (ofUnnested e he g hg).g i = liftTPoly m (g i) := rfl

/-- Total tower index `e₀ * … * e_{m-1}`. -/
@[expose]
def eProd (T : RadicalTower m) : ℕ := ∏ i : Fin m, T.e i

theorem eProd_def (T : RadicalTower m) : T.eProd = ∏ i : Fin m, T.e i := rfl

theorem eProd_pos (T : RadicalTower m) : 0 < T.eProd :=
  Finset.prod_pos fun i _ ↦ T.e_pos i

/-- Defining polynomial `Eᵢ := Δᵢ^{eᵢ} - gᵢ(t, Δ₀, …, Δ_{i-1})` of the `i`-th radical step. -/
@[expose]
noncomputable def E (T : RadicalTower m) (i : Fin m) : MvPolynomial (TowerVar m) ℂ :=
  X (.delta i) ^ T.e i - T.g i

theorem E_def (T : RadicalTower m) (i : Fin m) : T.E i = X (.delta i) ^ T.e i - T.g i := rfl

/-- The defining ideal `⟨E₀, …, E_{m-1}⟩` of the radical tower in `ℂ[t, Δ]`. -/
@[expose]
noncomputable def ideal (T : RadicalTower m) : Ideal (MvPolynomial (TowerVar m) ℂ) :=
  Ideal.span (Set.range T.E)

theorem ideal_def (T : RadicalTower m) : T.ideal = Ideal.span (Set.range T.E) := rfl

theorem E_mem_ideal (T : RadicalTower m) (i : Fin m) : T.E i ∈ T.ideal :=
  Ideal.subset_span ⟨i, rfl⟩

end RadicalTower

/-! ### 3. Radical parametrizations, varieties, and branches -/

/-- Predicate defining valid denominators `(q₁, …, qₙ)` of a radical curve parametrization:
every denominator `qⱼ` is nonzero in `ℂ[t, Δ]`. -/
@[expose]
def IsRadicalParam {m n : ℕ} (q : Fin n → MvPolynomial (TowerVar m) ℂ) : Prop :=
  ∀ j : Fin n, q j ≠ 0

theorem isRadicalParam_def {m n : ℕ} (q : Fin n → MvPolynomial (TowerVar m) ℂ) :
    IsRadicalParam q ↔ ∀ j : Fin n, q j ≠ 0 :=
  Iff.rfl

/-- A radical curve parametrization `P(t, Δ) = (p₁/q₁, …, pₙ/qₙ)` over a radical tower `T`. -/
structure RadicalParam {m : ℕ} (T : RadicalTower m) (n : ℕ) : Type where
  mk_raw ::
  /-- Underlying numerator and denominator tuples with `qⱼ ≠ 0`. -/
  carrier :
    {pq : (Fin n → MvPolynomial (TowerVar m) ℂ) × (Fin n → MvPolynomial (TowerVar m) ℂ) //
      IsRadicalParam pq.2}

/-- Variable index for the incidence variety `DP ⊆ ℂ^{m+n+2}`, splitting `z` (`none`) from
`((t, Δ), x)` (`some`). -/
abbrev DPVar (m n : ℕ) : Type := Option (TowerVar m ⊕ Fin n)

/-- Variable index for the intermediate variety `AP ⊆ ℂ^{m+n+1}`, pairing `(t, Δ)` (`inl`) with
ambient curve coordinates `x` (`inr`). -/
abbrev APVar (m n : ℕ) : Type := TowerVar m ⊕ Fin n

namespace RadicalParam

variable {m n : ℕ} {T : RadicalTower m}

/-- Constructs a radical parametrization from numerator and denominator tuples with `qⱼ ≠ 0`. -/
@[expose]
def mk (p q : Fin n → MvPolynomial (TowerVar m) ℂ) (hq : ∀ j : Fin n, q j ≠ 0) :
    RadicalParam T n :=
  mk_raw ⟨(p, q), hq⟩

/-- Numerator polynomials `pⱼ(t, Δ)` of the parametrization. -/
@[expose]
def p (P : RadicalParam T n) : Fin n → MvPolynomial (TowerVar m) ℂ := P.carrier.1.1

/-- Denominator polynomials `qⱼ(t, Δ)` of the parametrization. -/
@[expose]
def q (P : RadicalParam T n) : Fin n → MvPolynomial (TowerVar m) ℂ := P.carrier.1.2

@[simp]
theorem mk_p (p q : Fin n → MvPolynomial (TowerVar m) ℂ) (hq : ∀ j, q j ≠ 0) :
    (mk p q hq : RadicalParam T n).p = p := rfl

@[simp]
theorem mk_q (p q : Fin n → MvPolynomial (TowerVar m) ℂ) (hq : ∀ j, q j ≠ 0) :
    (mk p q hq : RadicalParam T n).q = q := rfl

@[ext]
theorem ext {P₁ P₂ : RadicalParam T n} (hp : P₁.p = P₂.p) (hq : P₁.q = P₂.q) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr 1
  exact Subtype.ext (Prod.ext hp hq)

theorem q_ne_zero (P : RadicalParam T n) (j : Fin n) : P.q j ≠ 0 := P.carrier.2 j

/-- Evaluates a polynomial parametrization `(p, q)` at `(t₀, δ)` in `ℂ^n`. -/
@[expose]
noncomputable def evalAt (P : RadicalParam T n) (t₀ : ℂ) (δ : Fin m → ℂ) (j : Fin n) : ℂ :=
  aeval (TowerVar.elim t₀ δ) (P.p j) / aeval (TowerVar.elim t₀ δ) (P.q j)

theorem evalAt_def (P : RadicalParam T n) (t₀ : ℂ) (δ : Fin m → ℂ) (j : Fin n) :
    P.evalAt t₀ δ j =
      aeval (TowerVar.elim t₀ δ) (P.p j) / aeval (TowerVar.elim t₀ δ) (P.q j) := rfl

/-- The image `X(P) ⊆ ℂ^n` of well-defined specializations `(t, Δ)` solving `Eᵢ(t, Δ) = 0`
(Definition `\label{def:sup}`). -/
@[expose]
def XP (P : RadicalParam T n) : Set (Fin n → ℂ) :=
  {x : Fin n → ℂ | ∃ (t₀ : ℂ) (δ : Fin m → ℂ),
    (∀ i : Fin m, aeval (TowerVar.elim t₀ δ) (T.E i) = 0) ∧
    (∀ j : Fin n, aeval (TowerVar.elim t₀ δ) (P.q j) ≠ 0) ∧
    P.evalAt t₀ δ = x}

theorem XP_def (P : RadicalParam T n) :
    P.XP = {x : Fin n → ℂ | ∃ (t₀ : ℂ) (δ : Fin m → ℂ),
      (∀ i : Fin m, aeval (TowerVar.elim t₀ δ) (T.E i) = 0) ∧
      (∀ j : Fin n, aeval (TowerVar.elim t₀ δ) (P.q j) ≠ 0) ∧
      P.evalAt t₀ δ = x} := rfl

/-- The Zariski closure `\overline{X(P)} ⊆ ℂ^n`. -/
@[expose]
noncomputable def XPBar (P : RadicalParam T n) : Set (Fin n → ℂ) :=
  MvPolynomial.zariskiClosure ℂ P.XP

theorem XPBar_def (P : RadicalParam T n) : P.XPBar = MvPolynomial.zariskiClosure ℂ P.XP := rfl

theorem XP_subset_XPBar (P : RadicalParam T n) : P.XP ⊆ P.XPBar := by
  rw [XPBar_def]
  exact (MvPolynomial.zariskiClosure ℂ).le_closure P.XP

/-- A radical parametrization `P` is surjective (normal) iff `X(P)` is Zariski closed in `ℂ^n`
(Definition `\label{def:sup}`). -/
@[expose]
def IsSurjective (P : RadicalParam T n) : Prop :=
  @IsClosed (Fin n → ℂ) (MvPolynomial.relZariskiTopology ℂ ℂ (Fin n)) P.XP

theorem isSurjective_def (P : RadicalParam T n) :
    P.IsSurjective ↔
      @IsClosed (Fin n → ℂ) (MvPolynomial.relZariskiTopology ℂ ℂ (Fin n)) P.XP := Iff.rfl

theorem isSurjective_iff_XPBar_eq_XP (P : RadicalParam T n) :
    P.IsSurjective ↔ P.XPBar = P.XP := by
  rw [isSurjective_def, MvPolynomial.isClosed_relZariskiTopology_iff, XPBar_def,
    MvPolynomial.zariskiClosure_apply]

theorem isSurjective_of_XPBar_subset (P : RadicalParam T n) (h : P.XPBar ⊆ P.XP) :
    P.IsSurjective :=
  (isSurjective_iff_XPBar_eq_XP P).mpr (Set.Subset.antisymm h (XP_subset_XPBar P))

/-- A branch `(dom, δ)` of the tower `T` on a parameter domain `dom ⊆ ℂ` chooses radical values
`δ t : Fin m → ℂ` solving `T.E i = 0` at every `t ∈ dom` (Remark L204–206). -/
@[expose]
def IsTowerBranch (T : RadicalTower m) (dom : Set ℂ) (δ : ℂ → Fin m → ℂ) : Prop :=
  ∀ t₀ ∈ dom, ∀ i : Fin m, aeval (TowerVar.elim t₀ (δ t₀)) (T.E i) = 0

/-- Evaluates a branch function of `P` at `t₀ : ℂ` along radical choice `δ t₀`. -/
@[expose]
noncomputable def branchEval (P : RadicalParam T n) (δ : ℂ → Fin m → ℂ) (t₀ : ℂ) : Fin n → ℂ :=
  P.evalAt t₀ (δ t₀)

theorem XP_eq_iUnion_branchImage (P : RadicalParam T n) :
    P.XP = ⋃ b : {domδ : Set ℂ × (ℂ → Fin m → ℂ) // IsTowerBranch T domδ.1 domδ.2},
      P.branchEval b.1.2 ''
        {t₀ ∈ b.1.1 | ∀ j : Fin n, aeval (TowerVar.elim t₀ (b.1.2 t₀)) (P.q j) ≠ 0} := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Prod.exists, XP_def]
  constructor
  · rintro ⟨t₀, δ, hE, hq, rfl⟩
    refine ⟨{t₀}, fun _ ↦ δ, fun _ ht i ↦ ?_, t₀, ⟨rfl, hq⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp ht]
    exact hE i
  · rintro ⟨dom, δ, hbr, t₀, ⟨ht, hq⟩, rfl⟩
    exact ⟨t₀, δ t₀, hbr t₀ ht, hq, rfl⟩

/-- The least common multiple `lcm(q₁, …, qₙ)` in the UFD `ℂ[t, Δ]`. -/
@[expose]
noncomputable def towerLcm (P : RadicalParam T n) : MvPolynomial (TowerVar m) ℂ :=
  let _ : GCDMonoid (MvPolynomial (TowerVar m) ℂ) := UniqueFactorizationMonoid.toGCDMonoid _
  Fin.foldr n (fun j acc ↦ GCDMonoid.lcm (P.q j) acc) 1

theorem towerLcm_def (P : RadicalParam T n) :
    P.towerLcm =
      let _ : GCDMonoid (MvPolynomial (TowerVar m) ℂ) := UniqueFactorizationMonoid.toGCDMonoid _
      Fin.foldr n (fun j acc ↦ GCDMonoid.lcm (P.q j) acc) 1 := rfl

private lemma dvd_foldr_lcm {α : Type*} [CommRing α] [GCDMonoid α] :
    ∀ {k : ℕ} (q : Fin k → α) (j : Fin k), q j ∣ Fin.foldr k (fun i acc ↦ GCDMonoid.lcm (q i) acc) 1
  | 0, _, j => Fin.elim0 j
  | k + 1, q, j => by
    rw [Fin.foldr_succ]
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · exact dvd_lcm_left _ _
    · exact (dvd_foldr_lcm (fun i ↦ q i.succ) j').trans (dvd_lcm_right _ _)

private lemma foldr_lcm_dvd_prod {α : Type*} [CommRing α] [GCDMonoid α] :
    ∀ {k : ℕ} (q : Fin k → α),
      Fin.foldr k (fun i acc ↦ GCDMonoid.lcm (q i) acc) 1 ∣ ∏ i : Fin k, q i
  | 0, _ => by simp
  | k + 1, q => by
    rw [Fin.foldr_succ, Fin.prod_univ_succ]
    refine lcm_dvd (dvd_mul_of_dvd_left dvd_rfl _) ?_
    exact (foldr_lcm_dvd_prod (fun i ↦ q i.succ)).trans (dvd_mul_of_dvd_right dvd_rfl _)

theorem dvd_towerLcm (P : RadicalParam T n) (j : Fin n) : P.q j ∣ P.towerLcm := by
  rw [towerLcm_def]
  let _ : GCDMonoid (MvPolynomial (TowerVar m) ℂ) := UniqueFactorizationMonoid.toGCDMonoid _
  exact dvd_foldr_lcm P.q j

theorem towerLcm_dvd_prod (P : RadicalParam T n) : P.towerLcm ∣ ∏ j : Fin n, P.q j := by
  rw [towerLcm_def]
  let _ : GCDMonoid (MvPolynomial (TowerVar m) ℂ) := UniqueFactorizationMonoid.toGCDMonoid _
  exact foldr_lcm_dvd_prod P.q

theorem towerLcm_ne_zero (P : RadicalParam T n) : P.towerLcm ≠ 0 := by
  intro h0
  have hdvd : (0 : MvPolynomial (TowerVar m) ℂ) ∣ ∏ j : Fin n, P.q j := h0 ▸ P.towerLcm_dvd_prod
  rw [zero_dvd_iff] at hdvd
  exact (Finset.prod_ne_zero_iff.2 fun j _ ↦ P.q_ne_zero j) hdvd

theorem aeval_towerLcm_ne_zero_iff (P : RadicalParam T n) (v : TowerVar m → ℂ) :
    aeval v P.towerLcm ≠ 0 ↔ ∀ j : Fin n, aeval v (P.q j) ≠ 0 := by
  constructor
  · intro hlcm j hqj
    obtain ⟨u, hu⟩ := P.dvd_towerLcm j
    apply hlcm
    rw [hu, map_mul, hqj, zero_mul]
  · intro hq h0
    obtain ⟨u, hu⟩ := P.towerLcm_dvd_prod
    have hp0 : aeval v (∏ j : Fin n, P.q j) = 0 := by rw [hu, map_mul, h0, zero_mul]
    rw [map_prod, Finset.prod_eq_zero_iff] at hp0
    obtain ⟨j, -, hqj⟩ := hp0
    exact hq j hqj

/-- Defining ideal of the incidence variety `DP` in `ℂ[z, t, Δ, x]`: generated by `Eᵢ`,
`pⱼ - xⱼ qⱼ`, and `z · lcm(q₁, …, qₙ) - 1`. -/
@[expose]
noncomputable def dpIdeal (P : RadicalParam T n) : Ideal (MvPolynomial (DPVar m n) ℂ) :=
  Ideal.span (insert
    (X none * rename (Option.some ∘ Sum.inl) P.towerLcm - 1)
    ((rename (Option.some ∘ Sum.inl) '' Set.range T.E) ∪
      Set.range fun j : Fin n ↦
        rename (Option.some ∘ Sum.inl) (P.p j) -
          X (Option.some (Sum.inr j)) * rename (Option.some ∘ Sum.inl) (P.q j)))

theorem dpIdeal_def (P : RadicalParam T n) :
    P.dpIdeal = Ideal.span (insert
      (X none * rename (Option.some ∘ Sum.inl) P.towerLcm - 1)
      ((rename (Option.some ∘ Sum.inl) '' Set.range T.E) ∪
        Set.range fun j : Fin n ↦
          rename (Option.some ∘ Sum.inl) (P.p j) -
            X (Option.some (Sum.inr j)) * rename (Option.some ∘ Sum.inl) (P.q j))) := rfl

/-- The incidence variety `DP ⊆ ℂ^{m+n+2}` (equation `\label{eq-DP}`). -/
@[expose]
noncomputable def DP (P : RadicalParam T n) : Set (DPVar m n → ℂ) :=
  MvPolynomial.zeroLocus ℂ P.dpIdeal

theorem DP_def (P : RadicalParam T n) : P.DP = MvPolynomial.zeroLocus ℂ P.dpIdeal := rfl

theorem mem_DP_iff (P : RadicalParam T n) (pt : DPVar m n → ℂ) :
    pt ∈ P.DP ↔
      pt none * aeval (fun v ↦ pt (Option.some (Sum.inl v))) P.towerLcm - 1 = 0 ∧
      (∀ i : Fin m, aeval (fun v ↦ pt (Option.some (Sum.inl v))) (T.E i) = 0) ∧
      (∀ j : Fin n, aeval (fun v ↦ pt (Option.some (Sum.inl v))) (P.p j) -
        pt (Option.some (Sum.inr j)) *
          aeval (fun v ↦ pt (Option.some (Sum.inl v))) (P.q j) = 0) := by
  rw [DP_def, dpIdeal_def, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq]
  simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range]
  have hren (f : MvPolynomial (TowerVar m) ℂ) :
      aeval pt (rename (Option.some ∘ Sum.inl) f) =
        aeval (fun v ↦ pt (Option.some (Sum.inl v))) f := by
    rw [aeval_rename]
    rfl
  constructor
  · intro h
    refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · have h0 := h _ (Or.inl rfl)
      rwa [map_sub, map_one, map_mul, aeval_X, hren] at h0
    · have h0 := h _ (Or.inr (Or.inl ⟨T.E i, ⟨i, rfl⟩, rfl⟩))
      rwa [hren] at h0
    · have h0 := h _ (Or.inr (Or.inr ⟨j, rfl⟩))
      rwa [map_sub, map_mul, aeval_X, hren, hren] at h0
  · rintro ⟨hz, hE, hpq⟩ f (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩ | ⟨j, rfl⟩)
    · rwa [map_sub, map_one, map_mul, aeval_X, hren]
    · rw [hren]
      exact hE i
    · rw [map_sub, map_mul, aeval_X, hren, hren]
      exact hpq j

/-- Projection of `DP` onto the `x`-coordinates equals `X(P)` (`\label{eq-DP}`). -/
theorem DP_proj_eq_XP (P : RadicalParam T n) :
    (fun pt : DPVar m n → ℂ ↦ fun j ↦ pt (Option.some (Sum.inr j))) '' P.DP = P.XP := by
  ext x
  rw [XP_def]
  constructor
  · rintro ⟨pt, hpt, rfl⟩
    rw [mem_DP_iff] at hpt
    rcases hpt with ⟨hz, hE, hpq⟩
    have hlcm : aeval (fun v ↦ pt (Option.some (Sum.inl v))) P.towerLcm ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_sub] at hz
      exact one_ne_zero (neg_eq_zero.mp hz)
    have hq : ∀ j, aeval (fun v ↦ pt (Option.some (Sum.inl v))) (P.q j) ≠ 0 :=
      (P.aeval_towerLcm_ne_zero_iff _).mp hlcm
    have hv : TowerVar.elim (pt (Option.some (Sum.inl .t)))
        (fun i ↦ pt (Option.some (Sum.inl (.delta i)))) =
        fun v ↦ pt (Option.some (Sum.inl v)) := by
      funext v; cases v <;> rfl
    refine ⟨pt (Option.some (Sum.inl .t)),
      fun i ↦ pt (Option.some (Sum.inl (.delta i))), ?_, ?_, ?_⟩
    · intro i
      rw [hv]
      exact hE i
    · intro j
      rw [hv]
      exact hq j
    · funext j
      rw [evalAt_def, hv, div_eq_iff (hq j)]
      exact sub_eq_zero.mp (hpq j)
  · rintro ⟨t₀, δ, hE, hq, rfl⟩
    have hlcm : aeval (TowerVar.elim t₀ δ) P.towerLcm ≠ 0 :=
      (P.aeval_towerLcm_ne_zero_iff _).mpr hq
    let pt : DPVar m n → ℂ := Option.elim' (aeval (TowerVar.elim t₀ δ) P.towerLcm)⁻¹
      (Sum.elim (TowerVar.elim t₀ δ) (P.evalAt t₀ δ))
    refine ⟨pt, (P.mem_DP_iff pt).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · change (aeval (TowerVar.elim t₀ δ) P.towerLcm)⁻¹ *
        aeval (TowerVar.elim t₀ δ) P.towerLcm - 1 = 0
      rw [inv_mul_cancel₀ hlcm, sub_self]
    · simpa [pt] using hE
    · intro j
      change aeval (TowerVar.elim t₀ δ) (P.p j) -
        P.evalAt t₀ δ j * aeval (TowerVar.elim t₀ δ) (P.q j) = 0
      rw [evalAt_def, div_mul_cancel₀ _ (hq j), sub_self]
    · funext j
      rfl

/-- The intermediate Zariski closure `AP := \overline{π_z(DP)} ⊆ ℂ^{m+n+1}` (Section 3). -/
@[expose]
noncomputable def AP (P : RadicalParam T n) : Set (APVar m n → ℂ) :=
  MvPolynomial.zariskiClosure ℂ
    ((fun pt : DPVar m n → ℂ ↦ fun v : APVar m n ↦ pt (Option.some v)) '' P.DP)

theorem AP_def (P : RadicalParam T n) :
    P.AP = MvPolynomial.zariskiClosure ℂ
      ((fun pt : DPVar m n → ℂ ↦ fun v : APVar m n ↦ pt (Option.some v)) '' P.DP) := rfl

/-- Generic Closure Theorem identity: the `k`-vanishing ideal of a coordinate projection equals the
contraction of `vanishingIdeal k S`. -/
theorem vanishingIdeal_image_comp_eq_comap {k K σ τ : Type*} [Field k] [Field K] [Algebra k K]
    (f : τ → σ) (S : Set (σ → K)) :
    MvPolynomial.vanishingIdeal k ((fun x : σ → K ↦ x ∘ f) '' S) =
      (MvPolynomial.vanishingIdeal k S).comap (MvPolynomial.rename f) := by
  ext g
  simp only [MvPolynomial.mem_vanishingIdeal_iff, Ideal.mem_comap, Set.forall_mem_image]
  refine forall₂_congr fun x _ ↦ ?_
  rw [MvPolynomial.aeval_rename]

/-- **Closure Theorem**: `\overline{X(P)} = V(I(DP) ∩ ℂ[x])` (Section 2, L225). -/
theorem XPBar_eq_zeroLocus_vanishingIdeal (P : RadicalParam T n) :
    P.XPBar = MvPolynomial.zeroLocus ℂ
      ((MvPolynomial.vanishingIdeal ℂ P.DP).comap (rename (Option.some ∘ Sum.inr))) := by
  rw [XPBar_def, ← P.DP_proj_eq_XP, MvPolynomial.zariskiClosure_apply]
  congr 1
  exact vanishingIdeal_image_comp_eq_comap (Option.some ∘ Sum.inr) P.DP

/-- `AP = V(I(DP) ∩ ℂ[t, Δ, x])`. -/
theorem AP_eq_zeroLocus_comap (P : RadicalParam T n) :
    P.AP = MvPolynomial.zeroLocus ℂ
      ((MvPolynomial.vanishingIdeal ℂ P.DP).comap (rename Option.some)) := by
  rw [AP_def, MvPolynomial.zariskiClosure_apply]
  congr 1
  exact vanishingIdeal_image_comp_eq_comap Option.some P.DP

/-- The vanishing ideal `I(AP)` coincides with `I(DP) ∩ ℂ[t, Δ, x]`. -/
theorem vanishingIdeal_AP_eq_comap (P : RadicalParam T n) :
    MvPolynomial.vanishingIdeal ℂ P.AP =
      (MvPolynomial.vanishingIdeal ℂ P.DP).comap (rename Option.some) := by
  rw [AP_def, MvPolynomial.vanishingIdeal_zariskiClosure]
  exact vanishingIdeal_image_comp_eq_comap Option.some P.DP

/-- The projection of `AP` onto the ambient `x`-coordinates in `ℂ^n`. -/
@[expose]
noncomputable def projAP (P : RadicalParam T n) : Set (Fin n → ℂ) :=
  (fun pt : APVar m n → ℂ ↦ fun j ↦ pt (Sum.inr j)) '' P.AP

theorem projAP_def (P : RadicalParam T n) :
    P.projAP = (fun pt : APVar m n → ℂ ↦ fun j ↦ pt (Sum.inr j)) '' P.AP := rfl

theorem XP_subset_projAP (P : RadicalParam T n) : P.XP ⊆ P.projAP := by
  intro x hx
  rw [← P.DP_proj_eq_XP] at hx
  obtain ⟨pt, hpt, rfl⟩ := hx
  refine ⟨fun v ↦ pt (Option.some v), ?_, rfl⟩
  rw [AP_def]
  exact (MvPolynomial.zariskiClosure ℂ).le_closure _ ⟨pt, hpt, rfl⟩

theorem projAP_subset_XPBar (P : RadicalParam T n) : P.projAP ⊆ P.XPBar := by
  rintro x ⟨pt, hpt, rfl⟩
  rw [P.XPBar_eq_zeroLocus_vanishingIdeal, MvPolynomial.mem_zeroLocus_iff]
  intro f hf
  rw [Ideal.mem_comap] at hf
  have hmem : rename Sum.inr f ∈ MvPolynomial.vanishingIdeal ℂ P.AP := by
    rw [P.vanishingIdeal_AP_eq_comap, Ideal.mem_comap, rename_rename]
    exact hf
  have h0 := (MvPolynomial.mem_vanishingIdeal_iff.1 hmem) pt hpt
  rw [aeval_rename] at h0
  exact h0

/-- The set of missing points `\overline{X(P)} \setminus X(P)` (Sections 2 and 5). -/
@[expose]
noncomputable def missingPoints (P : RadicalParam T n) : Set (Fin n → ℂ) :=
  P.XPBar \ P.XP

theorem missingPoints_def (P : RadicalParam T n) : P.missingPoints = P.XPBar \ P.XP := rfl

theorem isSurjective_iff_missingPoints_eq_empty (P : RadicalParam T n) :
    P.IsSurjective ↔ P.missingPoints = ∅ := by
  rw [isSurjective_iff_XPBar_eq_XP, missingPoints_def, Set.sdiff_eq_empty]
  exact ⟨fun h ↦ h.le, fun h ↦ Set.Subset.antisymm h (XP_subset_XPBar P)⟩

/-- The indetermination ideal `Iᵢ(P) := ⟨E₀, …, E_{m-1}, pᵢ, qᵢ⟩` of the `i`-th component of
`P` (`\label{th:main}`, item (2)). -/
@[expose]
noncomputable def indetIdeal (P : RadicalParam T n) (i : Fin n) :
    Ideal (MvPolynomial (TowerVar m) ℂ) :=
  T.ideal ⊔ Ideal.span {P.p i, P.q i}

theorem indetIdeal_def (P : RadicalParam T n) (i : Fin n) :
    P.indetIdeal i = T.ideal ⊔ Ideal.span {P.p i, P.q i} := rfl

theorem indetIdeal_eq_span_insert (P : RadicalParam T n) (i : Fin n) :
    P.indetIdeal i = Ideal.span (insert (P.p i) (insert (P.q i) (Set.range T.E))) := by
  rw [indetIdeal_def, T.ideal_def, ← Ideal.span_union, Set.union_comm]
  congr 1
  ext f
  simp [Set.mem_insert_iff, Set.mem_union, or_assoc]

/-- **Extension Theorem** (`\label{th:extension}`): specializes
`MvPolynomial.exists_mem_zeroLocus_option_of_leadingCoeff_ne_zero` to ideals in
`ℂ[x₀, x₁, …, x_{n-1}]` (`Option (Fin m) → ℂ`). -/
theorem exists_mem_zeroLocus_extension {k : ℕ}
    {I : Ideal (MvPolynomial (Option (Fin k)) ℂ)} {a : Fin k → ℂ}
    (ha : a ∈ MvPolynomial.zeroLocus ℂ (I.comap (rename Option.some)))
    {f : MvPolynomial (Option (Fin k)) ℂ} (hfI : f ∈ I)
    (hlead : aeval a (optionEquivLeft ℂ (Fin k) f).leadingCoeff ≠ 0) :
    ∃ a₀ : ℂ, Option.elim' a₀ a ∈ MvPolynomial.zeroLocus ℂ I :=
  MvPolynomial.exists_mem_zeroLocus_option_of_leadingCoeff_ne_zero ha hfI hlead

end RadicalParam

end

end Papers.arxiv_2303_00368
