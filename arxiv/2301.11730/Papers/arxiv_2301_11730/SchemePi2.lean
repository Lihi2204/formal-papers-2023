module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Kruglik, Son Hoang Dau, Han Mao
   Kiah, Huaxiong Wang, "Two-Server Private Information Retrieval with Optimized Download Rate
   and Result Verification", arXiv:2301.11730 (v3), https://arxiv.org/abs/2301.11730v3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11730.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fin.Basic

/-!
# Scheme $\Pi_2$: Computational Publicly Verifiable Two-Server PIR (`arXiv:2301.11730v3`)

This module formalizes Section 3.2 (Scheme $\Pi_2$ and Theorem 2) of
Kruglik–Dau–Kiah–Wang (`arXiv:2301.11730v3`) under standard Lean axioms.

## Main declarations

- `zmodPow`, `zmodPow_zero`, `zmodPow_add`, `zmodPow_mul`, `zmodPow_injective_of_orderOf`:
  group exponentiation by `ZMod p` in a group with `h ^ p = 1` or `orderOf g = p`.
- `groupVecPow`, `groupVecPow_add`, `groupVecPow_smul`, `groupVecPow_zmodPow`:
  coordinatewise group exponentiation by extension-field elements in a `ZMod p`-basis.
- `schemePi2`, `schemePi2_isCorrect`, `schemePi2_isPrivate`, `pi2_downloadRate`:
  Scheme $\Pi_2$, its correctness, information-theoretic privacy, and download rate $1/4$.
- `dlogReductionPi2`, `schemePi2_expPubV_le_dlogAdvantage`, `schemePi2_isNegligible_of_dlog`:
  explicit black-box discrete-logarithm reduction and concrete/asymptotic Theorem 2.
- `pi2ExampleGen`, `pi2Example_sanity`:
  concrete non-vacuity instantiation on $p = 5$, $\mathbb{G} = (\mathbb{Z}/11\mathbb{Z})^\times$,
  $g = 3$, $F = \mathbb{Z}/5\mathbb{Z}$, $m = 2$, $u_1 = 1$, $u_2 = 2$.

## Source correspondence

- `full_version.tex`, Section 3.2 (`arXiv:2301.11730v3`),
  lines 387–476 (Scheme $\Pi_2$, eqs. (7)–(9), and Theorem 2).

## Formalization Notes

- In the proof of Theorem 2 (`full_version.tex`, line 475), the paper writes
  $\mathrm{v} = \frac{a\Delta_0}{a\Delta_1} = \frac{\Delta_0}{\Delta_1}$ (and refers to
  $\mathrm{EXP}_{\mathcal{A},\Pi_1}^{\mathrm{PriV}}$ instead of
  $\mathrm{EXP}_{\mathcal{A},\Pi_2}^{\mathrm{PubV}}$). From
  $(g^{\mathrm{v}})^{a\Delta_0} = g^{a\Delta_1}$ with $a\Delta_0 \neq 0$, the discrete logarithm
  is $\mathrm{v} = \Delta_1 / \Delta_0$ (in each coordinate where $\Delta_0$ is nonzero).
  `dlogReductionPi2` implements the corrected quotient `B.repr Δ₁ l * (B.repr Δ₀ l)⁻¹`.
-/

public section

namespace Papers.arxiv_2301_11730

open scoped ENNReal

/-! ### Group Exponentiation by `ZMod p` and Basis Coordinates -/

private theorem pow_mod_of_pow_eq_one {G : Type*} [Monoid G] {h : G} {p : ℕ}
    (hp : h ^ p = 1) (n : ℕ) : h ^ (n % p) = h ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, hp, one_pow, one_mul]

/-- Group exponentiation $h^c$ by an exponent $c \in \mathbb{Z}/p\mathbb{Z}$, realized via the
canonical representative `c.val : ℕ`. -/
def zmodPow {G : Type*} [Group G] {p : ℕ} (h : G) (c : ZMod p) : G :=
  h ^ c.val

theorem zmodPow_def {G : Type*} [Group G] {p : ℕ} (h : G) (c : ZMod p) :
    zmodPow h c = h ^ c.val := by
  rfl

@[simp]
theorem zmodPow_zero {G : Type*} [Group G] {p : ℕ} (h : G) :
    zmodPow h (0 : ZMod p) = 1 := by
  simp [zmodPow]

theorem zmodPow_pow_eq_one {G : Type*} [Group G] {p : ℕ} {h : G}
    (hp : h ^ p = 1) (c : ZMod p) : (zmodPow h c) ^ p = 1 := by
  rw [zmodPow, ← pow_mul, mul_comm, pow_mul, hp, one_pow]

theorem zmodPow_add {G : Type*} [Group G] {p : ℕ} [NeZero p] {h : G}
    (hp : h ^ p = 1) (c₁ c₂ : ZMod p) :
    zmodPow h (c₁ + c₂) = zmodPow h c₁ * zmodPow h c₂ := by
  rw [zmodPow, zmodPow, zmodPow, ZMod.val_add, pow_mod_of_pow_eq_one hp, pow_add]

theorem zmodPow_mul {G : Type*} [Group G] {p : ℕ} {h : G}
    (hp : h ^ p = 1) (c₁ c₂ : ZMod p) :
    zmodPow (zmodPow h c₁) c₂ = zmodPow h (c₁ * c₂) := by
  rw [zmodPow, zmodPow, zmodPow, ← pow_mul, ZMod.val_mul, pow_mod_of_pow_eq_one hp]

/-- When `g` has exact order `p`, exponentiation `c ↦ zmodPow g c` is injective on `ZMod p`. -/
theorem zmodPow_injective_of_orderOf {G : Type*} [Group G] {p : ℕ} [NeZero p] {g : G}
    (hg : orderOf g = p) : Function.Injective (zmodPow g : ZMod p → G) := by
  intro c₁ c₂ hEq
  rw [zmodPow, zmodPow, pow_eq_pow_iff_modEq, hg] at hEq
  have h1 : c₁.val % p = c₁.val := Nat.mod_eq_of_lt (ZMod.val_lt c₁)
  have h2 : c₂.val % p = c₂.val := Nat.mod_eq_of_lt (ZMod.val_lt c₂)
  have hval : c₁.val = c₂.val := by
    rw [← h1, ← h2]
    exact hEq
  exact ZMod.val_injective p hval

/-- Coordinatewise group exponentiation by an extension-field element `y : F` expressed in a
`ZMod p`-basis `B` of `F`: coordinate `l` is `h ^ (B.repr y l).val`. -/
def groupVecPow {p t : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] (h : G) (y : F) : Fin t → G :=
  fun l ↦ zmodPow h (B.repr y l)

theorem groupVecPow_def {p t : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] (h : G) (y : F) :
    groupVecPow B h y = fun l ↦ zmodPow h (B.repr y l) := by
  rfl

@[simp]
theorem groupVecPow_apply {p t : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] (h : G) (y : F) (l : Fin t) :
    groupVecPow B h y l = zmodPow h (B.repr y l) := by
  rfl

theorem groupVecPow_add {p t : ℕ} [NeZero p] {F : Type*} [Field F] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] {h : G}
    (hp : h ^ p = 1) (y₁ y₂ : F) (l : Fin t) :
    groupVecPow B h (y₁ + y₂) l = groupVecPow B h y₁ l * groupVecPow B h y₂ l := by
  simp only [groupVecPow_apply, map_add, Finsupp.add_apply]
  exact zmodPow_add hp _ _

theorem groupVecPow_smul {p t : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] {h : G}
    (hp : h ^ p = 1) (c : ZMod p) (y : F) (l : Fin t) :
    groupVecPow B h (c • y) l = groupVecPow B (zmodPow h c) y l := by
  simp only [groupVecPow_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact (zmodPow_mul hp c (B.repr y l)).symm

/-- For `vk = zmodPow g v`, coordinatewise exponentiation satisfies
$(g^v)^A = g^{v \cdot A}$ (eq. (9) in Section 3.2). -/
theorem groupVecPow_zmodPow {p t : ℕ} {F : Type*} [Field F] [Algebra (ZMod p) F]
    (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] {g : G}
    (hg : g ^ p = 1) (v : ZMod p) (y : F) :
    groupVecPow B (zmodPow g v) y = groupVecPow B g (v • y) := by
  funext l
  exact (groupVecPow_smul B hg v y l).symm

/-- For `F = ZMod p` with the singleton basis `Module.Basis.singleton (Fin 1) (ZMod p)`,
`groupVecPow` reduces literally to scalar group exponentiation `zmodPow h y`. -/
theorem groupVecPow_singleton {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] (h : G) (y : ZMod p) :
    groupVecPow (Module.Basis.singleton (Fin 1) (ZMod p)) h y 0 = zmodPow h y := by
  simp [groupVecPow_apply]

/-! ### Scheme $\Pi_2$ (Section 3.2) -/

/-- Scheme $\Pi_2$ (Section 3.2): computational publicly verifiable two-server PIR scheme over an
extension field `F` of `ZMod p` with basis `B`, using a prime-order group `G` with generator `g`
and public verification key `vk = g ^ v`. -/
noncomputable def schemePi2 (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    {t : ℕ} (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] (g : G) (m : ℕ)
    (u₁ u₂ : (ZMod p)ˣ) :
    TwoServerVerifiablePIR F m G ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit
      (ZMod p × ZMod p) (F × F) where
  queriesGen i :=
    (PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map fun s ↦
      (zmodPow g (s.1 : ZMod p),
        (shamirQuery i s.2.1 (u₁ : ZMod p),
          scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u₁ : ZMod p)),
        (shamirQuery i s.2.1 (u₂ : ZMod p),
          scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u₂ : ZMod p)),
        (), ((u₁ : ZMod p), (u₂ : ZMod p)))
  answerGen _ σ x _ := (innerProd σ.1 x, innerProd σ.2 x)
  verify _ vk π₁ π₂ auxV :=
    let a := reconCoeffA auxV.1 auxV.2
    let b := reconCoeffB auxV.1 auxV.2
    let A := a • π₁.1 + b • π₂.1
    let V := a • π₁.2 + b • π₂.2
    @ite _ (groupVecPow B vk A = groupVecPow B g V) (Classical.propDecidable _) (some A) none

theorem schemePi2_queriesGen_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] {t : ℕ} (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G]
    (g : G) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (i : Fin m) :
    (schemePi2 p F B g m u₁ u₂).queriesGen i =
      (PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map fun s ↦
        (zmodPow g (s.1 : ZMod p),
          (shamirQuery i s.2.1 (u₁ : ZMod p),
            scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u₁ : ZMod p)),
          (shamirQuery i s.2.1 (u₂ : ZMod p),
            scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u₂ : ZMod p)),
          (), ((u₁ : ZMod p), (u₂ : ZMod p))) := by
  rfl

@[simp]
theorem schemePi2_answerGen_apply (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] {t : ℕ} (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G]
    (g : G) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (j : Fin 2)
    (σ : (Fin m → ZMod p) × (Fin m → ZMod p)) (x : Fin m → F) (auxA : Unit) :
    (schemePi2 p F B g m u₁ u₂).answerGen j σ x auxA = (innerProd σ.1 x, innerProd σ.2 x) := by
  rfl

theorem schemePi2_verify_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    {t : ℕ} (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] (g : G) (m : ℕ)
    (u₁ u₂ : (ZMod p)ˣ) (i : Fin m) (vk : G) (π₁ π₂ : F × F) (auxV : ZMod p × ZMod p) :
    (schemePi2 p F B g m u₁ u₂).verify i vk π₁ π₂ auxV =
      let a := reconCoeffA auxV.1 auxV.2
      let b := reconCoeffB auxV.1 auxV.2
      let A := a • π₁.1 + b • π₂.1
      let V := a • π₁.2 + b • π₂.2
      @ite _ (groupVecPow B vk A = groupVecPow B g V) (Classical.propDecidable _)
        (some A) none := by
  rfl

/-- Correctness of Scheme $\Pi_2$: for distinct evaluation points `u₁ ≠ u₂` and `g ^ p = 1`,
honest server answers always pass the verification check and reconstruct `x i`. -/
theorem schemePi2_isCorrect (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    {t : ℕ} (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] (g : G) (m : ℕ)
    {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂) (hg : g ^ p = 1) :
    (schemePi2 p F B g m u₁ u₂).IsCorrect := by
  rw [TwoServerVerifiablePIR.isCorrect_iff]
  intro i x out hout
  rw [schemePi2_queriesGen_def, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨⟨v, r, r_v⟩, -, rfl⟩
  have hu' : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  rw [schemePi2_verify_def, schemePi2_answerGen_apply, schemePi2_answerGen_apply]
  dsimp only
  rw [recon_shamirQuery hu' i r x, recon_scaledShamirQuery hu' (v : ZMod p) i r_v x,
    groupVecPow_zmodPow B hg (v : ZMod p) (x i)]
  simp

private def pi2FiberEquiv (p : ℕ) [Fact p.Prime] (m : ℕ) (i : Fin m)
    (u : (ZMod p)ˣ) (v : (ZMod p)ˣ) :
    ((Fin m → ZMod p) × (Fin m → ZMod p)) ≃ ((Fin m → ZMod p) × (Fin m → ZMod p)) where
  toFun p' :=
    (shamirQuery i p'.1 (u : ZMod p), scaledShamirQuery (v : ZMod p) i p'.2 (u : ZMod p))
  invFun q :=
    (fun k ↦ (u : ZMod p)⁻¹ * (q.1 k - if k = i then 1 else 0),
     fun k ↦ (u : ZMod p)⁻¹ * (q.2 k - if k = i then (v : ZMod p) else 0))
  left_inv p' := by
    ext k
    · simp only [shamirQuery_apply, add_sub_cancel_left]
      exact inv_mul_cancel_left₀ u.ne_zero _
    · simp only [scaledShamirQuery_apply, add_sub_cancel_left]
      exact inv_mul_cancel_left₀ u.ne_zero _
  right_inv q := by
    ext k
    · simp only [shamirQuery_apply, mul_inv_cancel_left₀ u.ne_zero, add_sub_cancel]
    · simp only [scaledShamirQuery_apply, mul_inv_cancel_left₀ u.ne_zero, add_sub_cancel]

private lemma map_uniform_pi2_v_query (p : ℕ) [Fact p.Prime] (m : ℕ) (i : Fin m)
    (u : (ZMod p)ˣ) :
    (PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map
        (fun s ↦ (s.1, (shamirQuery i s.2.1 (u : ZMod p),
          scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u : ZMod p)))) =
      PMF.uniformFintype ((ZMod p)ˣ × ((Fin m → ZMod p) × (Fin m → ZMod p))) :=
  map_uniformFintype_fiberEquiv (pi2FiberEquiv p m i u)

private lemma map_snd_uniformFintype_prod {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype (α × β)).map Prod.snd = PMF.uniformFintype β := by
  rw [uniformFintype_prod_eq_bind, PMF.map_bind]
  have hinner :
      (fun a : α ↦ ((PMF.uniformFintype β).map fun b ↦ (a, b)).map Prod.snd) =
        fun _ ↦ PMF.uniformFintype β := by
    funext a
    rw [PMF.map_comp]
    exact PMF.map_id (PMF.uniformFintype β)
  rw [hinner]
  ext b
  rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The marginal query distribution seen by either server in Scheme $\Pi_2$ is uniform on
`(Fin m → ZMod p) × (Fin m → ZMod p)`, independently of the retrieved index `i`. -/
theorem schemePi2_queryMarginal_eq_uniform (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] {t : ℕ} (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G]
    (g : G) (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (j : Fin 2) (i : Fin m) :
    (schemePi2 p F B g m u₁ u₂).queryMarginal j i =
      PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p)) := by
  rw [TwoServerVerifiablePIR.queryMarginal_def, schemePi2_queriesGen_def, PMF.map_comp]
  let u : (ZMod p)ˣ := if j = 0 then u₁ else u₂
  have hcomp :
      ((fun out : G × ((Fin m → ZMod p) × (Fin m → ZMod p)) ×
          ((Fin m → ZMod p) × (Fin m → ZMod p)) × Unit × (ZMod p × ZMod p) ↦
            if j = 0 then out.2.1 else out.2.2.1) ∘
        fun s : (ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p) ↦
          (zmodPow g (s.1 : ZMod p),
            (shamirQuery i s.2.1 (u₁ : ZMod p),
              scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u₁ : ZMod p)),
            (shamirQuery i s.2.1 (u₂ : ZMod p),
              scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u₂ : ZMod p)),
            (), ((u₁ : ZMod p), (u₂ : ZMod p)))) =
      (Prod.snd ∘ fun s : (ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p) ↦
        (s.1, (shamirQuery i s.2.1 (u : ZMod p),
          scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u : ZMod p)))) := by
    funext s
    by_cases hj : j = 0 <;> simp [u, hj]
  rw [hcomp, ← PMF.map_comp, map_uniform_pi2_v_query, map_snd_uniformFintype_prod]

/-- Information-theoretic privacy of Scheme $\Pi_2$: each server's query marginal is independent
of the requested file index. -/
theorem schemePi2_isPrivate (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    {t : ℕ} (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] (g : G) (m : ℕ)
    (u₁ u₂ : (ZMod p)ˣ) :
    (schemePi2 p F B g m u₁ u₂).IsPrivate := by
  rw [TwoServerVerifiablePIR.isPrivate_iff]
  intro i i' j
  rw [schemePi2_queryMarginal_eq_uniform, schemePi2_queryMarginal_eq_uniform]

/-- Download rate of Scheme $\Pi_2$ (Section 3.2): each file has size $t \log p$ and total
download is $4 t \log p$, yielding download rate $1/4$. -/
theorem pi2_downloadRate {t p : ℕ} (ht : 0 < t) (hp : 1 < p) :
    ((t : ℝ) * Real.log p) / (4 * (t : ℝ) * Real.log p) = 1 / 4 := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  have hlog0 : Real.log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp)).ne'
  field_simp [ht0, hlog0]

/-! ### Theorem 2: Black-Box DLog Reduction and Security Proofs -/

/-- Explicit black-box discrete-logarithm solver constructed from any randomized `PubVAdversary`
`A` against Scheme $\Pi_2$: given a DLog challenge `h = g ^ α`, it samples a fresh uniform query
`σ`, runs `A` with `vk = h`, computes the deviations `(Δ₀, Δ₁)` from the honest answers, and
recovers `α` as `B.repr Δ₁ l * (B.repr Δ₀ l)⁻¹` at the first basis coordinate `l` where
`B.repr Δ₀ l ≠ 0`. -/
noncomputable def dlogReductionPi2 (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] {t : ℕ} (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} (m : ℕ)
    (A : PubVAdversary F m G ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × F))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) : G → PMF (ZMod p) :=
  fun h ↦
    (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
      (A j σ x i h ()).map fun π_hat ↦
        let Δ₀ := π_hat.1 - innerProd σ.1 x
        let Δ₁ := π_hat.2 - innerProd σ.2 x
        if hne : ∃ l : Fin t, B.repr Δ₀ l ≠ 0 then
          let l := Fin.find (fun l : Fin t ↦ B.repr Δ₀ l ≠ 0) hne
          B.repr Δ₁ l * (B.repr Δ₀ l)⁻¹
        else 0

theorem dlogReductionPi2_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    {t : ℕ} (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} (m : ℕ)
    (A : PubVAdversary F m G ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × F))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) (h : G) :
    dlogReductionPi2 p F B m A x i j h =
      (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
        (A j σ x i h ()).map fun π_hat ↦
          let Δ₀ := π_hat.1 - innerProd σ.1 x
          let Δ₁ := π_hat.2 - innerProd σ.2 x
          if hne : ∃ l : Fin t, B.repr Δ₀ l ≠ 0 then
            let l := Fin.find (fun l : Fin t ↦ B.repr Δ₀ l ≠ 0) hne
            B.repr Δ₁ l * (B.repr Δ₀ l)⁻¹
          else 0 := by
  rfl

private lemma pmf_map_bool_mono {α : Type*} (P : PMF α) (f g : α → Bool)
    (h : ∀ a, f a = true → g a = true) :
    (P.map f) true ≤ (P.map g) true := by
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases hf : f a = true
  · have hg := h a hf
    simp [hf, hg]
  · have hne : true ≠ f a := fun heq ↦ hf heq.symm
    simp [hne]

private lemma pi2_forged_implies_recover {p t : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G] {g : G}
    (hg : orderOf g = p) {m : ℕ} {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂)
    (x : Fin m → F) (i : Fin m) (j : Fin 2) (v : (ZMod p)ˣ) (r r_v : Fin m → ZMod p)
    (π_hat : F × F) :
    let σ₁ := (shamirQuery i r (u₁ : ZMod p), scaledShamirQuery (v : ZMod p) i r_v (u₁ : ZMod p))
    let σ₂ := (shamirQuery i r (u₂ : ZMod p), scaledShamirQuery (v : ZMod p) i r_v (u₂ : ZMod p))
    let σ_j := if j = 0 then σ₁ else σ₂
    let σ_h := if j = 0 then σ₂ else σ₁
    let π_h := (innerProd σ_h.1 x, innerProd σ_h.2 x)
    let vk := zmodPow g (v : ZMod p)
    let y :=
      if j = 0 then
        (schemePi2 p F B g m u₁ u₂).verify i vk π_hat π_h ((u₁ : ZMod p), (u₂ : ZMod p))
      else
        (schemePi2 p F B g m u₁ u₂).verify i vk π_h π_hat ((u₁ : ZMod p), (u₂ : ZMod p))
    isForgedOutput (x i) y = true →
      (let Δ₀ := π_hat.1 - innerProd σ_j.1 x
       let Δ₁ := π_hat.2 - innerProd σ_j.2 x
       if hne : ∃ l : Fin t, B.repr Δ₀ l ≠ 0 then
         let l := Fin.find (fun l : Fin t ↦ B.repr Δ₀ l ≠ 0) hne
         B.repr Δ₁ l * (B.repr Δ₀ l)⁻¹
       else 0) = (v : ZMod p) := by
  intro σ₁ σ₂ σ_j σ_h π_h vk y hforg
  have hgp : g ^ p = 1 := hg ▸ pow_orderOf_eq_one g
  have hvp : vk ^ p = 1 := zmodPow_pow_eq_one hgp (v : ZMod p)
  have hu' : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  let a := reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p)
  let b := reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p)
  let c := if j = 0 then a else b
  have hc : c ≠ 0 := by
    by_cases hj : j = 0
    · simpa [c, a, hj] using reconCoeffA_ne_zero hu' u₂.ne_zero
    · simpa [c, b, hj] using reconCoeffB_ne_zero hu' u₁.ne_zero
  let Δ₀ := π_hat.1 - innerProd σ_j.1 x
  let Δ₁ := π_hat.2 - innerProd σ_j.2 x
  have hAhat :
      (if j = 0 then a • π_hat.1 + b • π_h.1 else a • π_h.1 + b • π_hat.1) = x i + c • Δ₀ := by
    have hrec := recon_shamirQuery hu' i r x
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, c, Δ₀, π_h, σ_j, σ_h, σ₁, σ₂, a, b]
      calc
        reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) • π_hat.1 +
            reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) • innerProd (shamirQuery i r (u₂ : ZMod p)) x
          = (reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
                innerProd (shamirQuery i r (u₁ : ZMod p)) x +
              reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
                innerProd (shamirQuery i r (u₂ : ZMod p)) x) +
            reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
              (π_hat.1 - innerProd (shamirQuery i r (u₁ : ZMod p)) x) := by
              rw [smul_sub]
              abel
        _ = x i + reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
              (π_hat.1 - innerProd (shamirQuery i r (u₁ : ZMod p)) x) := by
              rw [hrec]
    · simp only [hj, ↓reduceIte, c, Δ₀, π_h, σ_j, σ_h, σ₁, σ₂, a, b]
      calc
        reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) • innerProd (shamirQuery i r (u₁ : ZMod p)) x +
            reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) • π_hat.1
          = (reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
                innerProd (shamirQuery i r (u₁ : ZMod p)) x +
              reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
                innerProd (shamirQuery i r (u₂ : ZMod p)) x) +
            reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
              (π_hat.1 - innerProd (shamirQuery i r (u₂ : ZMod p)) x) := by
              rw [smul_sub]
              abel
        _ = x i + reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
              (π_hat.1 - innerProd (shamirQuery i r (u₂ : ZMod p)) x) := by
              rw [hrec]
  have hVhat :
      (if j = 0 then a • π_hat.2 + b • π_h.2 else a • π_h.2 + b • π_hat.2) =
        (v : ZMod p) • x i + c • Δ₁ := by
    have hrec := recon_scaledShamirQuery hu' (v : ZMod p) i r_v x
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte, c, Δ₁, π_h, σ_j, σ_h, σ₁, σ₂, a, b]
      calc
        reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) • π_hat.2 +
            reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
              innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₂ : ZMod p)) x
          = (reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
                innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₁ : ZMod p)) x +
              reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
                innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₂ : ZMod p)) x) +
            reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
              (π_hat.2 - innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₁ : ZMod p)) x) := by
              rw [smul_sub]
              abel
        _ = (v : ZMod p) • x i + reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
              (π_hat.2 - innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₁ : ZMod p)) x) := by
              rw [hrec]
    · simp only [hj, ↓reduceIte, c, Δ₁, π_h, σ_j, σ_h, σ₁, σ₂, a, b]
      calc
        reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
              innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₁ : ZMod p)) x +
            reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) • π_hat.2
          = (reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
                innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₁ : ZMod p)) x +
              reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
                innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₂ : ZMod p)) x) +
            reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
              (π_hat.2 - innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₂ : ZMod p)) x) := by
              rw [smul_sub]
              abel
        _ = (v : ZMod p) • x i + reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
              (π_hat.2 - innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₂ : ZMod p)) x) := by
              rw [hrec]
  have hy_eq :
      y = @ite _ (groupVecPow B vk (x i + c • Δ₀) =
          groupVecPow B g ((v : ZMod p) • x i + c • Δ₁))
        (Classical.propDecidable _) (some (x i + c • Δ₀)) none := by
    by_cases hj : j = 0
    · simp only [y, hj, ↓reduceIte, schemePi2_verify_def]
      simp only [hj, ↓reduceIte] at hAhat hVhat
      change @ite _ (groupVecPow B vk (a • π_hat.1 + b • π_h.1) =
          groupVecPow B g (a • π_hat.2 + b • π_h.2))
        (Classical.propDecidable _) (some (a • π_hat.1 + b • π_h.1)) none = _
      rw [hAhat, hVhat]
    · simp only [y, hj, ↓reduceIte, schemePi2_verify_def]
      simp only [hj, ↓reduceIte] at hAhat hVhat
      change @ite _ (groupVecPow B vk (a • π_h.1 + b • π_hat.1) =
          groupVecPow B g (a • π_h.2 + b • π_hat.2))
        (Classical.propDecidable _) (some (a • π_h.1 + b • π_hat.1)) none = _
      rw [hAhat, hVhat]
  rw [isForgedOutput_eq_true_iff, hy_eq] at hforg
  rcases hforg with ⟨hne_none, hne_some⟩
  have hcheck :
      groupVecPow B vk (x i + c • Δ₀) = groupVecPow B g ((v : ZMod p) • x i + c • Δ₁) := by
    by_contra hnot
    simp [hnot] at hne_none
  have hne_xi : x i + c • Δ₀ ≠ x i := by
    intro heq
    split_ifs at hne_some
    exact hne_some (congrArg some heq)
  have hΔ₀_ne : Δ₀ ≠ 0 := by
    intro h0
    apply hne_xi
    simp [h0]
  have hex : ∃ l : Fin t, B.repr Δ₀ l ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hΔ₀_ne
    apply B.repr.injective
    ext l
    simp [hall l]
  have hspec : B.repr Δ₀ (Fin.find (fun l : Fin t ↦ B.repr Δ₀ l ≠ 0) hex) ≠ 0 :=
    Fin.find_spec hex
  set l₀ := Fin.find (fun l : Fin t ↦ B.repr Δ₀ l ≠ 0) hex
  have hcoord := congrFun hcheck l₀
  rw [groupVecPow_add B hvp (x i) (c • Δ₀) l₀,
    groupVecPow_add B hgp ((v : ZMod p) • x i) (c • Δ₁) l₀] at hcoord
  have hbase : groupVecPow B vk (x i) l₀ = groupVecPow B g ((v : ZMod p) • x i) l₀ :=
    congrFun (groupVecPow_zmodPow B hgp (v : ZMod p) (x i)) l₀
  rw [hbase] at hcoord
  have hdiff := mul_left_cancel hcoord
  simp only [groupVecPow_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, vk] at hdiff
  rw [zmodPow_mul hgp] at hdiff
  have hlin := zmodPow_injective_of_orderOf hg hdiff
  have hmul : (v : ZMod p) * B.repr Δ₀ l₀ = B.repr Δ₁ l₀ := by
    apply mul_left_cancel₀ hc
    calc
      c * ((v : ZMod p) * B.repr Δ₀ l₀) = (v : ZMod p) * (c * B.repr Δ₀ l₀) := by ring
      _ = c * B.repr Δ₁ l₀ := hlin
  dsimp only
  split_ifs with h
  · change B.repr Δ₁ l₀ * (B.repr Δ₀ l₀)⁻¹ = (v : ZMod p)
    rw [← hmul, mul_inv_cancel_right₀ hspec]
  · exact absurd hex h

/-- Concrete Theorem 2 (Section 3.2): for distinct evaluation points `u₁ ≠ u₂` and a group
element `g` of exact prime order `p`, the public-verifiability forging probability of any
randomized adversary `A` against Scheme $\Pi_2$ is bounded above by the DLog advantage of the
explicit black-box reduction `dlogReductionPi2`. -/
theorem schemePi2_expPubV_le_dlogAdvantage (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] {t : ℕ} (B : Module.Basis (Fin t) (ZMod p) F) {G : Type*} [Group G]
    (g : G) (hg : orderOf g = p) (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂)
    (A : PubVAdversary F m G ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × F))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    (((schemePi2 p F B g m u₁ u₂).expPubV A x i j) true).toReal ≤
      dlogAdvantage p g (dlogReductionPi2 p F B m A x i j) := by
  let Query := (Fin m → ZMod p) × (Fin m → ZMod p)
  let recover : Query → F × F → ZMod p := fun σ π_hat ↦
    let Δ₀ := π_hat.1 - innerProd σ.1 x
    let Δ₁ := π_hat.2 - innerProd σ.2 x
    if hne : ∃ l : Fin t, B.repr Δ₀ l ≠ 0 then
      let l := Fin.find (fun l : Fin t ↦ B.repr Δ₀ l ≠ 0) hne
      B.repr Δ₁ l * (B.repr Δ₀ l)⁻¹
    else 0
  let u : (ZMod p)ˣ := if j = 0 then u₁ else u₂
  let proj : (ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p) → (ZMod p)ˣ × Query :=
    fun s ↦ (s.1, (shamirQuery i s.2.1 (u : ZMod p),
      scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u : ZMod p)))
  rw [TwoServerVerifiablePIR.expPubV_def, schemePi2_queriesGen_def, PMF.bind_map]
  have hstep1 :
      (((PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).bind fun s ↦
          let out :=
            (zmodPow g (s.1 : ZMod p),
              (shamirQuery i s.2.1 (u₁ : ZMod p),
                scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u₁ : ZMod p)),
              (shamirQuery i s.2.1 (u₂ : ZMod p),
                scaledShamirQuery (s.1 : ZMod p) i s.2.2 (u₂ : ZMod p)),
              (), ((u₁ : ZMod p), (u₂ : ZMod p)))
          let σ_j := if j = 0 then out.2.1 else out.2.2.1
          let σ_h := if j = 0 then out.2.2.1 else out.2.1
          let π_h := (schemePi2 p F B g m u₁ u₂).answerGen (1 - j) σ_h x out.2.2.2.1
          (A j σ_j x i out.1 out.2.2.2.1).map fun π_hat ↦
            let y :=
              if j = 0 then (schemePi2 p F B g m u₁ u₂).verify i out.1 π_hat π_h out.2.2.2.2
              else (schemePi2 p F B g m u₁ u₂).verify i out.1 π_h π_hat out.2.2.2.2
            isForgedOutput (x i) y) true).toReal ≤
        (((PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).bind fun s ↦
          (A j (proj s).2 x i (zmodPow g ((proj s).1 : ZMod p)) ()).map fun π_hat ↦
            decide (recover (proj s).2 π_hat = ((proj s).1 : ZMod p))) true).toReal := by
    refine toReal_bind_bool_le_bind _ _ _ fun ⟨v, r, r_v⟩ ↦ ?_
    have hσj :
        (if j = 0 then
          (shamirQuery i r (u₁ : ZMod p), scaledShamirQuery (v : ZMod p) i r_v (u₁ : ZMod p))
        else
          (shamirQuery i r (u₂ : ZMod p), scaledShamirQuery (v : ZMod p) i r_v (u₂ : ZMod p))) =
        (proj (v, r, r_v)).2 := by
      by_cases hj : j = 0 <;> simp [proj, u, hj]
    dsimp only
    rw [hσj]
    refine pmf_map_bool_mono _ _ _ fun π_hat hforg ↦ ?_
    rw [decide_eq_true_eq]
    have hrec := pi2_forged_implies_recover B hg hu x i j v r r_v π_hat
    rw [← hσj]
    exact hrec (by simpa [schemePi2_answerGen_apply] using hforg)
  have hstep2 :
      ((PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).bind fun s ↦
          (A j (proj s).2 x i (zmodPow g ((proj s).1 : ZMod p)) ()).map fun π_hat ↦
            decide (recover (proj s).2 π_hat = ((proj s).1 : ZMod p))) =
        dlogExperiment p g (dlogReductionPi2 p F B m A x i j) := by
    have hfactor :
        ((PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).bind fun s ↦
            (A j (proj s).2 x i (zmodPow g ((proj s).1 : ZMod p)) ()).map fun π_hat ↦
              decide (recover (proj s).2 π_hat = ((proj s).1 : ZMod p))) =
          ((PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map proj).bind
            fun q ↦
              (A j q.2 x i (zmodPow g (q.1 : ZMod p)) ()).map fun π_hat ↦
                decide (recover q.2 π_hat = (q.1 : ZMod p)) := by
      rw [PMF.bind_map]
      rfl
    rw [hfactor, map_uniform_pi2_v_query p m i u, uniformFintype_prod_eq_bind, PMF.bind_bind]
    rw [dlogExperiment_def]
    congr 1
    funext α
    rw [PMF.bind_map, dlogReductionPi2_def, PMF.map_bind]
    congr 1
    funext σ
    dsimp only [Function.comp_apply]
    rw [PMF.map_comp, zmodPow_def]
    rfl
  rw [dlogAdvantage_def, ← hstep2]
  exact hstep1

/-- Asymptotic Theorem 2 (Section 3.2): if the discrete-logarithm advantage of the black-box
reduction `dlogReductionPi2` is negligible in the security parameter `lam`, then the public
verifiability forging probability of `A` against Scheme $\Pi_2$ is negligible in `lam`. -/
theorem schemePi2_isNegligible_of_dlog
    (p : ℕ → ℕ) [∀ lam, Fact (p lam).Prime]
    (F : ℕ → Type*) [∀ lam, Field (F lam)] [∀ lam, Algebra (ZMod (p lam)) (F lam)]
    (t : ℕ → ℕ) (B : ∀ lam, Module.Basis (Fin (t lam)) (ZMod (p lam)) (F lam))
    (G : ℕ → Type*) [∀ lam, Group (G lam)]
    (g : ∀ lam, G lam) (hg : ∀ lam, orderOf (g lam) = p lam)
    (m : ℕ → ℕ) (u₁ u₂ : ∀ lam, (ZMod (p lam))ˣ) (hu : ∀ lam, u₁ lam ≠ u₂ lam)
    (A : ∀ lam, PubVAdversary (F lam) (m lam) (G lam)
      ((Fin (m lam) → ZMod (p lam)) × (Fin (m lam) → ZMod (p lam))) Unit (F lam × F lam))
    (x : ∀ lam, Fin (m lam) → F lam) (i : ∀ lam, Fin (m lam)) (j : ℕ → Fin 2)
    (hdlog : Computability.IsNegligible fun lam ↦
      dlogAdvantage (p lam) (g lam)
        (dlogReductionPi2 (p lam) (F lam) (B lam) (m lam) (A lam) (x lam) (i lam) (j lam))) :
    Computability.IsNegligible fun lam ↦
      (((schemePi2 (p lam) (F lam) (B lam) (g lam) (m lam) (u₁ lam) (u₂ lam)).expPubV
        (A lam) (x lam) (i lam) (j lam)) true).toReal := by
  refine hdlog.mono ⟨0, fun lam _ ↦ ?_⟩
  rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (dlogAdvantage_nonneg _ _ _)]
  exact schemePi2_expPubV_le_dlogAdvantage (p lam) (F lam) (B lam) (g lam) (hg lam) (m lam)
    (hu lam) (A lam) (x lam) (i lam) (j lam)

/-! ### Concrete Non-Vacuity Instantiation -/

/-- Order-5 element `3` in `(ZMod 11)ˣ`, witnessing the prime-order group hypothesis for
`p = 5`. -/
def pi2ExampleGen : (ZMod 11)ˣ :=
  Units.mkOfMulEqOne (3 : ZMod 11) (4 : ZMod 11) (by decide)

/-- Second evaluation point `2` in `(ZMod 5)ˣ`. -/
def pi2ExampleU2 : (ZMod 5)ˣ :=
  Units.mkOfMulEqOne (2 : ZMod 5) (3 : ZMod 5) (by decide)

theorem orderOf_pi2ExampleGen : orderOf pi2ExampleGen = 5 := by
  have h5 : pi2ExampleGen ^ 5 = 1 := by
    ext
    change ((3 : ZMod 11) ^ 5 : ZMod 11) = 1
    decide
  have hne1 : pi2ExampleGen ≠ 1 := by
    intro h
    have hv : (3 : ZMod 11) = 1 := congrArg Units.val h
    exact absurd hv (by decide)
  have hdvd : orderOf pi2ExampleGen ∣ 5 := orderOf_dvd_of_pow_eq_one h5
  have hord_ne1 : orderOf pi2ExampleGen ≠ 1 := fun h ↦ hne1 (orderOf_eq_one_iff.1 h)
  exact ((Nat.Prime.dvd_iff_eq (by decide) hord_ne1).1 hdvd).symm

private lemma pi2Example_u1_ne_u2 : (1 : (ZMod 5)ˣ) ≠ pi2ExampleU2 := by
  intro h
  have hv : (1 : ZMod 5) = 2 := congrArg Units.val h
  exact absurd hv (by decide)

/-- Non-vacuity sanity check for Scheme $\Pi_2$: concrete instantiation on $p = 5$,
$\mathbb{G} = (\mathbb{Z}/11\mathbb{Z})^\times$ with generator $g = 3$ of exact order $5$,
$F = \mathbb{Z}/5\mathbb{Z}$ ($t = 1$), $m = 2$, $u_1 = 1$, $u_2 = 2$, simultaneously witnessing
correctness, privacy, and the concrete DLog reduction bound. -/
theorem pi2Example_sanity :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let B := Module.Basis.singleton (Fin 1) (ZMod 5)
    let S := schemePi2 5 (ZMod 5) B pi2ExampleGen 2 1 pi2ExampleU2
    orderOf pi2ExampleGen = 5 ∧ S.IsCorrect ∧ S.IsPrivate ∧
      ∀ A x i j,
        ((S.expPubV A x i j) true).toReal ≤
          dlogAdvantage 5 pi2ExampleGen (dlogReductionPi2 5 (ZMod 5) B 2 A x i j) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hg5 : pi2ExampleGen ^ 5 = 1 := orderOf_pi2ExampleGen ▸ pow_orderOf_eq_one pi2ExampleGen
  refine ⟨orderOf_pi2ExampleGen,
    schemePi2_isCorrect 5 (ZMod 5) (Module.Basis.singleton (Fin 1) (ZMod 5))
      pi2ExampleGen 2 pi2Example_u1_ne_u2 hg5,
    schemePi2_isPrivate 5 (ZMod 5) (Module.Basis.singleton (Fin 1) (ZMod 5))
      pi2ExampleGen 2 1 pi2ExampleU2,
    fun A x i j ↦ schemePi2_expPubV_le_dlogAdvantage 5 (ZMod 5)
      (Module.Basis.singleton (Fin 1) (ZMod 5)) pi2ExampleGen orderOf_pi2ExampleGen 2
      pi2Example_u1_ne_u2 A x i j⟩

end Papers.arxiv_2301_11730
