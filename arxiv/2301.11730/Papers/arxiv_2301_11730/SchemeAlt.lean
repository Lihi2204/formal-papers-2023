module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Kruglik, Son Hoang Dau, Han Mao
   Kiah, Huaxiong Wang, "Two-Server Private Information Retrieval with Optimized Download Rate
   and Result Verification", arXiv:2301.11730 (v1), https://arxiv.org/abs/2301.11730v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2301_11730.Defs
public import Papers.arxiv_2301_11730.SchemePi0AndPi1

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternative Scheme $\mathbb{A}$ and Section 4 Comparisons (`arXiv:2301.11730v1`, Section 4)

This module formalizes the alternative information-theoretically privately verifiable two-server
PIR scheme $\mathbb{A}$ (Section 4), where two independent Shamir query pairs are evaluated at
secret distinct nonzero points $(u_1, u_2)$ and $(\tilde{u}_1, \tilde{u}_2)$. We prove its
correctness, 1-privacy, download rate, the exact sharp $(1, \frac{1}{p - 2})$-verifiability
bound (with sharpness witness), the paper's Schwartz–Zippel polynomial proof of Theorem 4
($(1, \frac{2(p - 1)}{(p - 2)^2})$-verifiability), the Section 4 bound comparisons, and a joint
concrete non-vacuity instantiation of $\Pi_0$, $\Pi_1$, and $\mathbb{A}$ over
$\mathbb{F}_{5^2}$.

## Main declarations

- `AltEvalPair`, `AltEvalQuad`, `altReconCoeff`, `nonempty_altEvalPair`, `card_altEvalPair`,
  `card_altEvalQuad`: secret evaluation-point domain $L$ of cardinality $(p - 1)^2 (p - 2)^2$.
- `schemeAlt`, `schemeAlt_isCorrect`, `schemeAlt_vk_query_joint`, `schemeAlt_isPrivate`,
  `alt_downloadRate`: alternative verifiable PIR scheme $\mathbb{A}$ (Section 4).
- `altErrorPoly`, `altErrorPoly_ne_zero`, `altErrorPoly_totalDegree_le`,
  `card_alt_solutions_le_schwartz_zippel`, `schemeAlt_isITVerifiable`: Schwartz–Zippel polynomial
  proof of Theorem 4 (Section 4).
- `card_alt_solutions_le_sharp`, `schemeAlt_isITVerifiable_sharp`,
  `schemeAlt_verifiability_sharp`: sharp $\frac{1}{p - 2}$ verifiability bound and matching
  adversary.
- `pi1_eps_lt_alt_sharp_eps`, `alt_sharp_eps_lt_alt_eps`, `pi1_eps_lt_alt_eps`: Section 4
  verifiability comparisons between $\Pi_1$ and $\mathbb{A}$.
- `concrete_nonvacuity_pi0_pi1_alt`: joint non-vacuity check on $p = 5$,
  $F = \mathbb{F}_{5^2}$, $m = 3$, $u_1 = 1$, $u_2 = 2$.

## Source correspondence

- `full_version.tex`, Section 4 (lines 603–725, Theorem 4) and
  Table 1 (lines 480–497).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11730

open scoped BigOperators ENNReal

/-! ### Secret Evaluation-Point Domains `AltEvalPair` and `AltEvalQuad` -/

/-- Ordered pair of distinct nonzero evaluation points $(u_1, u_2) \in (\mathbb{F}_p^\times)^2$
with $u_1 \neq u_2$. -/
abbrev AltEvalPair (p : ℕ) :=
  {u : (ZMod p)ˣ × (ZMod p)ˣ // u.1 ≠ u.2}

/-- Secret evaluation-point quadruple $((u_1, u_2), (\tilde{u}_1, \tilde{u}_2)) \in L$ for
scheme $\mathbb{A}$ (Section 4). -/
abbrev AltEvalQuad (p : ℕ) :=
  AltEvalPair p × AltEvalPair p

/-- Lagrange reconstruction coefficient for server `j` associated with evaluation pair `u`:
`reconCoeffA u₁ u₂` for server `0` and `reconCoeffB u₁ u₂` for server `1`. -/
def altReconCoeff {p : ℕ} [Fact p.Prime] (j : Fin 2) (u : AltEvalPair p) : ZMod p :=
  if j = 0 then reconCoeffA (u.val.1 : ZMod p) (u.val.2 : ZMod p)
  else reconCoeffB (u.val.1 : ZMod p) (u.val.2 : ZMod p)

@[simp]
theorem altReconCoeff_zero {p : ℕ} [Fact p.Prime] (u : AltEvalPair p) :
    altReconCoeff 0 u = reconCoeffA (u.val.1 : ZMod p) (u.val.2 : ZMod p) := by
  rfl

@[simp]
theorem altReconCoeff_one {p : ℕ} [Fact p.Prime] (u : AltEvalPair p) :
    altReconCoeff 1 u = reconCoeffB (u.val.1 : ZMod p) (u.val.2 : ZMod p) := by
  rfl

/-- For any odd prime $p > 2$, `AltEvalPair p` is nonempty (witnessed by $(1, 2)$). -/
theorem nonempty_altEvalPair (p : ℕ) [Fact p.Prime] (h2p : 2 < p) :
    Nonempty (AltEvalPair p) := by
  have hval2 : ((2 : ZMod p)).val = 2 := by
    rw [← Nat.cast_ofNat (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt h2p]
  have hval1 : ((1 : ZMod p)).val = 1 := by
    rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h ↦ by
    have hv := congrArg ZMod.val h; rw [hval2, ZMod.val_zero] at hv; omega
  have h1ne2 : (1 : ZMod p) ≠ (2 : ZMod p) := fun h ↦ by
    have hv := congrArg ZMod.val h; rw [hval1, hval2] at hv; omega
  exact ⟨⟨(1, Units.mk0 (2 : ZMod p) h2ne0), fun h ↦ h1ne2 (congrArg Units.val h)⟩⟩

/-- For any odd prime $p > 2$, `AltEvalQuad p` is nonempty. -/
theorem nonempty_altEvalQuad (p : ℕ) [Fact p.Prime] (h2p : 2 < p) :
    Nonempty (AltEvalQuad p) := by
  obtain ⟨u⟩ := nonempty_altEvalPair p h2p
  exact ⟨(u, u)⟩

/-- Cardinality of `AltEvalPair p` is $(p - 1)(p - 2)$ for prime $p > 2$. -/
theorem card_altEvalPair (p : ℕ) [Fact p.Prime] (h2p : 2 < p) :
    Fintype.card (AltEvalPair p) = (p - 1) * (p - 2) := by
  have hdiag : Fintype.card {u : (ZMod p)ˣ × (ZMod p)ˣ // u.1 = u.2} = Fintype.card (ZMod p)ˣ :=
    Fintype.card_congr
      { toFun := fun u ↦ u.1.1
        invFun := fun a ↦ ⟨(a, a), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, hab⟩ ↦ by dsimp only at hab; subst hab; rfl
        right_inv := fun _ ↦ rfl }
  have hcompl := Fintype.card_subtype_compl (fun u : (ZMod p)ˣ × (ZMod p)ˣ ↦ u.1 = u.2)
  have hcardU : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  rw [hcompl, Fintype.card_prod, hdiag, hcardU]
  have hsplit : p - 1 = (p - 2) + 1 := by omega
  conv_lhs => lhs; rhs; rw [hsplit]
  rw [mul_add, mul_one, Nat.add_sub_cancel]

/-- Cardinality of `AltEvalQuad p` (the set $L$ in Section 4) is $(p - 1)^2 (p - 2)^2$. -/
theorem card_altEvalQuad (p : ℕ) [Fact p.Prime] (h2p : 2 < p) :
    Fintype.card (AltEvalQuad p) = (p - 1) ^ 2 * (p - 2) ^ 2 := by
  rw [Fintype.card_prod, card_altEvalPair p h2p]; ring

/-! ### Private Algebraic and Probabilistic Helpers -/

private theorem zmod_smul_eq_smul_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {d : F} (hd : d ≠ 0) {c₁ c₂ : ZMod p} :
    c₁ • d = c₂ • d ↔ c₁ = c₂ := by
  constructor
  · intro h
    have hsub : algebraMap (ZMod p) F (c₁ - c₂) * d = 0 := by
      rw [← Algebra.smul_def, sub_smul, h, sub_self]
    exact sub_eq_zero.1 ((map_eq_zero _).1 ((mul_eq_zero.1 hsub).resolve_right hd))
  · rintro rfl; rfl

private theorem reconCoeffB_eq_reconCoeffA_swap {K : Type*} [Field K] (u₁ u₂ : K) :
    reconCoeffB u₁ u₂ = reconCoeffA u₂ u₁ := by
  rw [reconCoeffB_def, reconCoeffA_def, ← neg_div_neg_eq, neg_neg, neg_sub]

private theorem altEvalPair_val_ne {p : ℕ} (u : AltEvalPair p) :
    (u.val.1 : ZMod p) ≠ (u.val.2 : ZMod p) :=
  fun h ↦ u.property (Units.ext h)

private theorem altReconCoeff_eq_iff {p : ℕ} [Fact p.Prime] (j : Fin 2)
    (u v : AltEvalPair p) :
    altReconCoeff j u = altReconCoeff j v ↔
      reconCoeffA (u.val.1 : ZMod p) (u.val.2 : ZMod p) =
        reconCoeffA (v.val.1 : ZMod p) (v.val.2 : ZMod p) := by
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · rfl
  · simp only [altReconCoeff_one]
    rw [reconCoeffB_eq_one_sub_reconCoeffA (altEvalPair_val_ne u),
      reconCoeffB_eq_one_sub_reconCoeffA (altEvalPair_val_ne v), sub_right_inj]

private theorem alt_sharp_ratio_eq {p : ℕ} (h2p : 2 < p) :
    (((p - 1) ^ 2 * (p - 2) : ℕ) : ℝ) / (((p - 1) ^ 2 * (p - 2) ^ 2 : ℕ) : ℝ) =
      1 / ((p : ℝ) - 2) := by
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h2p
  have hp1r : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2r : (p : ℝ) - 2 ≠ 0 := by linarith
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p)]
  push_cast; field_simp [hp1r, hp2r]

private theorem alt_sz_ratio_eq {p : ℕ} (h2p : 2 < p) :
    ((2 * (p - 1) ^ 3 : ℕ) : ℝ) / (((p - 1) ^ 2 * (p - 2) ^ 2 : ℕ) : ℝ) =
      2 * ((p : ℝ) - 1) / ((p : ℝ) - 2) ^ 2 := by
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h2p
  have hp1r : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2r : (p : ℝ) - 2 ≠ 0 := by linarith
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p)]
  push_cast; field_simp [hp1r, hp2r]

private theorem pmf_bind_congr_support' {α β : Type*} (q : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ q.support, f a = g a) : q.bind f = q.bind g := by
  ext b; rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ q.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; rw [ha, zero_mul, zero_mul]

private theorem map_uniformFintype_bool_eq_card_div {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Bool) :
    ((PMF.uniformFintype α).map P) true =
      (((Finset.univ.filter fun a : α ↦ P a = true).card : ℕ) : ℝ≥0∞) *
        ((Fintype.card α : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_fintype]; simp_rw [PMF.uniformFintype_apply]
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : P a = true <;> simp [h]

private def altFiberEquiv {p : ℕ} [Fact p.Prime] {m : ℕ} (i : Fin m) (j : Fin 2)
    (u : AltEvalQuad p) :
    ((Fin m → ZMod p) × (Fin m → ZMod p)) ≃ ((Fin m → ZMod p) × (Fin m → ZMod p)) :=
  let v₁ : (ZMod p)ˣ := if j = 0 then u.1.val.1 else u.1.val.2
  let v₂ : (ZMod p)ˣ := if j = 0 then u.2.val.1 else u.2.val.2
  { toFun := fun p' ↦ (shamirQuery i p'.1 (v₁ : ZMod p), shamirQuery i p'.2 (v₂ : ZMod p))
    invFun := fun q ↦
      (fun k ↦ (v₁ : ZMod p)⁻¹ * (q.1 k - if k = i then 1 else 0),
       fun k ↦ (v₂ : ZMod p)⁻¹ * (q.2 k - if k = i then 1 else 0))
    left_inv := fun _ ↦ by
      ext k
      · simp only [shamirQuery_apply, add_sub_cancel_left, inv_mul_cancel_left₀ v₁.ne_zero]
      · simp only [shamirQuery_apply, add_sub_cancel_left, inv_mul_cancel_left₀ v₂.ne_zero]
    right_inv := fun _ ↦ by
      ext k
      · simp only [shamirQuery_apply, mul_inv_cancel_left₀ v₁.ne_zero, add_sub_cancel]
      · simp only [shamirQuery_apply, mul_inv_cancel_left₀ v₂.ne_zero, add_sub_cancel] }

private theorem card_altEvalPair_reconCoeffA_eq_le {p : ℕ} [Fact p.Prime] (c : ZMod p) :
    (Finset.univ.filter fun u : AltEvalPair p ↦
      reconCoeffA (u.val.1 : ZMod p) (u.val.2 : ZMod p) = c).card ≤ p - 1 := by
  have hcardU : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  rw [← hcardU]
  refine Finset.card_le_card_of_injOn (fun u : AltEvalPair p ↦ u.val.2)
    (fun _ _ ↦ Finset.mem_univ _) fun u hu v hv heq ↦ ?_
  dsimp only at heq
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  have hAeq := hu.trans hv.symm
  rw [reconCoeffA_def, reconCoeffA_def, heq, div_eq_mul_inv, div_eq_mul_inv] at hAeq
  have hsubeq := inv_injective (mul_left_cancel₀ v.val.2.ne_zero hAeq)
  have h1eq : (u.val.1 : ZMod p) = (v.val.1 : ZMod p) := by
    simpa using congrArg (fun z ↦ (v.val.2 : ZMod p) - z) hsubeq
  exact Subtype.ext (Prod.ext (Units.ext h1eq) heq)

private theorem card_altEvalPair_reconCoeffA_eq_exact {p : ℕ} [Fact p.Prime]
    (ũ : AltEvalPair p) :
    (Finset.univ.filter fun u : AltEvalPair p ↦
      reconCoeffA (u.val.1 : ZMod p) (u.val.2 : ZMod p) =
        reconCoeffA (ũ.val.1 : ZMod p) (ũ.val.2 : ZMod p)).card = p - 1 := by
  have hcardU : (Finset.univ : Finset (ZMod p)ˣ).card = p - 1 := by
    rw [Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  refine le_antisymm (card_altEvalPair_reconCoeffA_eq_le _) ?_
  rw [← hcardU]
  let k : (ZMod p)ˣ := ũ.val.1 * ũ.val.2⁻¹
  have hk1 : k ≠ 1 := fun hk ↦
    ũ.property (by simpa [k, inv_mul_cancel_right] using congrArg (· * ũ.val.2) hk)
  let mkPair : (ZMod p)ˣ → AltEvalPair p := fun u₂ ↦
    ⟨(k * u₂, u₂), fun h ↦ hk1 (mul_eq_right.1 h)⟩
  refine Finset.card_le_card_of_injOn mkPair (fun u₂ _ ↦ ?_)
    (fun _ _ _ _ hab ↦ congrArg (fun w : AltEvalPair p ↦ w.val.2) hab)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mkPair]
  rw [reconCoeffA_def, reconCoeffA_def]
  have hsub1 : (u₂ : ZMod p) - ((k * u₂ : (ZMod p)ˣ) : ZMod p) ≠ 0 :=
    sub_ne_zero.2 fun h ↦ hk1 (mul_eq_right.1 (Units.ext h.symm))
  have hsub2 : (ũ.val.2 : ZMod p) - (ũ.val.1 : ZMod p) ≠ 0 :=
    sub_ne_zero.2 fun h ↦ ũ.property (Units.ext h.symm)
  have hkval : ((k * u₂ : (ZMod p)ˣ) : ZMod p) =
      (ũ.val.1 : ZMod p) * (ũ.val.2 : ZMod p)⁻¹ * (u₂ : ZMod p) := by
    simp only [k, Units.val_mul, Units.val_inv_eq_inv_val]
  rw [div_eq_div_iff hsub1 hsub2, hkval]
  have hu₂' : (ũ.val.2 : ZMod p) ≠ 0 := ũ.val.2.ne_zero
  field_simp [hu₂']

/-! ### Section 4: Alternative Scheme $\mathbb{A}$ -/

/-- The alternative information-theoretically privately verifiable two-server PIR scheme
$\mathbb{A}$ from Section 4, using secret evaluation points
$((u_1, u_2), (\tilde{u}_1, \tilde{u}_2)) \in L$. -/
noncomputable def schemeAlt (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (h2p : 2 < p) :
    TwoServerVerifiablePIR F m (AltEvalQuad p)
      ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (AltEvalQuad p) (F × F) where
  queriesGen i :=
    have : Nonempty (AltEvalQuad p) := nonempty_altEvalQuad p h2p
    (PMF.uniformFintype (AltEvalQuad p × (Fin m → ZMod p) × (Fin m → ZMod p))).map fun t ↦
      (t.1,
        (shamirQuery i t.2.1 (t.1.1.val.1 : ZMod p),
          shamirQuery i t.2.2 (t.1.2.val.1 : ZMod p)),
        (shamirQuery i t.2.1 (t.1.1.val.2 : ZMod p),
          shamirQuery i t.2.2 (t.1.2.val.2 : ZMod p)),
        (), t.1)
  answerGen _ σ x _ := (innerProd σ.1 x, innerProd σ.2 x)
  verify _ _ π₁ π₂ auxV :=
    let a := reconCoeffA (auxV.1.val.1 : ZMod p) (auxV.1.val.2 : ZMod p)
    let b := reconCoeffB (auxV.1.val.1 : ZMod p) (auxV.1.val.2 : ZMod p)
    let a' := reconCoeffA (auxV.2.val.1 : ZMod p) (auxV.2.val.2 : ZMod p)
    let b' := reconCoeffB (auxV.2.val.1 : ZMod p) (auxV.2.val.2 : ZMod p)
    let A := a • π₁.1 + b • π₂.1
    let V := a' • π₁.2 + b' • π₂.2
    @ite _ (A = V) (Classical.propDecidable _) (some A) none

@[simp]
theorem schemeAlt_queriesGen (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (h2p : 2 < p) (i : Fin m) :
    (schemeAlt p F m h2p).queriesGen i =
      let _ : Nonempty (AltEvalQuad p) := nonempty_altEvalQuad p h2p
      (PMF.uniformFintype (AltEvalQuad p × (Fin m → ZMod p) × (Fin m → ZMod p))).map fun t ↦
        (t.1,
          (shamirQuery i t.2.1 (t.1.1.val.1 : ZMod p),
            shamirQuery i t.2.2 (t.1.2.val.1 : ZMod p)),
          (shamirQuery i t.2.1 (t.1.1.val.2 : ZMod p),
            shamirQuery i t.2.2 (t.1.2.val.2 : ZMod p)),
          (), t.1) := by
  rfl

@[simp]
theorem schemeAlt_answerGen (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (h2p : 2 < p) (j : Fin 2) (σ : (Fin m → ZMod p) × (Fin m → ZMod p))
    (x : Fin m → F) (auxA : Unit) :
    (schemeAlt p F m h2p).answerGen j σ x auxA = (innerProd σ.1 x, innerProd σ.2 x) := by
  rfl

@[simp]
theorem schemeAlt_verify (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (h2p : 2 < p) (i : Fin m) (vk : AltEvalQuad p) (π₁ π₂ : F × F)
    (auxV : AltEvalQuad p) :
    (schemeAlt p F m h2p).verify i vk π₁ π₂ auxV =
      @ite _
        (reconCoeffA (auxV.1.val.1 : ZMod p) (auxV.1.val.2 : ZMod p) • π₁.1 +
          reconCoeffB (auxV.1.val.1 : ZMod p) (auxV.1.val.2 : ZMod p) • π₂.1 =
          reconCoeffA (auxV.2.val.1 : ZMod p) (auxV.2.val.2 : ZMod p) • π₁.2 +
          reconCoeffB (auxV.2.val.1 : ZMod p) (auxV.2.val.2 : ZMod p) • π₂.2)
        (Classical.propDecidable _)
        (some (reconCoeffA (auxV.1.val.1 : ZMod p) (auxV.1.val.2 : ZMod p) • π₁.1 +
          reconCoeffB (auxV.1.val.1 : ZMod p) (auxV.1.val.2 : ZMod p) • π₂.1))
        none := by
  rfl

/-- Scheme $\mathbb{A}$ is correct (Section 4). -/
theorem schemeAlt_isCorrect (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (h2p : 2 < p) : (schemeAlt p F m h2p).IsCorrect := by
  rw [TwoServerVerifiablePIR.isCorrect_iff]
  intro i x out hout
  have : Nonempty (AltEvalQuad p) := nonempty_altEvalQuad p h2p
  rw [schemeAlt_queriesGen, PMF.mem_support_map_iff] at hout
  obtain ⟨⟨u, r, r_v⟩, -, rfl⟩ := hout
  have hne1 : (u.1.val.1 : ZMod p) ≠ (u.1.val.2 : ZMod p) := fun h ↦ u.1.property (Units.ext h)
  have hne2 : (u.2.val.1 : ZMod p) ≠ (u.2.val.2 : ZMod p) := fun h ↦ u.2.property (Units.ext h)
  simp only [schemeAlt_verify, schemeAlt_answerGen]
  rw [recon_shamirQuery hne1 i r x, recon_shamirQuery hne2 i r_v x]; simp

/-- Joint uniformity lemma for $\mathbb{A}$: the secret evaluation quadruple `u` and the query
`σ_j` sent to server `j` are jointly uniformly distributed on `AltEvalQuad p × Query`. -/
theorem schemeAlt_vk_query_joint (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (m : ℕ) (h2p : 2 < p) (j : Fin 2) (i : Fin m) :
    have : Nonempty (AltEvalQuad p) := nonempty_altEvalQuad p h2p
    ((schemeAlt p F m h2p).queriesGen i).map
        (fun out ↦ (out.1, if j = 0 then out.2.1 else out.2.2.1)) =
      PMF.uniformFintype (AltEvalQuad p × ((Fin m → ZMod p) × (Fin m → ZMod p))) := by
  have : Nonempty (AltEvalQuad p) := nonempty_altEvalQuad p h2p
  rw [schemeAlt_queriesGen, PMF.map_comp]
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · exact map_uniformFintype_fiberEquiv (altFiberEquiv i 0)
  · exact map_uniformFintype_fiberEquiv (altFiberEquiv i 1)

/-- Scheme $\mathbb{A}$ satisfies information-theoretic 1-privacy (Section 4). -/
theorem schemeAlt_isPrivate (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (h2p : 2 < p) : (schemeAlt p F m h2p).IsPrivate := by
  have : Nonempty (AltEvalQuad p) := nonempty_altEvalQuad p h2p
  rw [TwoServerVerifiablePIR.isPrivate_iff]
  intro i i' j
  have hmarg : ∀ idx : Fin m,
      (schemeAlt p F m h2p).queryMarginal j idx =
        (PMF.uniformFintype
          (AltEvalQuad p × ((Fin m → ZMod p) × (Fin m → ZMod p)))).map Prod.snd := fun idx ↦ by
    rw [TwoServerVerifiablePIR.queryMarginal_def, ← schemeAlt_vk_query_joint p F m h2p j idx,
      PMF.map_comp]
    rfl
  rw [hmarg i, hmarg i']

/-- Download rate of $\mathbb{A}$ (Section 4, Table 1): file size $t \log p$ divided by download
cost $4 t \log p$ equals $1/4$. -/
theorem alt_downloadRate {t : ℝ} {p : ℕ} (ht : 0 < t) (hp : 2 ≤ p) :
    (t * Real.log (p : ℝ)) / (4 * t * Real.log (p : ℝ)) = 1 / 4 :=
  pi1_downloadRate ht hp

/-! ### Exact Forgery Reduction for $\mathbb{A}$ -/

private noncomputable def altWinPred {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (j : Fin 2) (Δ₀ Δ₁ : F) (u : AltEvalQuad p) : Bool :=
  @decide (Δ₀ ≠ 0 ∧ altReconCoeff j u.1 • Δ₀ = altReconCoeff j u.2 • Δ₁)
    (Classical.propDecidable _)

private theorem altWinPred_eq_true_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (j : Fin 2) (Δ₀ Δ₁ : F) (u : AltEvalQuad p) :
    altWinPred j Δ₀ Δ₁ u = true ↔
      Δ₀ ≠ 0 ∧ altReconCoeff j u.1 • Δ₀ = altReconCoeff j u.2 • Δ₁ := by
  simp [altWinPred]

private theorem forged_ite_eq_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {c c' : ZMod p} (hc : c ≠ 0) (xi Δ₀ Δ₁ : F) :
    (∃ y', @ite (Option F) (xi + c • Δ₀ = xi + c' • Δ₁) (Classical.propDecidable _)
        (some (xi + c • Δ₀)) none = some y' ∧ y' ≠ xi) ↔
      Δ₀ ≠ 0 ∧ c • Δ₀ = c' • Δ₁ := by
  constructor
  · rintro ⟨y', hy', hne'⟩
    split_ifs at hy' with hcond
    cases hy'
    exact ⟨fun h0 ↦ hne' (by rw [h0, smul_zero, add_zero]), (add_right_inj xi).1 hcond⟩
  · rintro ⟨hd0, heq⟩
    refine ⟨xi + c • Δ₀, by simp [heq], fun h0 ↦ ?_⟩
    have hc0 : algebraMap (ZMod p) F c * Δ₀ = 0 := by
      rw [← Algebra.smul_def]; simpa using congrArg (· - xi) h0
    exact (mul_eq_zero.1 hc0).elim (fun h ↦ hc ((map_eq_zero _).1 h)) hd0

private theorem recon_perturb_left {K F : Type*} [Field K] [AddCommGroup F] [Module K F]
    {m : ℕ} {u₁ u₂ : K} (h : u₁ ≠ u₂) (i : Fin m) (r : Fin m → K) (x : Fin m → F) (z : F) :
    reconCoeffA u₁ u₂ • z + reconCoeffB u₁ u₂ • innerProd (shamirQuery i r u₂) x =
      x i + reconCoeffA u₁ u₂ • (z - innerProd (shamirQuery i r u₁) x) := by
  rw [smul_sub, ← recon_shamirQuery h i r x]; abel

private theorem recon_perturb_right {K F : Type*} [Field K] [AddCommGroup F] [Module K F]
    {m : ℕ} {u₁ u₂ : K} (h : u₁ ≠ u₂) (i : Fin m) (r : Fin m → K) (x : Fin m → F) (z : F) :
    reconCoeffA u₁ u₂ • innerProd (shamirQuery i r u₁) x + reconCoeffB u₁ u₂ • z =
      x i + reconCoeffB u₁ u₂ • (z - innerProd (shamirQuery i r u₂) x) := by
  rw [smul_sub, ← recon_shamirQuery h i r x]; abel

private theorem schemeAlt_expPriV_eq (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (m : ℕ) (h2p : 2 < p)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × F))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    have : Nonempty (AltEvalQuad p) := nonempty_altEvalQuad p h2p
    (schemeAlt p F m h2p).expPriV A x i j =
      (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
        (A j σ x i ()).bind fun π_hat ↦
          (PMF.uniformFintype (AltEvalQuad p)).map
            (altWinPred j (π_hat.1 - innerProd σ.1 x) (π_hat.2 - innerProd σ.2 x)) := by
  have : Nonempty (AltEvalQuad p) := nonempty_altEvalQuad p h2p
  let Fkern : AltEvalQuad p × ((Fin m → ZMod p) × (Fin m → ZMod p)) → PMF Bool := fun pvk ↦
    (A j pvk.2 x i ()).map fun π_hat ↦
      altWinPred j (π_hat.1 - innerProd pvk.2.1 x) (π_hat.2 - innerProd pvk.2.2 x) pvk.1
  have hpoint :
      (schemeAlt p F m h2p).expPriV A x i j =
        ((schemeAlt p F m h2p).queriesGen i).bind
          (Fkern ∘ fun out ↦ (out.1, if j = 0 then out.2.1 else out.2.2.1)) := by
    rw [TwoServerVerifiablePIR.expPriV_def]
    refine pmf_bind_congr_support' _ _ _ fun out hout ↦ ?_
    rw [schemeAlt_queriesGen, PMF.mem_support_map_iff] at hout
    obtain ⟨⟨u, r, r_v⟩, -, rfl⟩ := hout
    dsimp only [Function.comp_apply, Fkern]
    congr 1; funext π_hat; apply Bool.eq_iff_iff.2
    rw [isForgedOutput_eq_true_iff_exists, altWinPred_eq_true_iff]
    have hne1 : (u.1.val.1 : ZMod p) ≠ (u.1.val.2 : ZMod p) := fun h ↦ u.1.property (Units.ext h)
    have hne2 : (u.2.val.1 : ZMod p) ≠ (u.2.val.2 : ZMod p) := fun h ↦ u.2.property (Units.ext h)
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · simp only [↓reduceIte, schemeAlt_answerGen, schemeAlt_verify, altReconCoeff_zero]
      rw [recon_perturb_left hne1 i r x π_hat.1, recon_perturb_left hne2 i r_v x π_hat.2]
      exact forged_ite_eq_iff (reconCoeffA_ne_zero hne1 u.1.val.2.ne_zero) _ _ _
    · have h01 : ¬((1 : Fin 2) = 0) := by decide
      simp only [h01, ↓reduceIte, schemeAlt_answerGen, schemeAlt_verify, altReconCoeff_one]
      rw [recon_perturb_right hne1 i r x π_hat.1, recon_perturb_right hne2 i r_v x π_hat.2]
      exact forged_ite_eq_iff (reconCoeffB_ne_zero hne1 u.1.val.1.ne_zero) _ _ _
  rw [hpoint, ← PMF.bind_map, schemeAlt_vk_query_joint p F m h2p j i]
  have hswap :
      PMF.uniformFintype (AltEvalQuad p × ((Fin m → ZMod p) × (Fin m → ZMod p))) =
        (PMF.uniformFintype (((Fin m → ZMod p) × (Fin m → ZMod p)) × AltEvalQuad p)).map
          Prod.swap :=
    (map_uniformFintype_equiv (Equiv.prodComm _ _)).symm
  rw [hswap, PMF.bind_map, uniformFintype_prod_eq_bind, PMF.bind_bind]
  congr 1; funext σ; rw [PMF.bind_map]
  exact PMF.bind_comm (PMF.uniformFintype (AltEvalQuad p)) (A j σ x i ()) fun u π_hat ↦
    PMF.pure (altWinPred j (π_hat.1 - innerProd σ.1 x) (π_hat.2 - innerProd σ.2 x) u)

private theorem schemeAlt_isITVerifiable_of_card_le {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {m : ℕ} (h2p : 2 < p) {B : ℕ} {ε : ℝ}
    (hB : ∀ (j : Fin 2) {Δ₀ : F}, Δ₀ ≠ 0 → ∀ Δ₁ : F,
      Nat.card {u : AltEvalQuad p // altReconCoeff j u.1 • Δ₀ = altReconCoeff j u.2 • Δ₁} ≤ B)
    (hε : ((B : ℝ) / (((p - 1) ^ 2 * (p - 2) ^ 2 : ℕ) : ℝ)) = ε) :
    (schemeAlt p F m h2p).IsITVerifiable ε := by
  classical
  have : Nonempty (AltEvalQuad p) := nonempty_altEvalQuad p h2p
  rw [TwoServerVerifiablePIR.isITVerifiable_iff]
  intro A x i j
  rw [schemeAlt_expPriV_eq p F m h2p A x i j, ← hε]
  have hden_pos : (0 : ℝ) < (((p - 1) ^ 2 * (p - 2) ^ 2 : ℕ) : ℝ) := by
    have : 0 < p - 1 := by omega
    have : 0 < p - 2 := by omega
    positivity
  have hε0 : (0 : ℝ) ≤ (B : ℝ) / (((p - 1) ^ 2 * (p - 2) ^ 2 : ℕ) : ℝ) := by positivity
  refine toReal_bind_bool_le_const _ _ hε0 fun σ ↦ toReal_bind_bool_le_const _ _ hε0 fun π_hat ↦ ?_
  rw [map_uniformFintype_bool_eq_card_div, card_altEvalQuad p h2p]
  set Δ₀ : F := π_hat.1 - innerProd σ.1 x
  set Δ₁ : F := π_hat.2 - innerProd σ.2 x
  have hcard_le :
      (Finset.univ.filter fun u : AltEvalQuad p ↦ altWinPred j Δ₀ Δ₁ u = true).card ≤ B := by
    by_cases hΔ₀ : Δ₀ = 0
    · rw [Finset.filter_eq_empty_iff.2 fun u _ ht ↦ ((altWinPred_eq_true_iff j Δ₀ Δ₁ u).1 ht).1 hΔ₀,
        Finset.card_empty]
      exact Nat.zero_le _
    · have hnat := hB j hΔ₀ Δ₁
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
      refine le_trans (Finset.card_le_card fun u hu ↦ ?_) hnat
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact ((altWinPred_eq_true_iff j Δ₀ Δ₁ u).1 hu).2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) hden_pos.le

/-! ### Sharp Root Count and Exact $(1, \frac{1}{p - 2})$-Verifiability of $\mathbb{A}$ -/

/-- Exact sharp solution count for $\mathbb{A}$: for any $\Delta_0 \neq 0$ and $\Delta_1 \in F$,
at most $(p - 1)^2 (p - 2)$ quadruples in `AltEvalQuad p` satisfy the forgery equation. -/
theorem card_alt_solutions_le_sharp {p : ℕ} [Fact p.Prime] (h2p : 2 < p) {F : Type*} [Field F]
    [Algebra (ZMod p) F] (j : Fin 2) {Δ₀ : F} (hΔ₀ : Δ₀ ≠ 0) (Δ₁ : F) :
    Nat.card {u : AltEvalQuad p // altReconCoeff j u.1 • Δ₀ = altReconCoeff j u.2 • Δ₁} ≤
      (p - 1) ^ 2 * (p - 2) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfiber : ∀ ũ : AltEvalPair p,
      (Finset.univ.filter fun u : AltEvalPair p ↦
        altReconCoeff j u • Δ₀ = altReconCoeff j ũ • Δ₁).card ≤ p - 1 := fun ũ ↦ by
    by_cases hex : ∃ u₀ : AltEvalPair p, altReconCoeff j u₀ • Δ₀ = altReconCoeff j ũ • Δ₁
    · obtain ⟨u₀, hu₀⟩ := hex
      refine le_trans (Finset.card_le_card fun u hu ↦ ?_)
        (card_altEvalPair_reconCoeffA_eq_le (reconCoeffA (u₀.val.1 : ZMod p) (u₀.val.2 : ZMod p)))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (altReconCoeff_eq_iff j u u₀).1 ((zmod_smul_eq_smul_iff hΔ₀).1 (hu.trans hu₀.symm))
    · push Not at hex
      rw [Finset.filter_eq_empty_iff.2 fun u _ ↦ hex u, Finset.card_empty]
      exact Nat.zero_le _
  have hsum :
      (Finset.univ.filter fun u : AltEvalQuad p ↦
        altReconCoeff j u.1 • Δ₀ = altReconCoeff j u.2 • Δ₁).card =
      ∑ ũ : AltEvalPair p,
        (Finset.univ.filter fun u : AltEvalPair p ↦
          altReconCoeff j u • Δ₀ = altReconCoeff j ũ • Δ₁).card := by
    simp_rw [Finset.card_filter]; rw [Fintype.sum_prod_type_right]
  rw [hsum]
  calc
    _ ≤ ∑ _ũ : AltEvalPair p, (p - 1) := Finset.sum_le_sum fun ũ _ ↦ hfiber ũ
    _ = (p - 1) ^ 2 * (p - 2) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, card_altEvalPair p h2p]; ring

/-- Sharp verifiability bound for scheme $\mathbb{A}$: for any odd prime $p > 2$,
$\mathbb{A}$ is information-theoretically $(1, \frac{1}{p - 2})$-verifiable. -/
theorem schemeAlt_isITVerifiable_sharp (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (m : ℕ) (h2p : 2 < p) :
    (schemeAlt p F m h2p).IsITVerifiable (1 / ((p : ℝ) - 2)) :=
  schemeAlt_isITVerifiable_of_card_le h2p (B := (p - 1) ^ 2 * (p - 2))
    (fun j _ hΔ₀ Δ₁ ↦ card_alt_solutions_le_sharp h2p j hΔ₀ Δ₁) (alt_sharp_ratio_eq h2p)

/-! ### Schwartz–Zippel Polynomial Bound and Theorem 4 -/

/-- The bivariate-difference error polynomial
$H(u_1, u_2, \tilde{u}_1, \tilde{u}_2) = \tilde{u}_2 (u_2 - u_1) \Delta_1 -
u_2 (\tilde{u}_2 - \tilde{u}_1) \Delta_0$ from the proof of Theorem 4 (Section 4). -/
noncomputable def altErrorPoly {F : Type*} [CommRing F] (Δ₀ Δ₁ : F) : MvPolynomial (Fin 4) F :=
  MvPolynomial.C Δ₁ * (MvPolynomial.X 3 * (MvPolynomial.X 1 - MvPolynomial.X 0)) -
    MvPolynomial.C Δ₀ * (MvPolynomial.X 1 * (MvPolynomial.X 3 - MvPolynomial.X 2))

theorem altErrorPoly_def {F : Type*} [CommRing F] (Δ₀ Δ₁ : F) :
    altErrorPoly Δ₀ Δ₁ =
      MvPolynomial.C Δ₁ * (MvPolynomial.X 3 * (MvPolynomial.X 1 - MvPolynomial.X 0)) -
        MvPolynomial.C Δ₀ * (MvPolynomial.X 1 * (MvPolynomial.X 3 - MvPolynomial.X 2)) := by
  rfl

/-- Whenever $\Delta_0 \neq 0$, the error polynomial `altErrorPoly Δ₀ Δ₁` is nonzero. -/
theorem altErrorPoly_ne_zero {F : Type*} [CommRing F] {Δ₀ Δ₁ : F} (hΔ₀ : Δ₀ ≠ 0) :
    altErrorPoly Δ₀ Δ₁ ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (![1, 1, 0, 1] : Fin 4 → F)) h0
  simp only [altErrorPoly_def, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    map_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at hev
  exact hΔ₀ (neg_eq_zero.1 (by simpa [sub_self, mul_zero, sub_zero, mul_one, zero_sub] using hev))

/-- The total degree of `altErrorPoly Δ₀ Δ₁` is at most `2`. -/
theorem altErrorPoly_totalDegree_le {F : Type*} [CommRing F] (Δ₀ Δ₁ : F) :
    (altErrorPoly Δ₀ Δ₁).totalDegree ≤ 2 := by
  have hX : ∀ k : Fin 4, (MvPolynomial.X k : MvPolynomial (Fin 4) F).totalDegree ≤ 1 := fun k ↦ by
    rcases subsingleton_or_nontrivial F with _ | _
    · simp [Subsingleton.elim (MvPolynomial.X k : MvPolynomial (Fin 4) F) 0]
    · simp [MvPolynomial.totalDegree_X]
  have hsub : ∀ p q : MvPolynomial (Fin 4) F,
      (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := fun p q ↦ by
    have hneg : (-q).totalDegree ≤ q.totalDegree := by
      rw [show -q = MvPolynomial.C (-1) * q by simp]
      exact le_trans (MvPolynomial.totalDegree_mul _ _)
        (by rw [MvPolynomial.totalDegree_C, zero_add])
    rw [sub_eq_add_neg]
    exact le_trans (MvPolynomial.totalDegree_add p (-q)) (max_le_max_left _ hneg)
  have hterm : ∀ (c : F) (a b d : Fin 4),
      (MvPolynomial.C c * (MvPolynomial.X a * (MvPolynomial.X b - MvPolynomial.X d))).totalDegree
        ≤ 2 := fun c a b d ↦ by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    have ha := hX a
    have hbd := le_trans (hsub (MvPolynomial.X b) (MvPolynomial.X d)) (max_le (hX b) (hX d))
    omega
  rw [altErrorPoly_def]
  exact le_trans (hsub _ _) (max_le (hterm _ _ _ _) (hterm _ _ _ _))

/-- Schwartz–Zippel polynomial root-count bound from the proof of Theorem 4 (Section 4):
$g \le 2 (p - 1)^3$. -/
theorem card_alt_solutions_le_schwartz_zippel {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] (j : Fin 2) {Δ₀ : F} (hΔ₀ : Δ₀ ≠ 0) (Δ₁ : F) :
    Nat.card {u : AltEvalQuad p // altReconCoeff j u.1 • Δ₀ = altReconCoeff j u.2 • Δ₁} ≤
      2 * (p - 1) ^ 3 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let φ : (ZMod p)ˣ → F := fun u ↦ algebraMap (ZMod p) F (u : ZMod p)
  have hφ_inj : Function.Injective φ := fun _ _ hab ↦
    Units.ext ((RingHom.injective (algebraMap (ZMod p) F)) hab)
  let S : Finset F := (Finset.univ : Finset (ZMod p)ˣ).image φ
  have hS_card : S.card = p - 1 := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime)]
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree (altErrorPoly_ne_zero (Δ₁ := Δ₁) hΔ₀) S
  have hdeg : ((altErrorPoly Δ₀ Δ₁).totalDegree : ℚ≥0) ≤ 2 := by
    exact_mod_cast altErrorPoly_totalDegree_le Δ₀ Δ₁
  have hS_pos : (0 : ℚ≥0) < (S.card : ℚ≥0) := by
    rw [hS_card]; exact_mod_cast Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hSZ_nat :
      (Finset.filter (fun f ↦ MvPolynomial.eval f (altErrorPoly Δ₀ Δ₁) = 0)
        (Fintype.piFinset fun _ : Fin 4 ↦ S)).card ≤ 2 * (p - 1) ^ 3 := by
    have hq :
        ((Finset.filter (fun f ↦ MvPolynomial.eval f (altErrorPoly Δ₀ Δ₁) = 0)
          (Fintype.piFinset fun _ : Fin 4 ↦ S)).card : ℚ≥0) ≤
          2 * ((p - 1 : ℕ) : ℚ≥0) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_right hSZ (pow_nonneg hS_pos.le 4)
      rw [div_mul_cancel₀ _ (pow_ne_zero 4 hS_pos.ne')] at hmul
      have hpow :
          ((altErrorPoly Δ₀ Δ₁).totalDegree : ℚ≥0) / (S.card : ℚ≥0) * (S.card : ℚ≥0) ^ 4 =
            ((altErrorPoly Δ₀ Δ₁).totalDegree : ℚ≥0) * (S.card : ℚ≥0) ^ 3 := by
        rw [show (S.card : ℚ≥0) ^ 4 = (S.card : ℚ≥0) * (S.card : ℚ≥0) ^ 3 by ring,
          ← mul_assoc, div_mul_cancel₀ _ hS_pos.ne']
      rw [hpow, hS_card] at hmul
      exact le_trans hmul (mul_le_mul_of_nonneg_right hdeg (pow_nonneg (Nat.cast_nonneg _) 3))
    exact_mod_cast hq
  refine le_trans ?_ hSZ_nat
  let emb : AltEvalQuad p → (Fin 4 → F) := fun u ↦
    if j = 0 then ![φ u.1.val.1, φ u.1.val.2, φ u.2.val.1, φ u.2.val.2]
    else ![φ u.1.val.2, φ u.1.val.1, φ u.2.val.2, φ u.2.val.1]
  have hemb_inj : Function.Injective emb := fun u v huv ↦ by
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · simp only [emb, ↓reduceIte] at huv
      exact Prod.ext
        (Subtype.ext (Prod.ext (hφ_inj (congrFun huv 0)) (hφ_inj (congrFun huv 1))))
        (Subtype.ext (Prod.ext (hφ_inj (congrFun huv 2)) (hφ_inj (congrFun huv 3))))
    · have h01 : ¬((1 : Fin 2) = 0) := by decide
      simp only [emb, h01, ↓reduceIte] at huv
      exact Prod.ext
        (Subtype.ext (Prod.ext (hφ_inj (congrFun huv 1)) (hφ_inj (congrFun huv 0))))
        (Subtype.ext (Prod.ext (hφ_inj (congrFun huv 3)) (hφ_inj (congrFun huv 2))))
  refine Finset.card_le_card_of_injOn emb (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ hemb_inj h)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    Fintype.mem_piFinset] at hu ⊢
  have hmemS : ∀ a : (ZMod p)ˣ, φ a ∈ S := fun a ↦ Finset.mem_image_of_mem φ (Finset.mem_univ a)
  have hvanish : ∀ (a₁ a₂ b₁ b₂ : (ZMod p)ˣ), a₁ ≠ a₂ → b₁ ≠ b₂ →
      reconCoeffA (a₁ : ZMod p) (a₂ : ZMod p) • Δ₀ =
        reconCoeffA (b₁ : ZMod p) (b₂ : ZMod p) • Δ₁ →
      MvPolynomial.eval ![φ a₁, φ a₂, φ b₁, φ b₂] (altErrorPoly Δ₀ Δ₁) = 0 := by
    intro a₁ a₂ b₁ b₂ ha hb heq
    have hsubAF : φ a₂ - φ a₁ ≠ 0 := by
      rw [show φ a₂ - φ a₁ = algebraMap (ZMod p) F ((a₂ : ZMod p) - (a₁ : ZMod p)) by
        simp [φ, map_sub]]
      exact mt (map_eq_zero (algebraMap (ZMod p) F)).1 (sub_ne_zero.2 fun h ↦ ha (Units.ext h.symm))
    have hsubBF : φ b₂ - φ b₁ ≠ 0 := by
      rw [show φ b₂ - φ b₁ = algebraMap (ZMod p) F ((b₂ : ZMod p) - (b₁ : ZMod p)) by
        simp [φ, map_sub]]
      exact mt (map_eq_zero (algebraMap (ZMod p) F)).1 (sub_ne_zero.2 fun h ↦ hb (Units.ext h.symm))
    rw [reconCoeffA_def, reconCoeffA_def, Algebra.smul_def, Algebra.smul_def,
      map_div₀, map_div₀, map_sub, map_sub] at heq
    change (φ a₂ / (φ a₂ - φ a₁)) * Δ₀ = (φ b₂ / (φ b₂ - φ b₁)) * Δ₁ at heq
    have hcross := congrArg (fun z ↦ z * ((φ a₂ - φ a₁) * (φ b₂ - φ b₁))) heq
    have hL : φ a₂ / (φ a₂ - φ a₁) * Δ₀ * ((φ a₂ - φ a₁) * (φ b₂ - φ b₁)) =
        Δ₀ * (φ a₂ * (φ b₂ - φ b₁)) := by field_simp [hsubAF]
    have hR : φ b₂ / (φ b₂ - φ b₁) * Δ₁ * ((φ a₂ - φ a₁) * (φ b₂ - φ b₁)) =
        Δ₁ * (φ b₂ * (φ a₂ - φ a₁)) := by field_simp [hsubBF]
    rw [hL, hR] at hcross
    simp only [altErrorPoly_def, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact sub_eq_zero.2 hcross.symm
  rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · simp only [altReconCoeff_zero] at hu; simp only [emb, ↓reduceIte]
    exact ⟨fun k ↦ by fin_cases k <;> exact hmemS _,
      hvanish u.1.val.1 u.1.val.2 u.2.val.1 u.2.val.2 u.1.property u.2.property hu⟩
  · have h01 : ¬((1 : Fin 2) = 0) := by decide
    simp only [altReconCoeff_one] at hu; simp only [emb, h01, ↓reduceIte]
    rw [reconCoeffB_eq_reconCoeffA_swap, reconCoeffB_eq_reconCoeffA_swap] at hu
    exact ⟨fun k ↦ by fin_cases k <;> exact hmemS _,
      hvanish u.1.val.2 u.1.val.1 u.2.val.2 u.2.val.1 u.1.property.symm u.2.property.symm hu⟩

/-- Theorem 4 (Section 4): scheme $\mathbb{A}$ is information-theoretically
$(1, \frac{2 (p - 1)}{(p - 2)^2})$-verifiable, proved via the Schwartz–Zippel polynomial bound
`card_alt_solutions_le_schwartz_zippel`. -/
theorem schemeAlt_isITVerifiable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (m : ℕ) (h2p : 2 < p) :
    (schemeAlt p F m h2p).IsITVerifiable (2 * ((p : ℝ) - 1) / ((p : ℝ) - 2) ^ 2) :=
  schemeAlt_isITVerifiable_of_card_le h2p (B := 2 * (p - 1) ^ 3)
    (fun j _ hΔ₀ Δ₁ ↦ card_alt_solutions_le_schwartz_zippel j hΔ₀ Δ₁) (alt_sz_ratio_eq h2p)

/-- Sharpness of scheme $\mathbb{A}$'s verifiability: shifting both honest answers by `1 : F`
achieves winning probability exact $\frac{1}{p - 2}$. -/
theorem schemeAlt_verifiability_sharp (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (m : ℕ) (h2p : 2 < p) (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    ∃ A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × F),
      (((schemeAlt p F m h2p).expPriV A x i j) true).toReal = 1 / ((p : ℝ) - 2) := by
  have : Nonempty (AltEvalQuad p) := nonempty_altEvalQuad p h2p
  refine ⟨fun _ σ x' _ _ ↦ PMF.pure (innerProd σ.1 x' + 1, innerProd σ.2 x' + 1), ?_⟩
  rw [schemeAlt_expPriV_eq p F m h2p _ x i j]
  have hcard_exact :
      (Finset.univ.filter fun u : AltEvalQuad p ↦ altWinPred j (1 : F) (1 : F) u = true).card =
        (p - 1) ^ 2 * (p - 2) := by
    have hfilt :
        (Finset.univ.filter fun u : AltEvalQuad p ↦ altWinPred j (1 : F) (1 : F) u = true) =
          Finset.univ.filter fun u : AltEvalQuad p ↦
            reconCoeffA (u.1.val.1 : ZMod p) (u.1.val.2 : ZMod p) =
              reconCoeffA (u.2.val.1 : ZMod p) (u.2.val.2 : ZMod p) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, altWinPred_eq_true_iff, one_ne_zero,
        ne_eq, not_false_eq_true, zmod_smul_eq_smul_iff (one_ne_zero (α := F)),
        altReconCoeff_eq_iff]
    rw [hfilt, Finset.card_filter, Fintype.sum_prod_type_right]
    have hsum :
        (∑ ũ : AltEvalPair p,
          ∑ u : AltEvalPair p,
            if reconCoeffA (u.val.1 : ZMod p) (u.val.2 : ZMod p) =
                reconCoeffA (ũ.val.1 : ZMod p) (ũ.val.2 : ZMod p) then 1 else 0) =
        ∑ _ũ : AltEvalPair p, (p - 1) :=
      Finset.sum_congr rfl fun ũ _ ↦ by
        rw [← Finset.card_filter, card_altEvalPair_reconCoeffA_eq_exact ũ]
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_altEvalPair p h2p]; ring
  have hinner :
      ∀ σ : (Fin m → ZMod p) × (Fin m → ZMod p),
        ((PMF.pure (innerProd σ.1 x + 1, innerProd σ.2 x + 1)).bind fun π_hat ↦
          (PMF.uniformFintype (AltEvalQuad p)).map
            (altWinPred j (π_hat.1 - innerProd σ.1 x) (π_hat.2 - innerProd σ.2 x))) true =
          (((p - 1) ^ 2 * (p - 2) : ℕ) : ℝ≥0∞) *
            (((p - 1) ^ 2 * (p - 2) ^ 2 : ℕ) : ℝ≥0∞)⁻¹ := fun σ ↦ by
    rw [PMF.pure_bind]; simp only [add_sub_cancel_left]
    rw [map_uniformFintype_bool_eq_card_div, hcard_exact, card_altEvalQuad p h2p]
  rw [PMF.bind_apply]
  have hsum :
      (∑' σ : (Fin m → ZMod p) × (Fin m → ZMod p),
        (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))) σ *
          ((PMF.pure (innerProd σ.1 x + 1, innerProd σ.2 x + 1)).bind fun π_hat ↦
            (PMF.uniformFintype (AltEvalQuad p)).map
              (altWinPred j (π_hat.1 - innerProd σ.1 x) (π_hat.2 - innerProd σ.2 x))) true) =
        (((p - 1) ^ 2 * (p - 2) : ℕ) : ℝ≥0∞) *
          (((p - 1) ^ 2 * (p - 2) ^ 2 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp_rw [hinner]; rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← div_eq_mul_inv]
  exact alt_sharp_ratio_eq h2p

/-! ### Section 4 Comparisons Between $\Pi_1$ and $\mathbb{A}$ -/

/-- $\Pi_1$ achieves strictly smaller forgery probability than the sharp bound for $\mathbb{A}$:
$\frac{1}{p - 1} < \frac{1}{p - 2}$ for $p > 2$. -/
theorem pi1_eps_lt_alt_sharp_eps {p : ℕ} (h2p : 2 < p) :
    1 / ((p : ℝ) - 1) < 1 / ((p : ℝ) - 2) := by
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h2p
    linarith
  exact one_div_lt_one_div_of_lt hp2 (by linarith)

/-- The sharp bound for $\mathbb{A}$ is strictly smaller than the Schwartz–Zippel bound of
Theorem 4: $\frac{1}{p - 2} < \frac{2(p - 1)}{(p - 2)^2}$ for $p > 2$. -/
theorem alt_sharp_eps_lt_alt_eps {p : ℕ} (h2p : 2 < p) :
    1 / ((p : ℝ) - 2) < 2 * ((p : ℝ) - 1) / ((p : ℝ) - 2) ^ 2 := by
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast h2p
    linarith
  rw [div_lt_div_iff₀ hp2 (sq_pos_of_pos hp2)]; nlinarith

/-- $\Pi_1$ achieves strictly smaller forgery probability than Theorem 4's bound for $\mathbb{A}$:
$\frac{1}{p - 1} < \frac{2(p - 1)}{(p - 2)^2}$ for $p > 2$ (Section 4, Table 1). -/
theorem pi1_eps_lt_alt_eps {p : ℕ} (h2p : 2 < p) :
    1 / ((p : ℝ) - 1) < 2 * ((p : ℝ) - 1) / ((p : ℝ) - 2) ^ 2 :=
  lt_trans (pi1_eps_lt_alt_sharp_eps h2p) (alt_sharp_eps_lt_alt_eps h2p)

/-! ### Concrete Non-Vacuity Instantiation -/

/-- Joint non-vacuity witness for schemes $\Pi_0$, $\Pi_1$, and $\mathbb{A}$ on the prime field
$p = 5$, extension field $F = \mathbb{F}_{5^2}$, database size $m = 3$, and evaluation points
$u_1 = 1$, $u_2 = 2 \in \mathbb{F}_5^\times$. -/
theorem concrete_nonvacuity_pi0_pi1_alt :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∃ (u₁ u₂ : (ZMod 5)ˣ),
      u₁ ≠ u₂ ∧
      (schemePi0 5 (GaloisField 5 2) 3 u₁ u₂).IsCorrect ∧
      (schemePi0 5 (GaloisField 5 2) 3 u₁ u₂).IsPrivate ∧
      (schemePi1 5 (GaloisField 5 2) 3 u₁ u₂).IsCorrect ∧
      (schemePi1 5 (GaloisField 5 2) 3 u₁ u₂).IsPrivate ∧
      (schemePi1 5 (GaloisField 5 2) 3 u₁ u₂).IsITVerifiable (1 / ((5 : ℝ) - 1)) ∧
      (schemeAlt 5 (GaloisField 5 2) 3 (by decide)).IsCorrect ∧
      (schemeAlt 5 (GaloisField 5 2) 3 (by decide)).IsPrivate ∧
      (schemeAlt 5 (GaloisField 5 2) 3 (by decide)).IsITVerifiable (1 / ((5 : ℝ) - 2)) ∧
      (schemeAlt 5 (GaloisField 5 2) 3 (by decide)).IsITVerifiable
        (2 * ((5 : ℝ) - 1) / ((5 : ℝ) - 2) ^ 2) := by
  have h2ne0 : (2 : ZMod 5) ≠ 0 := by decide
  have h1ne2 : (1 : ZMod 5) ≠ (2 : ZMod 5) := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let u₁ : (ZMod 5)ˣ := 1
  let u₂ : (ZMod 5)ˣ := Units.mk0 (2 : ZMod 5) h2ne0
  have hu : u₁ ≠ u₂ := fun h ↦ h1ne2 (congrArg Units.val h)
  exact ⟨u₁, u₂, hu,
    schemePi0_isCorrect 5 (GaloisField 5 2) 3 hu,
    schemePi0_isPrivate 5 (GaloisField 5 2) 3 u₁ u₂,
    schemePi1_isCorrect 5 (GaloisField 5 2) 3 hu,
    schemePi1_isPrivate 5 (GaloisField 5 2) 3 u₁ u₂,
    schemePi1_isITVerifiable 5 (GaloisField 5 2) 3 hu,
    schemeAlt_isCorrect 5 (GaloisField 5 2) 3 (by decide),
    schemeAlt_isPrivate 5 (GaloisField 5 2) 3 (by decide),
    schemeAlt_isITVerifiable_sharp 5 (GaloisField 5 2) 3 (by decide),
    schemeAlt_isITVerifiable 5 (GaloisField 5 2) 3 (by decide)⟩

end Papers.arxiv_2301_11730
