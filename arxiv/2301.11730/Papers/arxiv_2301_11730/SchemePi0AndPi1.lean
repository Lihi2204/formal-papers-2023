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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2301_11730.Defs

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schemes $\Pi_0$ and $\Pi_1$ (`arXiv:2301.11730v3`, Sections 2.2 and 3.1)

This module formalizes the capacity-achieving non-verifiable two-server PIR scheme $\Pi_0$
(Section 2.2) and the information-theoretically privately verifiable two-server PIR scheme $\Pi_1$
(Section 3.1), together with their correctness, 1-privacy, download rates, non-verifiability of
$\Pi_0$, and Theorem 1 (information-theoretic $(1, \frac{1}{p-1})$-verifiability of $\Pi_1$ and
sharpness).

## Main declarations

- `schemePi0`, `schemePi0_isCorrect`, `schemePi0_isPrivate`, `schemePi0_not_verifiable`,
  `pi0_downloadRate`: two-server Shamir-based PIR scheme $\Pi_0$ (Section 2.2, Table 1).
- `schemePi1`, `schemePi1_isCorrect`, `schemePi1_vk_query_joint`, `schemePi1_isPrivate`,
  `pi1_downloadRate`: information-theoretically privately verifiable PIR scheme $\Pi_1$
  (Section 3.1).
- `schemePi1_isITVerifiable`, `schemePi1_verifiability_sharp`: Theorem 1 of Section 3.1,
  establishing that $\Pi_1$ is $(1, \frac{1}{p-1})$-verifiable and that the bound is sharp.

## Source correspondence

- `full_version.tex`, Section 2.2 (lines 203–221), Section 3.1
  (lines 287–385, Theorem 1), and Table 1 (lines 480–497).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11730

open scoped BigOperators ENNReal

/-! ### Private Algebraic and Probabilistic Helpers -/

private theorem zmod_smul_eq_zero_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {c : ZMod p} {x : F} :
    c • x = 0 ↔ c = 0 ∨ x = 0 := by
  rw [Algebra.smul_def, mul_eq_zero, map_eq_zero]

private theorem zmod_smul_cancel_left {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {c : ZMod p} (hc : c ≠ 0) {x y : F} :
    c • x = c • y ↔ x = y := by
  rw [Algebra.smul_def, Algebra.smul_def,
    mul_right_inj' (mt (map_eq_zero (algebraMap (ZMod p) F)).1 hc)]

private theorem zmod_units_smul_inj {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {d : F} (hd : d ≠ 0) {v₁ v₂ : (ZMod p)ˣ}
    (h : (v₁ : ZMod p) • d = (v₂ : ZMod p) • d) : v₁ = v₂ := by
  have hsub : ((v₁ : ZMod p) - (v₂ : ZMod p)) • d = 0 := by
    rw [sub_smul, h, sub_self]
  rcases zmod_smul_eq_zero_iff.1 hsub with h0 | h0
  · exact Units.ext (sub_eq_zero.1 h0)
  · exact absurd h0 hd

private theorem propDecide_eq_true_iff (P : Prop) :
    @decide P (Classical.propDecidable _) = true ↔ P := by
  simp

private theorem map_uniformFintype_bool_le_inv_card {α : Type*} [Fintype α] [Nonempty α]
    (P : α → Bool) (huniq : ∀ a b, P a = true → P b = true → a = b) :
    ((PMF.uniformFintype α).map P) true ≤ ((Fintype.card α : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply]
  by_cases hex : ∃ a, P a = true
  · obtain ⟨a₀, ha₀⟩ := hex
    rw [tsum_eq_single a₀]
    · simp [PMF.uniformFintype_apply, ha₀]
    · intro a ha
      have hPa : P a ≠ true := fun h ↦ ha (huniq a a₀ h ha₀)
      simp [hPa.symm]
  · push Not at hex
    refine (tsum_eq_zero_iff.2 fun a ↦ ?_).le.trans zero_le
    have hne : true ≠ P a := Ne.symm (hex a)
    simp [hne]

private theorem pmf_map_const_true {α : Type*} (q : PMF α) (f : α → Bool)
    (hf : ∀ a ∈ q.support, f a = true) :
    (q.map f) true = 1 := by
  rw [PMF.map_apply, ← q.tsum_coe]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ q.support
  · simp [hf a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    rw [ha, ite_self]

private theorem pmf_bind_congr_support {α β : Type*} (q : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ q.support, f a = g a) :
    q.bind f = q.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a ↦ ?_
  by_cases ha : a ∈ q.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    rw [ha, zero_mul, zero_mul]

private def pi1FiberEquiv {p : ℕ} [Fact p.Prime] {m : ℕ} (i : Fin m) (u : (ZMod p)ˣ)
    (v : (ZMod p)ˣ) :
    ((Fin m → ZMod p) × (Fin m → ZMod p)) ≃ ((Fin m → ZMod p) × (Fin m → ZMod p)) where
  toFun p' := (shamirQuery i p'.1 (u : ZMod p), scaledShamirQuery (v : ZMod p) i p'.2 (u : ZMod p))
  invFun q :=
    (fun k ↦ (u : ZMod p)⁻¹ * (q.1 k - if k = i then 1 else 0),
     fun k ↦ (u : ZMod p)⁻¹ * (q.2 k - if k = i then (v : ZMod p) else 0))
  left_inv p' := by
    ext k
    · simp only [shamirQuery_apply, add_sub_cancel_left, inv_mul_cancel_left₀ u.ne_zero]
    · simp only [scaledShamirQuery_apply, add_sub_cancel_left, inv_mul_cancel_left₀ u.ne_zero]
  right_inv q := by
    ext k
    · simp only [shamirQuery_apply, mul_inv_cancel_left₀ u.ne_zero, add_sub_cancel]
    · simp only [scaledShamirQuery_apply, mul_inv_cancel_left₀ u.ne_zero, add_sub_cancel]

/-! ### Section 2.2: Capacity-Achieving Two-Server PIR Scheme $\Pi_0$ -/

/-- The non-verifiable two-server linear secret-sharing PIR scheme $\Pi_0$ from Section 2.2,
achieving download rate $1/2$ with evaluation points `u₁, u₂ : (ZMod p)ˣ`. -/
noncomputable def schemePi0 (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) :
    TwoServerVerifiablePIR F m Unit (Fin m → ZMod p) Unit (ZMod p × ZMod p) F where
  queriesGen i :=
    (PMF.uniformFintype (Fin m → ZMod p)).map fun r ↦
      ((), shamirQuery i r (u₁ : ZMod p), shamirQuery i r (u₂ : ZMod p), (),
        ((u₁ : ZMod p), (u₂ : ZMod p)))
  answerGen _ σ x _ := innerProd σ x
  verify _ _ z₁ z₂ auxV :=
    some (reconCoeffA auxV.1 auxV.2 • z₁ + reconCoeffB auxV.1 auxV.2 • z₂)

@[simp]
theorem schemePi0_queriesGen (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (i : Fin m) :
    (schemePi0 p F m u₁ u₂).queriesGen i =
      (PMF.uniformFintype (Fin m → ZMod p)).map fun r ↦
        ((), shamirQuery i r (u₁ : ZMod p), shamirQuery i r (u₂ : ZMod p), (),
          ((u₁ : ZMod p), (u₂ : ZMod p))) := by
  rfl

@[simp]
theorem schemePi0_answerGen (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (j : Fin 2) (σ : Fin m → ZMod p) (x : Fin m → F) (auxA : Unit) :
    (schemePi0 p F m u₁ u₂).answerGen j σ x auxA = innerProd σ x := by
  rfl

@[simp]
theorem schemePi0_verify (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (i : Fin m) (vk : Unit) (z₁ z₂ : F)
    (auxV : ZMod p × ZMod p) :
    (schemePi0 p F m u₁ u₂).verify i vk z₁ z₂ auxV =
      some (reconCoeffA auxV.1 auxV.2 • z₁ + reconCoeffB auxV.1 auxV.2 • z₂) := by
  rfl

/-- Scheme $\Pi_0$ is correct whenever the two evaluation points `u₁` and `u₂` are distinct. -/
theorem schemePi0_isCorrect (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂) :
    (schemePi0 p F m u₁ u₂).IsCorrect := by
  rw [TwoServerVerifiablePIR.isCorrect_iff]
  intro i x out hout
  rw [schemePi0_queriesGen, PMF.mem_support_map_iff] at hout
  obtain ⟨r, -, rfl⟩ := hout
  have hne : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  simp only [schemePi0_verify, schemePi0_answerGen]
  exact congrArg some (recon_shamirQuery hne i r x)

/-- Marginal query distribution of $\Pi_0$ at server `j` is uniform on `Fin m → ZMod p`. -/
theorem schemePi0_queryMarginal (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (j : Fin 2) (i : Fin m) :
    (schemePi0 p F m u₁ u₂).queryMarginal j i = PMF.uniformFintype (Fin m → ZMod p) := by
  rw [TwoServerVerifiablePIR.queryMarginal_def, schemePi0_queriesGen, PMF.map_comp]
  fin_cases j
  · exact map_uniform_shamirQuery i u₁.ne_zero
  · exact map_uniform_shamirQuery i u₂.ne_zero

/-- Scheme $\Pi_0$ satisfies information-theoretic 1-privacy (Section 2.2). -/
theorem schemePi0_isPrivate (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) :
    (schemePi0 p F m u₁ u₂).IsPrivate := by
  rw [TwoServerVerifiablePIR.isPrivate_iff]
  intro i i' j
  rw [schemePi0_queryMarginal, schemePi0_queryMarginal]

/-- Scheme $\Pi_0$ provides no verifiability (Table 1, `Pr = 1`): shifting the honest answer by
`1 : F` persuades the client to output a forged file with probability `1`. -/
theorem schemePi0_not_verifiable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂) (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    ∃ A : PriVAdversary F m (Fin m → ZMod p) Unit F,
      (((schemePi0 p F m u₁ u₂).expPriV A x i j) true).toReal = 1 := by
  refine ⟨fun _ σ x' _ _ ↦ PMF.pure (innerProd σ x' + 1), ?_⟩
  have hne : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  rw [TwoServerVerifiablePIR.expPriV_def, schemePi0_queriesGen, PMF.bind_map]
  have hbind :
      ((PMF.uniformFintype (Fin m → ZMod p)).bind fun r ↦
        (PMF.pure (innerProd (if j = 0 then shamirQuery i r (u₁ : ZMod p)
            else shamirQuery i r (u₂ : ZMod p)) x + 1)).map fun π_hat ↦
          let π_h := innerProd (if j = 0 then shamirQuery i r (u₂ : ZMod p)
            else shamirQuery i r (u₁ : ZMod p)) x
          let y :=
            if j = 0 then
              (schemePi0 p F m u₁ u₂).verify i () π_hat π_h ((u₁ : ZMod p), (u₂ : ZMod p))
            else
              (schemePi0 p F m u₁ u₂).verify i () π_h π_hat ((u₁ : ZMod p), (u₂ : ZMod p))
          isForgedOutput (x i) y) true = 1 := by
    have hmap_eq :
        ((PMF.uniformFintype (Fin m → ZMod p)).bind fun r ↦
          (PMF.pure (innerProd (if j = 0 then shamirQuery i r (u₁ : ZMod p)
              else shamirQuery i r (u₂ : ZMod p)) x + 1)).map fun π_hat ↦
            let π_h := innerProd (if j = 0 then shamirQuery i r (u₂ : ZMod p)
              else shamirQuery i r (u₁ : ZMod p)) x
            let y :=
              if j = 0 then
                (schemePi0 p F m u₁ u₂).verify i () π_hat π_h ((u₁ : ZMod p), (u₂ : ZMod p))
              else
                (schemePi0 p F m u₁ u₂).verify i () π_h π_hat ((u₁ : ZMod p), (u₂ : ZMod p))
            isForgedOutput (x i) y) =
        (PMF.uniformFintype (Fin m → ZMod p)).map fun r ↦
          let π_hat := innerProd (if j = 0 then shamirQuery i r (u₁ : ZMod p)
            else shamirQuery i r (u₂ : ZMod p)) x + 1
          let π_h := innerProd (if j = 0 then shamirQuery i r (u₂ : ZMod p)
            else shamirQuery i r (u₁ : ZMod p)) x
          let y :=
            if j = 0 then
              (schemePi0 p F m u₁ u₂).verify i () π_hat π_h ((u₁ : ZMod p), (u₂ : ZMod p))
            else
              (schemePi0 p F m u₁ u₂).verify i () π_h π_hat ((u₁ : ZMod p), (u₂ : ZMod p))
          isForgedOutput (x i) y := by
      simp_rw [PMF.map, PMF.pure_bind]
      rfl
    rw [hmap_eq]
    refine pmf_map_const_true _ _ fun r _ ↦ ?_
    rw [isForgedOutput_eq_true_iff_exists]
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, schemePi0_verify]
      refine ⟨reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
          (innerProd (shamirQuery i r (u₁ : ZMod p)) x + 1) +
        reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
          innerProd (shamirQuery i r (u₂ : ZMod p)) x, rfl, ?_⟩
      have hrecon := recon_shamirQuery hne i r x
      have ha : reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) ≠ 0 :=
        reconCoeffA_ne_zero hne u₂.ne_zero
      have hdiff :
          reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
            (innerProd (shamirQuery i r (u₁ : ZMod p)) x + 1) +
          reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
            innerProd (shamirQuery i r (u₂ : ZMod p)) x =
          x i + reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) • (1 : F) := by
        rw [smul_add, ← hrecon]
        abel
      rw [hdiff, ne_eq, add_eq_left]
      intro h0
      rcases zmod_smul_eq_zero_iff.1 h0 with h | h
      · exact ha h
      · exact one_ne_zero h
    · dsimp only
      simp only [Fin.mk_one, Fin.one_eq_zero_iff, schemePi0_verify]
      refine ⟨reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
          innerProd (shamirQuery i r (u₁ : ZMod p)) x +
        reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
          (innerProd (shamirQuery i r (u₂ : ZMod p)) x + 1), ?_, ?_⟩
      · simp
      · have hrecon := recon_shamirQuery hne i r x
        have hb : reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) ≠ 0 :=
          reconCoeffB_ne_zero hne u₁.ne_zero
        have hdiff :
            reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p) •
              innerProd (shamirQuery i r (u₁ : ZMod p)) x +
            reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) •
              (innerProd (shamirQuery i r (u₂ : ZMod p)) x + 1) =
            x i + reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p) • (1 : F) := by
          rw [smul_add, ← hrecon]
          abel
        rw [hdiff, ne_eq, add_eq_left]
        intro h0
        rcases zmod_smul_eq_zero_iff.1 h0 with h | h
        · exact hb h
        · exact one_ne_zero h
  simpa [schemePi0_answerGen] using congrArg ENNReal.toReal hbind

/-- Download rate of $\Pi_0$ (Section 2.2, Table 1): file size $t \log p$ divided by download
cost $2 t \log p$ equals $1/2$. -/
theorem pi0_downloadRate {t : ℝ} {p : ℕ} (ht : 0 < t) (hp : 2 ≤ p) :
    (t * Real.log (p : ℝ)) / (2 * t * Real.log (p : ℝ)) = 1 / 2 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [ht0, hlog]

/-! ### Section 3.1: Information-Theoretical Privately Verifiable Scheme $\Pi_1$ -/

/-- The information-theoretically privately verifiable two-server PIR scheme $\Pi_1$
(Section 3.1). -/
noncomputable def schemePi1 (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) :
    TwoServerVerifiablePIR F m (ZMod p)ˣ
      ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (ZMod p × ZMod p) (F × F) where
  queriesGen i :=
    (PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map fun t ↦
      (t.1,
        (shamirQuery i t.2.1 (u₁ : ZMod p),
          scaledShamirQuery (t.1 : ZMod p) i t.2.2 (u₁ : ZMod p)),
        (shamirQuery i t.2.1 (u₂ : ZMod p),
          scaledShamirQuery (t.1 : ZMod p) i t.2.2 (u₂ : ZMod p)),
        (), ((u₁ : ZMod p), (u₂ : ZMod p)))
  answerGen _ σ x _ := (innerProd σ.1 x, innerProd σ.2 x)
  verify _ v π₁ π₂ auxV :=
    let a := reconCoeffA auxV.1 auxV.2
    let b := reconCoeffB auxV.1 auxV.2
    let A := a • π₁.1 + b • π₂.1
    let V := a • π₁.2 + b • π₂.2
    @ite _ ((v : ZMod p) • A = V) (Classical.propDecidable _) (some A) none

@[simp]
theorem schemePi1_queriesGen (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (i : Fin m) :
    (schemePi1 p F m u₁ u₂).queriesGen i =
      (PMF.uniformFintype ((ZMod p)ˣ × (Fin m → ZMod p) × (Fin m → ZMod p))).map fun t ↦
        (t.1,
          (shamirQuery i t.2.1 (u₁ : ZMod p),
            scaledShamirQuery (t.1 : ZMod p) i t.2.2 (u₁ : ZMod p)),
          (shamirQuery i t.2.1 (u₂ : ZMod p),
            scaledShamirQuery (t.1 : ZMod p) i t.2.2 (u₂ : ZMod p)),
          (), ((u₁ : ZMod p), (u₂ : ZMod p))) := by
  rfl

@[simp]
theorem schemePi1_answerGen (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (j : Fin 2)
    (σ : (Fin m → ZMod p) × (Fin m → ZMod p)) (x : Fin m → F) (auxA : Unit) :
    (schemePi1 p F m u₁ u₂).answerGen j σ x auxA = (innerProd σ.1 x, innerProd σ.2 x) := by
  rfl

@[simp]
theorem schemePi1_verify (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (i : Fin m) (v : (ZMod p)ˣ) (π₁ π₂ : F × F)
    (auxV : ZMod p × ZMod p) :
    (schemePi1 p F m u₁ u₂).verify i v π₁ π₂ auxV =
      @ite _
        ((v : ZMod p) • (reconCoeffA auxV.1 auxV.2 • π₁.1 + reconCoeffB auxV.1 auxV.2 • π₂.1) =
          reconCoeffA auxV.1 auxV.2 • π₁.2 + reconCoeffB auxV.1 auxV.2 • π₂.2)
        (Classical.propDecidable _)
        (some (reconCoeffA auxV.1 auxV.2 • π₁.1 + reconCoeffB auxV.1 auxV.2 • π₂.1))
        none := by
  rfl

/-- Scheme $\Pi_1$ is correct whenever the evaluation points `u₁` and `u₂` are distinct. -/
theorem schemePi1_isCorrect (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂) :
    (schemePi1 p F m u₁ u₂).IsCorrect := by
  rw [TwoServerVerifiablePIR.isCorrect_iff]
  intro i x out hout
  rw [schemePi1_queriesGen, PMF.mem_support_map_iff] at hout
  obtain ⟨⟨v, r, r_v⟩, -, rfl⟩ := hout
  have hne : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  simp only [schemePi1_verify, schemePi1_answerGen]
  rw [recon_shamirQuery hne i r x, recon_scaledShamirQuery hne (v : ZMod p) i r_v x]
  simp

/-- Key joint uniformity lemma for $\Pi_1$: the verification key `v` and the query `σ_j` received
by server `j` are jointly uniformly distributed on `(ZMod p)ˣ × Query`, hence independent of each
other and of the retrieval index `i`. -/
theorem schemePi1_vk_query_joint (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) (j : Fin 2) (i : Fin m) :
    ((schemePi1 p F m u₁ u₂).queriesGen i).map
        (fun out ↦ (out.1, if j = 0 then out.2.1 else out.2.2.1)) =
      PMF.uniformFintype ((ZMod p)ˣ × ((Fin m → ZMod p) × (Fin m → ZMod p))) := by
  rw [schemePi1_queriesGen, PMF.map_comp]
  fin_cases j
  · exact map_uniformFintype_fiberEquiv (pi1FiberEquiv i u₁)
  · exact map_uniformFintype_fiberEquiv (pi1FiberEquiv i u₂)

/-- Scheme $\Pi_1$ satisfies information-theoretic 1-privacy (Section 3.1). -/
theorem schemePi1_isPrivate (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]
    (m : ℕ) (u₁ u₂ : (ZMod p)ˣ) :
    (schemePi1 p F m u₁ u₂).IsPrivate := by
  rw [TwoServerVerifiablePIR.isPrivate_iff]
  intro i i' j
  have hmarg : ∀ idx : Fin m,
      (schemePi1 p F m u₁ u₂).queryMarginal j idx =
        (PMF.uniformFintype
          ((ZMod p)ˣ × ((Fin m → ZMod p) × (Fin m → ZMod p)))).map Prod.snd := by
    intro idx
    rw [TwoServerVerifiablePIR.queryMarginal_def, ← schemePi1_vk_query_joint p F m u₁ u₂ j idx,
      PMF.map_comp]
    rfl
  rw [hmarg i, hmarg i']

/-- Download rate of $\Pi_1$ (Section 3.1, Table 1): file size $t \log p$ divided by download
cost $4 t \log p$ equals $1/4$. -/
theorem pi1_downloadRate {t : ℝ} {p : ℕ} (ht : 0 < t) (hp : 2 ≤ p) :
    (t * Real.log (p : ℝ)) / (4 * t * Real.log (p : ℝ)) = 1 / 4 := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hlog : Real.log (p : ℝ) ≠ 0 := (Real.log_pos hp1).ne'
  have ht0 : t ≠ 0 := ht.ne'
  field_simp [ht0, hlog]

/-! ### Theorem 1: Information-Theoretic Verifiability of $\Pi_1$ and Sharpness -/

/-- Exact forgery reduction for $\Pi_1$: in `expPriV`, the verification predicate depends only on
the secret key `v`, the corrupted server's query `σ`, and the adversary's forged answer `π_hat`,
with `σ` and `v` independent and uniform. -/
private theorem schemePi1_expPriV_eq (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂)
    (A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × F))
    (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    (schemePi1 p F m u₁ u₂).expPriV A x i j =
      (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))).bind fun σ ↦
        (A j σ x i ()).bind fun π_hat ↦
          (PMF.uniformFintype (ZMod p)ˣ).map fun (v : (ZMod p)ˣ) ↦
            @decide
              (π_hat.1 - innerProd σ.1 x ≠ 0 ∧
                (v : ZMod p) • (π_hat.1 - innerProd σ.1 x) = π_hat.2 - innerProd σ.2 x)
              (Classical.propDecidable _) := by
  have hne : (u₁ : ZMod p) ≠ (u₂ : ZMod p) := fun h ↦ hu (Units.ext h)
  let Fkern : (ZMod p)ˣ × ((Fin m → ZMod p) × (Fin m → ZMod p)) → PMF Bool :=
    fun pvk ↦
      (A j pvk.2 x i ()).map fun π_hat ↦
        @decide
          (π_hat.1 - innerProd pvk.2.1 x ≠ 0 ∧
            (pvk.1 : ZMod p) • (π_hat.1 - innerProd pvk.2.1 x) = π_hat.2 - innerProd pvk.2.2 x)
          (Classical.propDecidable _)
  have hpoint :
      (schemePi1 p F m u₁ u₂).expPriV A x i j =
        ((schemePi1 p F m u₁ u₂).queriesGen i).bind
          (Fkern ∘ fun out ↦ (out.1, if j = 0 then out.2.1 else out.2.2.1)) := by
    rw [TwoServerVerifiablePIR.expPriV_def]
    refine pmf_bind_congr_support _ _ _ fun out hout ↦ ?_
    rw [schemePi1_queriesGen, PMF.mem_support_map_iff] at hout
    obtain ⟨⟨v, r, r_v⟩, -, rfl⟩ := hout
    dsimp only [Function.comp_apply, Fkern]
    congr 1
    funext π_hat
    apply Bool.eq_iff_iff.2
    rw [isForgedOutput_eq_true_iff_exists]
    have hrecon1 := recon_shamirQuery hne i r x
    have hrecon2 := recon_scaledShamirQuery hne (v : ZMod p) i r_v x
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · simp only [↓reduceIte, schemePi1_answerGen, schemePi1_verify, propDecide_eq_true_iff]
      set a : ZMod p := reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p)
      set b : ZMod p := reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p)
      set z₁ : F := innerProd (shamirQuery i r (u₁ : ZMod p)) x
      set z₂ : F := innerProd (shamirQuery i r (u₂ : ZMod p)) x
      set w₁ : F := innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₁ : ZMod p)) x
      set w₂ : F := innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₂ : ZMod p)) x
      have ha : a ≠ 0 := reconCoeffA_ne_zero hne u₂.ne_zero
      have hA : a • π_hat.1 + b • z₂ = x i + a • (π_hat.1 - z₁) := by
        rw [smul_sub, ← hrecon1]
        abel
      have hV : a • π_hat.2 + b • w₂ = (v : ZMod p) • x i + a • (π_hat.2 - w₁) := by
        rw [smul_sub, ← hrecon2]
        abel
      rw [hA, hV]
      constructor
      · rintro ⟨y', hy', hne'⟩
        split_ifs at hy' with hcond
        cases hy'
        have hne0 : a • (π_hat.1 - z₁) ≠ 0 := by
          intro h0
          apply hne'
          rw [h0, add_zero]
        have hd0 : π_hat.1 - z₁ ≠ 0 := fun h0 ↦ hne0 (by rw [h0, smul_zero])
        rw [smul_add, add_right_inj] at hcond
        have hcomm : (v : ZMod p) • (a • (π_hat.1 - z₁)) =
            a • ((v : ZMod p) • (π_hat.1 - z₁)) := by
          rw [smul_smul, mul_comm, ← smul_smul]
        rw [hcomm, zmod_smul_cancel_left ha] at hcond
        exact ⟨hd0, hcond⟩
      · rintro ⟨hd0, heq⟩
        have hcond : (v : ZMod p) • (x i + a • (π_hat.1 - z₁)) =
            (v : ZMod p) • x i + a • (π_hat.2 - w₁) := by
          rw [smul_add, smul_smul, mul_comm, ← smul_smul, heq]
        refine ⟨x i + a • (π_hat.1 - z₁), by simp [hcond], ?_⟩
        intro h0
        have ha0 : a • (π_hat.1 - z₁) = 0 := by
          simpa using congrArg (· - x i) h0
        rcases zmod_smul_eq_zero_iff.1 ha0 with h | h
        · exact ha h
        · exact hd0 h
    · have h01 : ¬((1 : Fin 2) = 0) := by decide
      simp only [h01, ↓reduceIte, schemePi1_answerGen, schemePi1_verify, propDecide_eq_true_iff]
      set a : ZMod p := reconCoeffA (u₁ : ZMod p) (u₂ : ZMod p)
      set b : ZMod p := reconCoeffB (u₁ : ZMod p) (u₂ : ZMod p)
      set z₁ : F := innerProd (shamirQuery i r (u₁ : ZMod p)) x
      set z₂ : F := innerProd (shamirQuery i r (u₂ : ZMod p)) x
      set w₁ : F := innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₁ : ZMod p)) x
      set w₂ : F := innerProd (scaledShamirQuery (v : ZMod p) i r_v (u₂ : ZMod p)) x
      have hb : b ≠ 0 := reconCoeffB_ne_zero hne u₁.ne_zero
      have hA : a • z₁ + b • π_hat.1 = x i + b • (π_hat.1 - z₂) := by
        rw [smul_sub, ← hrecon1]
        abel
      have hV : a • w₁ + b • π_hat.2 = (v : ZMod p) • x i + b • (π_hat.2 - w₂) := by
        rw [smul_sub, ← hrecon2]
        abel
      rw [hA, hV]
      constructor
      · rintro ⟨y', hy', hne'⟩
        split_ifs at hy' with hcond
        cases hy'
        have hne0 : b • (π_hat.1 - z₂) ≠ 0 := by
          intro h0
          apply hne'
          rw [h0, add_zero]
        have hd0 : π_hat.1 - z₂ ≠ 0 := fun h0 ↦ hne0 (by rw [h0, smul_zero])
        rw [smul_add, add_right_inj] at hcond
        have hcomm : (v : ZMod p) • (b • (π_hat.1 - z₂)) =
            b • ((v : ZMod p) • (π_hat.1 - z₂)) := by
          rw [smul_smul, mul_comm, ← smul_smul]
        rw [hcomm, zmod_smul_cancel_left hb] at hcond
        exact ⟨hd0, hcond⟩
      · rintro ⟨hd0, heq⟩
        have hcond : (v : ZMod p) • (x i + b • (π_hat.1 - z₂)) =
            (v : ZMod p) • x i + b • (π_hat.2 - w₂) := by
          rw [smul_add, smul_smul, mul_comm, ← smul_smul, heq]
        refine ⟨x i + b • (π_hat.1 - z₂), by simp [hcond], ?_⟩
        intro h0
        have hb0 : b • (π_hat.1 - z₂) = 0 := by
          simpa using congrArg (· - x i) h0
        rcases zmod_smul_eq_zero_iff.1 hb0 with h | h
        · exact hb h
        · exact hd0 h
  rw [hpoint, ← PMF.bind_map, schemePi1_vk_query_joint p F m u₁ u₂ j i]
  have hswap :
      PMF.uniformFintype ((ZMod p)ˣ × ((Fin m → ZMod p) × (Fin m → ZMod p))) =
        (PMF.uniformFintype (((Fin m → ZMod p) × (Fin m → ZMod p)) × (ZMod p)ˣ)).map
          Prod.swap :=
    (map_uniformFintype_equiv (Equiv.prodComm _ _)).symm
  rw [hswap, PMF.bind_map, uniformFintype_prod_eq_bind, PMF.bind_bind]
  congr 1
  funext σ
  rw [PMF.bind_map]
  exact PMF.bind_comm (PMF.uniformFintype (ZMod p)ˣ) (A j σ x i ()) fun (v : (ZMod p)ˣ) π_hat ↦
    PMF.pure (@decide
      (π_hat.1 - innerProd σ.1 x ≠ 0 ∧
        (v : ZMod p) • (π_hat.1 - innerProd σ.1 x) = π_hat.2 - innerProd σ.2 x)
      (Classical.propDecidable _))

/-- Theorem 1 (Section 3.1): scheme $\Pi_1$ is information-theoretically
$(1, \frac{1}{p - 1})$-verifiable for distinct evaluation points `u₁ ≠ u₂`. -/
theorem schemePi1_isITVerifiable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂) :
    (schemePi1 p F m u₁ u₂).IsITVerifiable (1 / ((p : ℝ) - 1)) := by
  rw [TwoServerVerifiablePIR.isITVerifiable_iff]
  intro A x i j
  rw [schemePi1_expPriV_eq p F m hu A x i j]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hε0 : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity
  refine toReal_bind_bool_le_const _ _ hε0 fun σ ↦ ?_
  refine toReal_bind_bool_le_const _ _ hε0 fun π_hat ↦ ?_
  have hle :
      ((PMF.uniformFintype (ZMod p)ˣ).map fun (v : (ZMod p)ˣ) ↦
        @decide
          (π_hat.1 - innerProd σ.1 x ≠ 0 ∧
            (v : ZMod p) • (π_hat.1 - innerProd σ.1 x) = π_hat.2 - innerProd σ.2 x)
          (Classical.propDecidable _)) true ≤
        ((Fintype.card (ZMod p)ˣ : ℕ) : ℝ≥0∞)⁻¹ := by
    refine map_uniformFintype_bool_le_inv_card _ fun v₁ v₂ h₁ h₂ ↦ ?_
    obtain ⟨hd0, heq₁⟩ := (propDecide_eq_true_iff _).1 h₁
    obtain ⟨-, heq₂⟩ := (propDecide_eq_true_iff _).1 h₂
    exact zmod_units_smul_inj hd0 (heq₁.trans heq₂.symm)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  rw [hcard] at hle
  have hp0 : (p - 1 : ℕ) ≠ 0 := Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt
  have hfin : (((p - 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (by exact_mod_cast hp0)
  have hreal := ENNReal.toReal_mono hfin hle
  rw [ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one, ← one_div] at hreal
  exact hreal

/-- Sharpness of Theorem 1: for every database `x`, index `i`, and corrupted server `j`, the
deterministic adversary shifting both responses by `1 : F` wins `expPriV` with exact probability
$\frac{1}{p - 1}$. -/
theorem schemePi1_verifiability_sharp (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [Algebra (ZMod p) F] (m : ℕ) {u₁ u₂ : (ZMod p)ˣ} (hu : u₁ ≠ u₂)
    (x : Fin m → F) (i : Fin m) (j : Fin 2) :
    ∃ A : PriVAdversary F m ((Fin m → ZMod p) × (Fin m → ZMod p)) Unit (F × F),
      (((schemePi1 p F m u₁ u₂).expPriV A x i j) true).toReal = 1 / ((p : ℝ) - 1) := by
  refine ⟨fun _ σ x' _ _ ↦ PMF.pure (innerProd σ.1 x' + 1, innerProd σ.2 x' + 1), ?_⟩
  rw [schemePi1_expPriV_eq p F m hu _ x i j]
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  have hinner :
      ∀ σ : (Fin m → ZMod p) × (Fin m → ZMod p),
        ((PMF.pure (innerProd σ.1 x + 1, innerProd σ.2 x + 1)).bind fun π_hat ↦
          (PMF.uniformFintype (ZMod p)ˣ).map fun (v : (ZMod p)ˣ) ↦
            @decide
              (π_hat.1 - innerProd σ.1 x ≠ 0 ∧
                (v : ZMod p) • (π_hat.1 - innerProd σ.1 x) = π_hat.2 - innerProd σ.2 x)
              (Classical.propDecidable _)) true =
          ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro σ
    rw [PMF.pure_bind, PMF.map_apply, tsum_eq_single (1 : (ZMod p)ˣ)]
    · simp [PMF.uniformFintype_apply, hcard]
    · intro v hv
      have hne : (v : ZMod p) • (1 : F) ≠ (1 : F) := by
        intro h1
        apply hv
        exact zmod_units_smul_inj (one_ne_zero (α := F)) (by simpa using h1)
      simp [hne]
  rw [PMF.bind_apply]
  have hsum :
      (∑' σ : (Fin m → ZMod p) × (Fin m → ZMod p),
        (PMF.uniformFintype ((Fin m → ZMod p) × (Fin m → ZMod p))) σ *
          ((PMF.pure (innerProd σ.1 x + 1, innerProd σ.2 x + 1)).bind fun π_hat ↦
            (PMF.uniformFintype (ZMod p)ˣ).map fun (v : (ZMod p)ˣ) ↦
              @decide
                (π_hat.1 - innerProd σ.1 x ≠ 0 ∧
                  (v : ZMod p) • (π_hat.1 - innerProd σ.1 x) = π_hat.2 - innerProd σ.2 x)
                (Classical.propDecidable _)) true) =
        ((p - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hsum, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one, one_div]

end Papers.arxiv_2301_11730
