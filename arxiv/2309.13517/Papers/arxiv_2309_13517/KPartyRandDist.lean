module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Lifting
   Theorems Meet Information Complexity: Known and New Lower Bounds of Set-disjointness",
   arXiv:2309.13517, https://arxiv.org/abs/2309.13517. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.MutualInformation
public import Papers.arxiv_2309_13517.Defs
public import Papers.arxiv_2309_13517.Preliminary
import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy
import CslibFrontier.Probability.Hellinger
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hard distribution, density, and bias lemmas for k-party unique-disjointness

This module formalizes the first half of Section 4 (`randomize.tex:1-231`) and Appendix A
(`appendix.tex`) of `arXiv:2309.13517`:

- Hard input distributions `distQ` (`Q`), `distPAt` (`P | B = 1, ℓ = i`), and `distP` (`P`)
  from Definition `hard_distribution` (`randomize.tex:8-19`), plus the average density
  `avgDensity` (`E^I = -I(Q_I, W_I : R | W_{I^c})`).
- Coordinate bias `coordBias`, rectangle bias `rectBias`, and overall bias `overallBias`
  (conditioning on `ℓ = i`, matching `appendix.tex:23, 28, 87, 91`), together with a compiling
  counterexample `literal_bias_counterexample` showing that omitting `ℓ = i` in the printed
  Definition 4.6 (`randomize.tex:179`) refutes Lemmas `Projection_lemma` and `and_ic`.
- Lemmas `error_bias` and `Bias_lemma` / `lemma: 6.1` (`error_bias_and_bias_lemma`), proved via
  `weighted_ratio_le_sum_ratio` (Appendix A Lemma `convexityinequality`).
-/

public section

namespace Papers.arxiv_2309_13517

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped ENNReal

section HardDist

variable {k n : ℕ}

/-- Construct a `no`-instance of `k-UDISJ` from coordinates `w : Fin n → Fin k` and bits
`a : Fin n → Bool`: `x j i = (w i == j) && a i` (`randomize.tex:12-13`). -/
def mkNoInput (w : Fin n → Fin k) (a : Fin n → Bool) : Fin k → Fin n → Bool :=
  fun j i ↦ decide (w i = j) && a i

theorem mkNoInput_apply (w : Fin n → Fin k) (a : Fin n → Bool) (j : Fin k) (i : Fin n) :
    mkNoInput w a j i = (decide (w i = j) && a i) := by
  rw [mkNoInput]

/-- Construct a `yes`-instance of `k-UDISJ` intersecting at coordinate `ℓ`: set column `ℓ` to
all-ones and keep all other columns equal to `mkNoInput w a` (`randomize.tex:14`). -/
def mkYesInput (w : Fin n → Fin k) (a : Fin n → Bool) (ℓ : Fin n) : Fin k → Fin n → Bool :=
  fun j i ↦ if i = ℓ then true else mkNoInput w a j i

theorem mkYesInput_apply (w : Fin n → Fin k) (a : Fin n → Bool) (ℓ : Fin n) (j : Fin k)
    (i : Fin n) :
    mkYesInput w a ℓ j i = if i = ℓ then true else mkNoInput w a j i := by
  rw [mkYesInput]

/-- Combined input map for the hard distribution `P`: output `mkYesInput w a ℓ` when `b = true`,
and `mkNoInput w a` when `b = false`. -/
def mkFullInput (b : Bool) (ℓ : Fin n) (w : Fin n → Fin k) (a : Fin n → Bool) :
    Fin k → Fin n → Bool :=
  if b then mkYesInput w a ℓ else mkNoInput w a

theorem mkNoInput_mem_kNoInstances (w : Fin n → Fin k) (a : Fin n → Bool) :
    mkNoInput w a ∈ kNoInstances k (Fin n) := by
  rw [mem_kNoInstances]
  intro i
  have hsub : (Finset.univ.filter fun j : Fin k ↦ mkNoInput w a j i = true) ⊆ {w i} := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    simp only [mkNoInput, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Finset.mem_singleton.mpr h.1.symm
  rw [coordOnes_eq]
  exact (Finset.card_le_card hsub).trans (by simp)

theorem mkYesInput_mem_kYesInstancesAt (w : Fin n → Fin k) (a : Fin n → Bool) (ℓ : Fin n) :
    mkYesInput w a ℓ ∈ kYesInstancesAt k ℓ := by
  rw [mem_kYesInstancesAt]
  refine ⟨fun j ↦ by simp [mkYesInput], fun m hm ↦ ?_⟩
  have hflt : (Finset.univ.filter fun j : Fin k ↦ mkYesInput w a ℓ j m = true) =
      Finset.univ.filter fun j : Fin k ↦ mkNoInput w a j m = true := by
    ext j; simp [mkYesInput, hm]
  have hle := mem_kNoInstances.mp (mkNoInput_mem_kNoInstances w a) m
  rw [coordOnes_eq, hflt]
  rwa [coordOnes_eq] at hle

theorem kUDISJFun_mkNoInput (hk : 2 ≤ k) (w : Fin n → Fin k) (a : Fin n → Bool) :
    kUDISJFun k n (mkNoInput w a) = false :=
  kUDISJFun_eq_false hk (mkNoInput_mem_kNoInstances w a)

theorem kUDISJFun_mkYesInput (w : Fin n → Fin k) (a : Fin n → Bool) (ℓ : Fin n) :
    kUDISJFun k n (mkYesInput w a ℓ) = true :=
  kUDISJFun_eq_true (mem_kYesInstances.mpr ⟨ℓ, mkYesInput_mem_kYesInstancesAt w a ℓ⟩)

theorem mkNoInput_inj_snd :
    Function.Injective fun p : (Fin n → Fin k) × (Fin n → Bool) ↦ (mkNoInput p.1 p.2, p.1) := by
  rintro ⟨w₁, a₁⟩ ⟨w₂, a₂⟩ heq
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨hx, rfl⟩
  congr 1
  funext i
  have hi := congrFun (congrFun hx (w₁ i)) i
  simpa [mkNoInput] using hi

/-- Uniform sample distribution over `(W, A) ∈ [k]^n × {0,1}^n`. -/
noncomputable def waDist (k n : ℕ) [NeZero k] :
    PMF ((Fin n → Fin k) × (Fin n → Bool)) :=
  PMF.uniformOfFintype ((Fin n → Fin k) × (Fin n → Bool))

theorem waDist_eq (k n : ℕ) [NeZero k] :
    waDist k n = PMF.uniformOfFintype ((Fin n → Fin k) × (Fin n → Bool)) := by
  rw [waDist]

/-- Distribution `Q = (P | B = 0)` on `no`-instances (`randomize.tex:18`). -/
noncomputable def distQ (k n : ℕ) [NeZero k] : PMF (Fin k → Fin n → Bool) :=
  (waDist k n).map fun p ↦ mkNoInput p.1 p.2

theorem distQ_eq (k n : ℕ) [NeZero k] :
    distQ k n = (waDist k n).map fun p ↦ mkNoInput p.1 p.2 := by
  rw [distQ]

/-- Distribution `(P | B = 1, ℓ)` on `yes`-instances intersecting at `ℓ`. -/
noncomputable def distPAt (k n : ℕ) [NeZero k] (ℓ : Fin n) :
    PMF (Fin k → Fin n → Bool) :=
  (waDist k n).map fun p ↦ mkYesInput p.1 p.2 ℓ

/-- Full uniform sample distribution over `(B, ℓ, W, A)`. -/
noncomputable def distPFull (k n : ℕ) [NeZero k] [NeZero n] :
    PMF (Bool × Fin n × (Fin n → Fin k) × (Fin n → Bool)) :=
  PMF.uniformOfFintype (Bool × Fin n × (Fin n → Fin k) × (Fin n → Bool))

/-- Hard distribution `P` on `D₀ ∪ D_*` (Definition `hard_distribution`, `randomize.tex:8-19`). -/
noncomputable def distP (k n : ℕ) [NeZero k] [NeZero n] : PMF (Fin k → Fin n → Bool) :=
  (distPFull k n).map fun t ↦ mkFullInput t.1 t.2.1 t.2.2.1 t.2.2.2

theorem distP_support_subset_domain [NeZero k] [NeZero n] :
    ∀ x ∈ (distP k n).support, x ∈ kUDISJDomain k n := by
  intro x hx
  rw [distP, PMF.mem_support_map_iff] at hx
  obtain ⟨⟨b, ℓ, w, a⟩, _, rfl⟩ := hx
  rw [mem_kUDISJDomain_iff]
  cases b
  · exact Or.inl (mkNoInput_mem_kNoInstances w a)
  · exact Or.inr (mem_kYesInstances.mpr ⟨ℓ, mkYesInput_mem_kYesInstancesAt w a ℓ⟩)

/-- Leaf rectangle distribution `R_C` induced by `Q` (`randomize.tex:31-37`). -/
noncomputable def leafDistQ [NeZero k]
    (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool) : PMF (Fin C.leafCount) :=
  (distQ k n).map C.leaf

theorem leafDistQ_eq [NeZero k]
    (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool) :
    leafDistQ C = (distQ k n).map C.leaf := by
  rw [leafDistQ]

/-- Restrict a `k`-party input `x` to a coordinate subset `I ⊆ Fin n`. -/
def projX (I : Finset (Fin n)) (x : Fin k → Fin n → Bool) : Fin k → I → Bool :=
  fun j m ↦ x j m.1

theorem projX_apply (I : Finset (Fin n)) (x : Fin k → Fin n → Bool) (j : Fin k) (m : I) :
    projX I x j m = x j m.1 := by
  rw [projX]

/-- Restrict `w : Fin n → Fin k` to a coordinate subset `I ⊆ Fin n`. -/
def projW (I : Finset (Fin n)) (w : Fin n → Fin k) : I → Fin k :=
  fun m ↦ w m.1

theorem projW_apply (I : Finset (Fin n)) (w : Fin n → Fin k) (m : I) :
    projW I w m = w m.1 := by
  rw [projW]

/-- Average density `E^I = -I(Q_I, W_I : R_C | W_{I^c})` (Definition 4.5,
`randomize.tex:155-167`). -/
noncomputable def avgDensity [NeZero k]
    (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool) (I : Finset (Fin n)) : ℝ :=
  -condMutualInfo ((waDist k n).map fun p ↦
    (projW Iᶜ p.1, (projX I (mkNoInput p.1 p.2), projW I p.1), C.leaf (mkNoInput p.1 p.2)))

theorem avgDensity_eq [NeZero k]
    (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool) (I : Finset (Fin n)) :
    avgDensity C I = -condMutualInfo ((waDist k n).map fun p ↦
      (projW Iᶜ p.1, (projX I (mkNoInput p.1 p.2), projW I p.1),
        C.leaf (mkNoInput p.1 p.2))) := by
  rw [avgDensity]

theorem avgDensity_nonpos [NeZero k]
    (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool) (I : Finset (Fin n)) :
    avgDensity C I ≤ 0 :=
  neg_nonpos.mpr (condMutualInfo_nonneg _)

/-- At `I = Finset.univ`, `-avgDensity C Finset.univ = I(Q, W : R_C)`. -/
theorem neg_avgDensity_univ [NeZero k]
    (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool) :
    -avgDensity C Finset.univ =
      mutualInfo ((waDist k n).map fun p ↦
        ((mkNoInput p.1 p.2, p.1), C.leaf (mkNoInput p.1 p.2))) := by
  unfold avgDensity
  rw [neg_neg, condMutualInfo_map, mutualInfo_map]
  have : Subsingleton (↥((Finset.univ : Finset (Fin n))ᶜ) → Fin k) :=
    ⟨fun f g ↦ funext fun ⟨m, hm⟩ ↦ False.elim (by simp at hm)⟩
  have hE0 : entropy ((waDist k n).map fun p ↦ projW (Finset.univ : Finset (Fin n))ᶜ p.1) = 0 :=
    entropy_eq_zero_of_subsingleton_support _ (Set.subsingleton_of_subsingleton)
  let e1 : ((Fin k → Fin n → Bool) × (Fin n → Fin k)) →
      ((↥((Finset.univ : Finset (Fin n))ᶜ) → Fin k) ×
        ((Fin k → ↥(Finset.univ : Finset (Fin n)) → Bool) ×
          (↥(Finset.univ : Finset (Fin n)) → Fin k))) :=
    fun q ↦ (fun ⟨m, hm⟩ ↦ False.elim (by simp at hm),
      (fun j m ↦ q.1 j m.1, fun m ↦ q.2 m.1))
  have he1 : Function.Injective e1 := by
    rintro ⟨x₁, w₁⟩ ⟨x₂, w₂⟩ h
    simp only [e1, Prod.mk.injEq] at h
    refine Prod.ext (funext fun j ↦ funext fun m ↦ ?_) (funext fun m ↦ ?_)
    · exact congrFun (congrFun h.2.1 j) ⟨m, Finset.mem_univ m⟩
    · exact congrFun h.2.2 ⟨m, Finset.mem_univ m⟩
  have hH1 :
      entropy ((waDist k n).map fun p ↦
        (projW (Finset.univ : Finset (Fin n))ᶜ p.1,
          (projX Finset.univ (mkNoInput p.1 p.2), projW Finset.univ p.1))) =
        entropy ((waDist k n).map fun p ↦ (mkNoInput p.1 p.2, p.1)) :=
    entropy_map_eq_of_comp (waDist k n) he1 fun _ _ ↦ by
      refine Prod.ext (Subsingleton.elim _ _) rfl
  let e2 : Fin C.leafCount →
      ((↥((Finset.univ : Finset (Fin n))ᶜ) → Fin k) × Fin C.leafCount) :=
    fun r ↦ (fun ⟨m, hm⟩ ↦ False.elim (by simp at hm), r)
  have he2 : Function.Injective e2 := fun _ _ h ↦ (Prod.mk.inj h).2
  have hH2 :
      entropy ((waDist k n).map fun p ↦
        (projW (Finset.univ : Finset (Fin n))ᶜ p.1, C.leaf (mkNoInput p.1 p.2))) =
        entropy ((waDist k n).map fun p ↦ C.leaf (mkNoInput p.1 p.2)) :=
    entropy_map_eq_of_comp (waDist k n) he2 fun _ _ ↦ by
      refine Prod.ext (Subsingleton.elim _ _) rfl
  let e3 : (((Fin k → Fin n → Bool) × (Fin n → Fin k)) × Fin C.leafCount) →
      ((↥((Finset.univ : Finset (Fin n))ᶜ) → Fin k) ×
        ((Fin k → ↥(Finset.univ : Finset (Fin n)) → Bool) ×
          (↥(Finset.univ : Finset (Fin n)) → Fin k)) × Fin C.leafCount) :=
    fun q ↦ (fun ⟨m, hm⟩ ↦ False.elim (by simp at hm),
      ((fun j m ↦ q.1.1 j m.1, fun m ↦ q.1.2 m.1), q.2))
  have he3 : Function.Injective e3 := by
    rintro ⟨⟨x₁, w₁⟩, r₁⟩ ⟨⟨x₂, w₂⟩, r₂⟩ h
    simp only [e3, Prod.mk.injEq] at h
    refine Prod.ext (Prod.ext (funext fun j ↦ funext fun m ↦ ?_) (funext fun m ↦ ?_)) h.2.2
    · exact congrFun (congrFun h.2.1.1 j) ⟨m, Finset.mem_univ m⟩
    · exact congrFun h.2.1.2 ⟨m, Finset.mem_univ m⟩
  have hH3 :
      entropy ((waDist k n).map fun p ↦
        (projW (Finset.univ : Finset (Fin n))ᶜ p.1,
          (projX Finset.univ (mkNoInput p.1 p.2), projW Finset.univ p.1),
          C.leaf (mkNoInput p.1 p.2))) =
        entropy ((waDist k n).map fun p ↦
          ((mkNoInput p.1 p.2, p.1), C.leaf (mkNoInput p.1 p.2))) :=
    entropy_map_eq_of_comp (waDist k n) he3 fun _ _ ↦ by
      refine Prod.ext (Subsingleton.elim _ _) rfl
  rw [hE0, hH1, hH2, hH3]
  ring

end HardDist

/-! ## Bias definitions, Bias Lemma, and literal-formula counterexample -/

section BiasAndErrors

/-- Observed conditioning `(x*, ρ) = (Q_{I \ {i}}, W_{I^c})` for coordinate `i ∈ I`. -/
def obsPair {k n : ℕ} (I : Finset (Fin n)) (i : Fin n) (w : Fin n → Fin k) (a : Fin n → Bool) :
    (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k) :=
  (projX (I.erase i) (mkNoInput w a), projW Iᶜ w)

theorem obsPair_eq {k n : ℕ} (I : Finset (Fin n)) (i : Fin n) (w : Fin n → Fin k)
    (a : Fin n → Bool) :
    obsPair I i w a = (projX (I.erase i) (mkNoInput w a), projW Iᶜ w) := by
  rw [obsPair]

/-- Marginal distribution of `(Q_{I \ {i}}, W_{I^c})` under `Q`. -/
noncomputable def obsDistQ (k n : ℕ) [NeZero k] (I : Finset (Fin n)) (i : Fin n) :
    PMF ((Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) :=
  (waDist k n).map fun p ↦ obsPair I i p.1 p.2

theorem obsDistQ_eq (k n : ℕ) [NeZero k] (I : Finset (Fin n)) (i : Fin n) :
    obsDistQ k n I i = (waDist k n).map fun p ↦ obsPair I i p.1 p.2 := by
  rw [obsDistQ]

variable {k n : ℕ} [NeZero k]

/-- Joint mass `Pr_Q[obs = u, R_C = R]`. -/
noncomputable def qMass (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (R : Fin C.leafCount) : ℝ :=
  (((waDist k n).map fun p ↦ (obsPair I i p.1 p.2, C.leaf (mkNoInput p.1 p.2))) (u, R)).toReal

theorem qMass_eq (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (R : Fin C.leafCount) :
    qMass C I i u R =
      (((waDist k n).map fun p ↦
        (obsPair I i p.1 p.2, C.leaf (mkNoInput p.1 p.2))) (u, R)).toReal := by
  rw [qMass]

/-- Joint mass `Pr_{P | B = 1, ℓ = i}[obs = u, R_C = R]`. -/
noncomputable def pMass (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (R : Fin C.leafCount) : ℝ :=
  (((waDist k n).map fun p ↦ (obsPair I i p.1 p.2, C.leaf (mkYesInput p.1 p.2 i))) (u, R)).toReal

theorem pMass_eq (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (R : Fin C.leafCount) :
    pMass C I i u R =
      (((waDist k n).map fun p ↦
        (obsPair I i p.1 p.2, C.leaf (mkYesInput p.1 p.2 i))) (u, R)).toReal := by
  rw [pMass]

/-- Coordinate bias `γ_{i, ρ, R}^I(x*)` (Definition 4.6 repaired with `ℓ = i` conditioning,
matching `appendix.tex:23, 28, 87, 91`): `pMass / (pMass + qMass)`. -/
noncomputable def coordBias (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (R : Fin C.leafCount) : ℝ :=
  pMass C I i u R / (pMass C I i u R + qMass C I i u R)

theorem coordBias_eq (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n)
    (u : (Fin k → ↥(I.erase i) → Bool) × (↥(Iᶜ) → Fin k)) (R : Fin C.leafCount) :
    coordBias C I i u R = pMass C I i u R / (pMass C I i u R + qMass C I i u R) := by
  rw [coordBias]

/-- Rectangle bias `γ_{i, R}^I = E_{(x*, ρ) | R}[γ_{i, ρ, R}^I(x*)]` (`randomize.tex:184`). -/
noncomputable def rectBias (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (R : Fin C.leafCount) : ℝ :=
  (∑ u, qMass C I i u R * coordBias C I i u R) / (leafDistQ C R).toReal

theorem rectBias_eq (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (R : Fin C.leafCount) :
    rectBias C I i R = (∑ u, qMass C I i u R * coordBias C I i u R) / (leafDistQ C R).toReal := by
  rw [rectBias]

/-- Overall bias `γ_i^I = E_{R ~ R_C}[γ_{i, R}^I]` (`randomize.tex:190`). -/
noncomputable def overallBias (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) : ℝ :=
  ∑ R : Fin C.leafCount, (leafDistQ C R).toReal * rectBias C I i R

theorem overallBias_eq (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) :
    overallBias C I i = ∑ R : Fin C.leafCount, (leafDistQ C R).toReal * rectBias C I i R := by
  rw [overallBias]

theorem sum_qMass_eq (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (R : Fin C.leafCount) :
    ∑ u, qMass C I i u R = (leafDistQ C R).toReal := by
  classical
  unfold qMass leafDistQ distQ
  have h1 : (∑ u, ((waDist k n).map fun p ↦
        (obsPair I i p.1 p.2, C.leaf (mkNoInput p.1 p.2))) (u, R)) =
      ((waDist k n).map (fun p ↦ C.leaf (mkNoInput p.1 p.2))) R := by
    have hmap : ((waDist k n).map fun p ↦ C.leaf (mkNoInput p.1 p.2)) =
        ((waDist k n).map fun p ↦ (obsPair I i p.1 p.2, C.leaf (mkNoInput p.1 p.2))).map
          Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hmap, PMF.map_apply, tsum_fintype]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp
  rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), h1, PMF.map_comp]
  rfl

private theorem sum_pMass_eq (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) (R : Fin C.leafCount) :
    ∑ u, pMass C I i u R = ((distPAt k n i).map C.leaf R).toReal := by
  classical
  unfold pMass distPAt
  have h1 : (∑ u, ((waDist k n).map fun p ↦
        (obsPair I i p.1 p.2, C.leaf (mkYesInput p.1 p.2 i))) (u, R)) =
      ((waDist k n).map fun p ↦ C.leaf (mkYesInput p.1 p.2 i)) R := by
    have hmap : ((waDist k n).map fun p ↦ C.leaf (mkYesInput p.1 p.2 i)) =
        ((waDist k n).map fun p ↦ (obsPair I i p.1 p.2, C.leaf (mkYesInput p.1 p.2 i))).map
          Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hmap, PMF.map_apply, tsum_fintype]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ by simp
  rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), h1, PMF.map_comp]
  rfl

/-- Unconditional leaf-level bias bound `∑_R q_R · (p_{R,i} / (p_{R,i} + q_R))`. -/
noncomputable def leafErrorBias (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool) (i : Fin n) :
    ℝ :=
  ∑ R : Fin C.leafCount,
    (leafDistQ C R).toReal *
      (((distPAt k n i).map C.leaf R).toReal /
        (((distPAt k n i).map C.leaf R).toReal + (leafDistQ C R).toReal))

/-- Convexity bound (`appendix.tex:94-97`): `overallBias C I i ≤ leafErrorBias C i` for EVERY
subset `I ⊆ Fin n` and every `i : Fin n`. -/
theorem overallBias_le_leafErrorBias (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool)
    (I : Finset (Fin n)) (i : Fin n) :
    overallBias C I i ≤ leafErrorBias C i := by
  unfold overallBias leafErrorBias
  refine Finset.sum_le_sum fun R _ ↦ ?_
  have hqnn : 0 ≤ (leafDistQ C R).toReal := ENNReal.toReal_nonneg
  rcases eq_or_lt_of_le hqnn with hq0 | hqpos
  · rw [← hq0, zero_mul, zero_mul]
  · unfold rectBias
    rw [mul_div_cancel₀ _ hqpos.ne']
    have hconv := weighted_ratio_le_sum_ratio (s := Finset.univ)
      (x := fun u ↦ pMass C I i u R) (y := fun u ↦ qMass C I i u R)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
      (by rw [sum_qMass_eq]; exact hqpos)
    rw [Finset.sum_add_distrib, sum_qMass_eq, sum_pMass_eq] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hqpos.le
    rw [mul_inv_cancel_left₀ hqpos.ne'] at hmul
    simpa [coordBias, mul_div_assoc] using hmul

/-- Express `distributionalError` of `C` on `distP` in terms of its `no`-error on `distQ` and
average `yes`-error across `distPAt i`. -/
theorem distributionalError_distP_eq [NeZero n] (hk : 2 ≤ k)
    (C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool) :
    2 * C.distributionalError (distP k n) (fun x b ↦ kUDISJFun k n x = b) =
      (∑ R : Fin C.leafCount, if C.leafOutput R = true then (leafDistQ C R).toReal else 0) +
        (∑ i : Fin n,
          ∑ R : Fin C.leafCount,
            if C.leafOutput R = false then ((distPAt k n i).map C.leaf R).toReal else 0) /
          (n : ℝ) := by
  classical
  -- Unfold `distributionalError` as `Pr_{x ~ distP}[kUDISJFun x ≠ C.run x]`.
  have herr : C.distributionalError (distP k n) (fun x b ↦ kUDISJFun k n x = b) =
      ∑ t : Bool × Fin n × (Fin n → Fin k) × (Fin n → Bool),
        ((distPFull k n) t).toReal *
          if kUDISJFun k n (mkFullInput t.1 t.2.1 t.2.2.1 t.2.2.2) =
              C.run (mkFullInput t.1 t.2.1 t.2.2.1 t.2.2.2) then 0 else 1 := by
    rw [NIHProtocol.distributionalError_eq, distP, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_toReal_eq_sum_ite]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    split_ifs with h <;> simp
  rw [herr]
  -- Evaluate uniform probability on `distPFull` vs `waDist`.
  have hcardP : (Fintype.card (Bool × Fin n × (Fin n → Fin k) × (Fin n → Bool)) : ℝ) =
      2 * (n : ℝ) * (Fintype.card ((Fin n → Fin k) × (Fin n → Bool)) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    push_cast; ring
  have hwa_prob (p : (Fin n → Fin k) × (Fin n → Bool)) :
      (waDist k n p).toReal = (Fintype.card ((Fin n → Fin k) × (Fin n → Bool)) : ℝ)⁻¹ := by
    simp [waDist, PMF.uniformOfFintype_apply]
  have hP_prob (t : Bool × Fin n × (Fin n → Fin k) × (Fin n → Bool)) :
      (distPFull k n t).toReal =
        (2 * (n : ℝ))⁻¹ * (waDist k n t.2.2).toReal := by
    rw [hwa_prob, distPFull, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hcardP, mul_inv]
  simp_rw [hP_prob]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  -- Evaluate `b = true` (`yes`-instances) and `b = false` (`no`-instances).
  have htrue :
      (∑ x : Fin n × (Fin n → Fin k) × (Fin n → Bool),
          (2 * (n : ℝ))⁻¹ * (waDist k n x.2).toReal *
            if kUDISJFun k n (mkFullInput true x.1 x.2.1 x.2.2) =
                C.run (mkFullInput true x.1 x.2.1 x.2.2) then 0 else 1) =
        (2 * (n : ℝ))⁻¹ *
          ∑ i : Fin n,
            ∑ R : Fin C.leafCount,
              if C.leafOutput R = false then ((distPAt k n i).map C.leaf R).toReal else 0 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_leaf :
        (∑ R : Fin C.leafCount,
            if C.leafOutput R = false then ((distPAt k n i).map C.leaf R).toReal else 0) =
          ∑ p : (Fin n → Fin k) × (Fin n → Bool),
            (waDist k n p).toReal *
              if C.leafOutput (C.leaf (mkYesInput p.1 p.2 i)) = false then 1 else 0 := by
      have h := sum_map_mul (waDist k n) (fun p ↦ C.leaf (mkYesInput p.1 p.2 i))
        (fun R ↦ if C.leafOutput R = false then (1 : ℝ) else 0)
      rw [← h]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      have hcomp : ((distPAt k n i).map C.leaf) =
          (waDist k n).map (fun p ↦ C.leaf (mkYesInput p.1 p.2 i)) := by
        unfold distPAt; rw [PMF.map_comp]; rfl
      rw [hcomp]
      split_ifs <;> ring
    rw [hsum_leaf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [mkFullInput, ite_true, kUDISJFun_mkYesInput, NIHProtocol.run_eq_leafOutput_leaf]
    cases C.leafOutput (C.leaf (mkYesInput p.1 p.2 i)) <;> simp
  have hfalse :
      (∑ x : Fin n × (Fin n → Fin k) × (Fin n → Bool),
          (2 * (n : ℝ))⁻¹ * (waDist k n x.2).toReal *
            if kUDISJFun k n (mkFullInput false x.1 x.2.1 x.2.2) =
                C.run (mkFullInput false x.1 x.2.1 x.2.2) then 0 else 1) =
        (2 : ℝ)⁻¹ *
          ∑ R : Fin C.leafCount,
            if C.leafOutput R = true then (leafDistQ C R).toReal else 0 := by
    rw [Fintype.sum_prod_type]
    have hsum_leaf :
        (∑ R : Fin C.leafCount,
            if C.leafOutput R = true then (leafDistQ C R).toReal else 0) =
          ∑ p : (Fin n → Fin k) × (Fin n → Bool),
            (waDist k n p).toReal *
              if C.leafOutput (C.leaf (mkNoInput p.1 p.2)) = true then 1 else 0 := by
      have h := sum_map_mul (waDist k n) (fun p ↦ C.leaf (mkNoInput p.1 p.2))
        (fun R ↦ if C.leafOutput R = true then (1 : ℝ) else 0)
      rw [← h]
      refine Finset.sum_congr rfl fun R _ ↦ ?_
      have hcomp : leafDistQ C = (waDist k n).map (fun p ↦ C.leaf (mkNoInput p.1 p.2)) := by
        unfold leafDistQ distQ; rw [PMF.map_comp]; rfl
      rw [hcomp]
      split_ifs <;> ring
    have hinner : ∀ _i : Fin n,
        (∑ p : (Fin n → Fin k) × (Fin n → Bool),
            (2 * (n : ℝ))⁻¹ * (waDist k n p).toReal *
              if kUDISJFun k n (mkFullInput false _i p.1 p.2) =
                  C.run (mkFullInput false _i p.1 p.2) then 0 else 1) =
          (2 * (n : ℝ))⁻¹ *
            ∑ R : Fin C.leafCount,
              if C.leafOutput R = true then (leafDistQ C R).toReal else 0 := by
      intro _i
      rw [hsum_leaf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [mkFullInput, Bool.false_eq_true, ite_false, kUDISJFun_mkNoInput hk,
        NIHProtocol.run_eq_leafOutput_leaf]
      cases C.leafOutput (C.leaf (mkNoInput p.1 p.2)) <;> simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    field_simp [hn_ne]
  rw [htrue, hfalse]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  field_simp [hn_ne]
  ring

/-- Average leaf error bias across all coordinates `i ∈ [n]` is at most `2 * ε`. -/
theorem sum_leafErrorBias_le [NeZero n] (hk : 2 ≤ k)
    {C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool} {ε : ℝ}
    (herr : C.distributionalError (distP k n) (fun x b ↦ kUDISJFun k n x = b) ≤ ε) :
    ∑ i : Fin n, leafErrorBias C i ≤ 2 * (n : ℝ) * ε := by
  have hpt (i : Fin n) :
      leafErrorBias C i ≤
        (∑ R : Fin C.leafCount, if C.leafOutput R = true then (leafDistQ C R).toReal else 0) +
          ∑ R : Fin C.leafCount,
            if C.leafOutput R = false then ((distPAt k n i).map C.leaf R).toReal else 0 := by
    unfold leafErrorBias
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun R _ ↦ ?_
    set q := (leafDistQ C R).toReal
    set p := ((distPAt k n i).map C.leaf R).toReal
    have hq : 0 ≤ q := ENNReal.toReal_nonneg
    have hp : 0 ≤ p := ENNReal.toReal_nonneg
    cases h : C.leafOutput R
    · simp only [Bool.false_eq_true, ite_false, ite_true, zero_add]
      rcases eq_or_lt_of_le (add_nonneg hp hq) with h0 | hpos
      · have hq0 : q = 0 := by linarith
        rw [hq0, zero_mul]; exact hp
      · rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith
    · simp only [ite_true, Bool.true_eq_false, ite_false, add_zero]
      rcases eq_or_lt_of_le (add_nonneg hp hq) with h0 | hpos
      · have hq0 : q = 0 := by linarith
        rw [hq0, zero_mul]
      · rw [mul_div_assoc', div_le_iff₀ hpos]
        nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hsum
  have herr2 := distributionalError_distP_eq hk C
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hmul : 2 * (n : ℝ) * C.distributionalError (distP k n) (fun x b ↦ kUDISJFun k n x = b) =
      (n : ℝ) *
          (∑ R : Fin C.leafCount, if C.leafOutput R = true then (leafDistQ C R).toReal else 0) +
        ∑ i : Fin n,
          ∑ R : Fin C.leafCount,
            if C.leafOutput R = false then ((distPAt k n i).map C.leaf R).toReal else 0 := by
    have := congrArg ((n : ℝ) * ·) herr2
    field_simp [hn_pos.ne'] at this
    linarith
  nlinarith

/-- Combined Lemmas `error_bias` (`randomize.tex:208-210`) and `Bias_lemma` / `lemma: 6.1`
(`randomize.tex:226-231`, `appendix.tex:4-10`): if `C` has error at most `ε` under `distP`
(`0 ≤ ε < 0.0001`), then there exists a coordinate set `J ⊆ Fin n` of size `|J| ≥ n / 2` such
that for EVERY `i ∈ J` and EVERY subset `I ⊆ Fin n`, `overallBias C I i ≤ 4 * ε < 0.02`. -/
theorem error_bias_and_bias_lemma [NeZero n] (hk : 2 ≤ k)
    {C : NIHProtocol (fun _ : Fin k ↦ Fin n → Bool) Bool} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 10000)
    (herr : C.distributionalError (distP k n) (fun x b ↦ kUDISJFun k n x = b) ≤ ε) :
    ∃ J : Finset (Fin n), (n : ℝ) / 2 ≤ (J.card : ℝ) ∧
      ∀ i ∈ J, ∀ I : Finset (Fin n), overallBias C I i ≤ 4 * ε ∧ 4 * ε < 2 / 100 := by
  classical
  let J : Finset (Fin n) := Finset.univ.filter fun i ↦ leafErrorBias C i ≤ 4 * ε
  have hbound : ∀ i ∈ J, ∀ I : Finset (Fin n), overallBias C I i ≤ 4 * ε ∧ 4 * ε < 2 / 100 := by
    intro i hi I
    exact ⟨(overallBias_le_leafErrorBias C I i).trans (Finset.mem_filter.mp hi).2, by linarith⟩
  have hcard : (n : ℝ) / 2 ≤ (J.card : ℝ) := by
    rcases eq_or_lt_of_le hε0 with rfl | hεpos
    · have hsum := sum_leafErrorBias_le hk herr
      have hJ_univ : J = Finset.univ := by
        ext i
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, mul_zero, iff_true]
        have hnn (j : Fin n) : 0 ≤ leafErrorBias C j :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (div_nonneg ENNReal.toReal_nonneg
              (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        have hle : leafErrorBias C i ≤ ∑ j : Fin n, leafErrorBias C j :=
          Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
        linarith
      rw [hJ_univ, Finset.card_univ, Fintype.card_fin]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · have hsum := sum_leafErrorBias_le hk herr
      have hcompl : ((Finset.univ \ J).card : ℝ) * (4 * ε) ≤ ∑ i : Fin n, leafErrorBias C i := by
        calc ((Finset.univ \ J).card : ℝ) * (4 * ε)
            = ∑ _i ∈ Finset.univ \ J, (4 * ε) := by simp
          _ ≤ ∑ i ∈ Finset.univ \ J, leafErrorBias C i := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hnot : ¬leafErrorBias C i ≤ 4 * ε := by
                intro hle
                exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
              linarith
          _ ≤ ∑ i : Fin n, leafErrorBias C i := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ ?_
              exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
                (div_nonneg ENNReal.toReal_nonneg
                  (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
      have hcard_sdiff : ((Finset.univ \ J).card : ℝ) + (J.card : ℝ) = (n : ℝ) := by
        have hnat : (Finset.univ \ J).card + J.card = n := by
          rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J), Finset.card_univ,
            Fintype.card_fin]
        exact_mod_cast hnat
      nlinarith
  exact ⟨J, hcard, hbound⟩

end BiasAndErrors

section LiteralCounterexample

/-- Literal (unconditioned on `ℓ = i`) Definition 4.6 bias at `I = Finset.univ`
(`randomize.tex:179`) for the constant-0 depth-0 protocol `C = .output false`: equals
`1 / (n + 1)` on every `x*` in the support of `Q_{[n] \ {i}}`. -/
noncomputable def literalCoordBiasUniv (k n : ℕ) [NeZero k] [NeZero n] (i : Fin n)
    (xstar : Fin k → ↥(Finset.univ.erase i) → Bool) : ℝ :=
  let num := ∑ t : Bool × Fin n × (Fin n → Fin k) × (Fin n → Bool),
    if projX (Finset.univ.erase i) (mkFullInput t.1 t.2.1 t.2.2.1 t.2.2.2) = xstar ∧
        ∀ j : Fin k, mkFullInput t.1 t.2.1 t.2.2.1 t.2.2.2 j i = true
    then (distPFull k n t).toReal else 0
  let den := ∑ t : Bool × Fin n × (Fin n → Fin k) × (Fin n → Bool),
    if projX (Finset.univ.erase i) (mkFullInput t.1 t.2.1 t.2.2.1 t.2.2.2) = xstar
    then (distPFull k n t).toReal else 0
  num / den

private theorem literalCoordBiasUniv_two_eq {m : ℕ} [NeZero m] (i : Fin m)
    (xstar : Fin 2 → ↥(Finset.univ.erase i) → Bool)
    (hx : ∃ w a, projX (Finset.univ.erase i) (mkNoInput w a) = xstar) :
    literalCoordBiasUniv 2 m i xstar = 1 / ((m : ℝ) + 1) := by
  classical
  obtain ⟨w₀, a₀, hxstar⟩ := hx
  set S : Finset ((Fin m → Fin 2) × (Fin m → Bool)) :=
    Finset.univ.filter fun p ↦ projX (Finset.univ.erase i) (mkNoInput p.1 p.2) = xstar
  have hS_pos : 0 < S.card := Finset.card_pos.mpr ⟨(w₀, a₀), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hxstar⟩⟩
  have hprob (t : Bool × Fin m × (Fin m → Fin 2) × (Fin m → Bool)) :
      (distPFull 2 m t).toReal =
        (Fintype.card (Bool × Fin m × (Fin m → Fin 2) × (Fin m → Bool)) : ℝ)⁻¹ := by
    simp [distPFull, PMF.uniformOfFintype_apply]
  set c : ℝ := (Fintype.card (Bool × Fin m × (Fin m → Fin 2) × (Fin m → Bool)) : ℝ)⁻¹
  have hc_pos : 0 < c := by positivity
  have hmatch_yes (ℓ : Fin m) (p : (Fin m → Fin 2) × (Fin m → Bool)) :
      projX (Finset.univ.erase i) (mkYesInput p.1 p.2 ℓ) = xstar ↔ ℓ = i ∧ p ∈ S := by
    constructor
    · intro h
      have hℓ : ℓ = i := by
        by_contra hne
        have hmem : ℓ ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ ℓ⟩
        have h0 := congrFun (congrFun h (0 : Fin 2)) ⟨ℓ, hmem⟩
        have h1 := congrFun (congrFun h (1 : Fin 2)) ⟨ℓ, hmem⟩
        simp only [projX, mkYesInput, ite_true] at h0 h1
        have hno := mem_kNoInstances.mp (mkNoInput_mem_kNoInstances w₀ a₀) ℓ
        have hx0 : mkNoInput w₀ a₀ (0 : Fin 2) ℓ = true := by
          have := congrFun (congrFun hxstar (0 : Fin 2)) ⟨ℓ, hmem⟩
          simpa [projX] using this.trans h0.symm
        have hx1 : mkNoInput w₀ a₀ (1 : Fin 2) ℓ = true := by
          have := congrFun (congrFun hxstar (1 : Fin 2)) ⟨ℓ, hmem⟩
          simpa [projX] using this.trans h1.symm
        have hall : (Finset.univ.filter fun j : Fin 2 ↦ mkNoInput w₀ a₀ j ℓ = true) =
            Finset.univ := by
          ext j
          fin_cases j
          · simp [hx0]
          · simp [hx1]
        rw [coordOnes_eq, hall, Finset.card_univ, Fintype.card_fin] at hno
        omega
      subst ℓ
      refine ⟨rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩⟩
      rw [← h]
      funext j ⟨q, hq⟩
      have hqi : q ≠ i := (Finset.mem_erase.mp hq).1
      simp [projX, mkYesInput, hqi]
    · rintro ⟨hℓ, hpS⟩
      subst ℓ
      have hp := (Finset.mem_filter.mp hpS).2
      rw [← hp]
      funext j ⟨q, hq⟩
      have hqi : q ≠ i := (Finset.mem_erase.mp hq).1
      simp [projX, mkYesInput, hqi]
  have hno_not_all (p : (Fin m → Fin 2) × (Fin m → Bool)) :
      ¬∀ j : Fin 2, mkNoInput p.1 p.2 j i = true := by
    intro hall
    have hno := mem_kNoInstances.mp (mkNoInput_mem_kNoInstances p.1 p.2) i
    have hflt : (Finset.univ.filter fun j : Fin 2 ↦ mkNoInput p.1 p.2 j i = true) =
        Finset.univ := by ext j; simp [hall j]
    rw [coordOnes_eq, hflt, Finset.card_univ, Fintype.card_fin] at hno
    omega
  have hnum : (∑ t : Bool × Fin m × (Fin m → Fin 2) × (Fin m → Bool),
      if projX (Finset.univ.erase i) (mkFullInput t.1 t.2.1 t.2.2.1 t.2.2.2) = xstar ∧
          ∀ j : Fin 2, mkFullInput t.1 t.2.1 t.2.2.1 t.2.2.2 j i = true
      then (distPFull 2 m t).toReal else 0) = (S.card : ℝ) * c := by
    simp_rw [hprob]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hfalse0 : (∑ ℓ : Fin m, ∑ p : (Fin m → Fin 2) × (Fin m → Bool),
        if projX (Finset.univ.erase i) (mkFullInput false ℓ p.1 p.2) = xstar ∧
            ∀ j : Fin 2, mkFullInput false ℓ p.1 p.2 j i = true then c else 0) = 0 := by
      refine Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun p _ ↦ ?_
      simp [mkFullInput, hno_not_all p]
    have htrue1 : (∑ ℓ : Fin m, ∑ p : (Fin m → Fin 2) × (Fin m → Bool),
        if projX (Finset.univ.erase i) (mkFullInput true ℓ p.1 p.2) = xstar ∧
            ∀ j : Fin 2, mkFullInput true ℓ p.1 p.2 j i = true then c else 0) =
        (S.card : ℝ) * c := by
      have hterm (ℓ : Fin m) :
          (∑ p : (Fin m → Fin 2) × (Fin m → Bool),
              if projX (Finset.univ.erase i) (mkFullInput true ℓ p.1 p.2) = xstar ∧
                  ∀ j : Fin 2, mkFullInput true ℓ p.1 p.2 j i = true then c else 0) =
            if ℓ = i then (S.card : ℝ) * c else 0 := by
        by_cases hℓ : ℓ = i
        · subst ℓ
          rw [ite_eq_left rfl]
          have hiff (p : (Fin m → Fin 2) × (Fin m → Bool)) :
              (projX (Finset.univ.erase i) (mkFullInput true i p.1 p.2) = xstar ∧
                ∀ j : Fin 2, mkFullInput true i p.1 p.2 j i = true) ↔ p ∈ S := by
            simp [mkFullInput, hmatch_yes, mkYesInput]
          simp_rw [hiff, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        · rw [ite_eq_right hℓ]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp [mkFullInput, hmatch_yes, hℓ]
      simp_rw [hterm]
      simp
    rw [htrue1, hfalse0, add_zero]
  have hden : (∑ t : Bool × Fin m × (Fin m → Fin 2) × (Fin m → Bool),
      if projX (Finset.univ.erase i) (mkFullInput t.1 t.2.1 t.2.2.1 t.2.2.2) = xstar
      then (distPFull 2 m t).toReal else 0) = ((m : ℝ) + 1) * ((S.card : ℝ) * c) := by
    simp_rw [hprob]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hfalsem : (∑ ℓ : Fin m, ∑ p : (Fin m → Fin 2) × (Fin m → Bool),
        if projX (Finset.univ.erase i) (mkFullInput false ℓ p.1 p.2) = xstar then c else 0) =
        (m : ℝ) * ((S.card : ℝ) * c) := by
      have hterm (ℓ : Fin m) :
          (∑ p : (Fin m → Fin 2) × (Fin m → Bool),
              if projX (Finset.univ.erase i) (mkFullInput false ℓ p.1 p.2) = xstar
              then c else 0) = (S.card : ℝ) * c := by
        have hiff (p : (Fin m → Fin 2) × (Fin m → Bool)) :
            (projX (Finset.univ.erase i) (mkFullInput false ℓ p.1 p.2) = xstar) ↔ p ∈ S := by
          simp [mkFullInput, S]
        simp_rw [hiff, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hterm]
      simp [Finset.sum_const, nsmul_eq_mul]
    have htrue1 : (∑ ℓ : Fin m, ∑ p : (Fin m → Fin 2) × (Fin m → Bool),
        if projX (Finset.univ.erase i) (mkFullInput true ℓ p.1 p.2) = xstar then c else 0) =
        (S.card : ℝ) * c := by
      have hterm (ℓ : Fin m) :
          (∑ p : (Fin m → Fin 2) × (Fin m → Bool),
              if projX (Finset.univ.erase i) (mkFullInput true ℓ p.1 p.2) = xstar
              then c else 0) = if ℓ = i then (S.card : ℝ) * c else 0 := by
        by_cases hℓ : ℓ = i
        · subst ℓ
          rw [ite_eq_left rfl]
          have hiff (p : (Fin m → Fin 2) × (Fin m → Bool)) :
              (projX (Finset.univ.erase i) (mkFullInput true i p.1 p.2) = xstar) ↔ p ∈ S := by
            simp [mkFullInput, hmatch_yes]
          simp_rw [hiff, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        · rw [ite_eq_right hℓ]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          simp [mkFullInput, hmatch_yes, hℓ]
      simp_rw [hterm]
      simp
    rw [htrue1, hfalsem]; ring
  unfold literalCoordBiasUniv
  rw [hnum, hden]
  have hSc : (S.card : ℝ) * c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hS_pos.ne') hc_pos.ne'
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hSc, hm1]

/-- **Counterexample to the literal Definition 4.6 formula (`randomize.tex:179`)**:
without conditioning on `ℓ = i`, for `k = 2`, `n = 50`, and the trivial depth-0 constant-0
protocol `C = .output false`, every `x*` in the support of `Q_{[n] \ {i}}` has literal bias
`1 / 51 < 0.02`, yet `avgDensity C (univ.erase i) - avgDensity C univ = 0` and
`I(Q_i; R_C | Q_{[n] \ {i}}, W) = 0`, refuting both Lemma `Projection_lemma` and Lemma `and_ic`
under the literal unconditioned formula. -/
theorem literal_bias_counterexample :
    let C : NIHProtocol (fun _ : Fin 2 ↦ Fin 50 → Bool) Bool := .output false
    let i : Fin 50 := ⟨0, by omega⟩
    (∀ xstar, (∃ w a, projX (Finset.univ.erase i) (mkNoInput w a) = xstar) →
        literalCoordBiasUniv 2 50 i xstar = 1 / 51 ∧
        literalCoordBiasUniv 2 50 i xstar < 2 / 100) ∧
      avgDensity C (Finset.univ.erase i) - avgDensity C Finset.univ = 0 := by
  dsimp only
  set i : Fin 50 := ⟨0, by omega⟩
  constructor
  · intro xstar hx
    have hval := literalCoordBiasUniv_two_eq i xstar hx
    norm_num at hval
    exact ⟨hval, by rw [hval]; norm_num⟩
  · have hzero (I : Finset (Fin 50)) :
        avgDensity (NIHProtocol.output false : NIHProtocol (fun _ : Fin 2 ↦ Fin 50 → Bool) Bool) I =
          0 := by
      unfold avgDensity
      rw [neg_eq_zero]
      exact condMutualInfo_map_eq_zero_of_determined (waDist 2 50) _ _ _ (fun _ ↦ ⟨0, Nat.one_pos⟩)
        fun _ _ ↦ NIHProtocol.leaf_output false _
    rw [hzero, hzero, sub_self]

end LiteralCounterexample

end Papers.arxiv_2309_13517
