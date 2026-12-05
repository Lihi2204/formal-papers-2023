module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arka Das, Ankur Sinha, Sachin Jayaswal, "An
   Exact Algorithm for Optimization Problems with Inverse S-shaped Function", arXiv:2307.13781,
   https://arxiv.org/abs/2307.13781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13781.AlgorithmConvergence
public import Papers.arxiv_2307_13781.CuttingPlaneConvergence
public import Papers.arxiv_2307_13781.FacilityAndExample
public import Papers.arxiv_2307_13781.IOAAlgorithm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

Constructs explicit non-degenerate intended-domain problem instances, primal-dual `Mod-S^c`
iterates, and facility-location solutions jointly inhabiting all hypotheses of the main theorems
of Arka Das, Ankur Sinha, and Sachin Jayaswal, *An Exact Algorithm for Optimization Problems with
Inverse S-shaped Function* (`arXiv:2307.13781`), under standard Lean axioms:

1. **Worked cubic problem (`exProblem`)**: explicit primal-dual IOA sequence `exIOASeq` from
   `S₀ = {1, 7}` achieving `LB_0 = -206 / 3` and closing the gap `LB_c = UB_c = -423 / 8` for all
   `c ≥ 1` (`exProblem_joint_theorem_1_and_2`).
2. **Strict lower-bound improvement (`strictImproveProblem`)**: smooth piecewise-quadratic
   problem on `[0, 4]` with deflection point `z₀ = 2` whose IOA sequence `strictImproveIOASeq`
   from `{0, 4}` has unique iteration-`0` optimum `(2, 2)` (`LB_0 = -1`, suboptimal for the
   original problem) and strictly improves to `LB_1 = 0 = UB_1` at `(0, 0)`
   (`strictImprove_joint_theorem_3`).
3. **Multi-facility non-differentiable FLP (`flpSample`)**: two-customer, two-facility location
   instance with `costType1 40 (1/2) 50` (`K_j = 100`, `z_j^0 = 50`), proving inverse
   S-shapedness, non-differentiability at `50`, and joint feasibility across `flpFeasible`,
   `origFeasible`, and tight `bigMFeasible` (`flpSample_isInverseSShaped`,
   `flpSample_feasible_nonempty`).
4. **Unconditional IOA and Kelley cutting-plane convergence**: compactness of
   `exProblem.origFeasible`, unconditional Algorithm 1 convergence on `exProblem` and `flpSample`,
   and unconditional Kelley cutting-plane sequence existence and gap convergence on `exProblem`
   (`exProblem_isCompact_origFeasible`, `exProblem_unconditional_ioa_convergence`,
   `exProblem_unconditional_cuttingPlane`, `flpSample_unconditional_convergence`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.13781`), Sections 3 and 4.1
(Table 1, Function Type 1, Cost Structure 1) and Appendices A–C (`\label{th:bigM}`, Theorem 3,
`\label{eq:exorigObj}`–`\label{eq:excons24}`, `CuttingPlaneAlgo`).
-/

public section

namespace Papers.arxiv_2307_13781

open PaperLib

private lemma convexOn_univ_of_affine' {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {h : E → ℝ} (haff : ∀ u v (a b : ℝ), a + b = 1 → h (a • u + b • v) = a * h u + b * h v) :
    ConvexOn ℝ Set.univ h :=
  ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ by
    rw [smul_eq_mul, smul_eq_mul, haff u v a b hab]⟩

private lemma coversBounds_pair_fin1 {ιM : Type*}
    (P : InverseSProblem (Fin 1) (Fin 1) ιM (Fin 0)) {a b : ℝ}
    (ha : P.e 0 = a) (hb : P.K 0 = b) (hab : a ≤ b) :
    P.CoversBounds (fun _ ↦ {a, b}) := by
  rw [P.coversBounds_iff]; intro j; obtain rfl := Subsingleton.elim j 0
  rw [ha, hb]; refine ⟨by simp, by simp, fun r hr ↦ ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl <;> exact ⟨by linarith, by linarith⟩

private lemma interp_pair {ψ : ℝ → ℝ} {a b z : ℝ} (hconc : ConcaveOn ℝ (Set.Icc a b) ψ)
    (hab : a < b) (hz : z ∈ Set.Icc a b) :
    innerApproxVal ψ {a, b} z = ((b - z) / (b - a)) * ψ a + ((z - a) / (b - a)) * ψ b := by
  have hS : (({a, b} : Finset ℝ) : Set ℝ) ⊆ Set.Icc a b := fun q hq ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hgap : ∀ q ∈ ({a, b} : Finset ℝ), q ≤ a ∨ b ≤ q := fun q hq ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> [exact Or.inl le_rfl; exact Or.inr le_rfl]
  exact innerApproxVal_eq_linear_interp hconc hS (by simp) (by simp) hab hgap hz

private lemma interp_triple {ψ : ℝ → ℝ} {a m b z : ℝ} (hconc : ConcaveOn ℝ (Set.Icc a b) ψ)
    (ham : a < m) (hmb : m < b) :
    (z ∈ Set.Icc a m →
      innerApproxVal ψ {m, a, b} z = ((m - z) / (m - a)) * ψ a + ((z - a) / (m - a)) * ψ m) ∧
    (z ∈ Set.Icc m b →
      innerApproxVal ψ {m, a, b} z = ((b - z) / (b - m)) * ψ m + ((z - m) / (b - m)) * ψ b) := by
  have hS : (({m, a, b} : Finset ℝ) : Set ℝ) ⊆ Set.Icc a b := fun q hq ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  refine ⟨fun hz ↦ innerApproxVal_eq_linear_interp hconc hS (by simp) (by simp) ham
      (fun q hq ↦ ?_) hz,
    fun hz ↦ innerApproxVal_eq_linear_interp hconc hS (by simp) (by simp) hmb (fun q hq ↦ ?_) hz⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;>
      [exact Or.inr le_rfl; exact Or.inl le_rfl; exact Or.inr (by linarith)]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;>
      [exact Or.inl le_rfl; exact Or.inl (by linarith); exact Or.inr le_rfl]

private lemma kkt_pair_zero {ψ : ℝ → ℝ} {a b z α β : ℝ} {μ : ℝ → ℝ} (hne : a ≠ b)
    (hμa : 0 ≤ μ a) (hμb : 0 ≤ μ b) (hsum : μ a + μ b = 1) (hbary : μ a * a + μ b * b = z)
    (hsa : ψ a - α - β * a = 0) (hsb : ψ b - α - β * b = 0) :
    innerApproxObj ψ {a, b} μ = μ a * ψ a + μ b * ψ b ∧
      IsInnerApproxKKT ψ {a, b} z μ α β (fun _ ↦ 0) := by
  refine ⟨by rw [innerApproxObj_def, Finset.sum_pair hne], ?_⟩
  rw [isInnerApproxKKT_iff, innerApproxFeasible_iff]
  refine ⟨⟨fun r hr ↦ ?_, by rwa [Finset.sum_pair hne], by rwa [Finset.sum_pair hne]⟩,
    fun r hr ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ mul_zero _⟩ <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> linarith

private lemma kkt_triple_mass {ψ : ℝ → ℝ} {m a b z₀ α β : ℝ} {μ γ : ℝ → ℝ}
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) (hz0 : z₀ = m ∨ z₀ = a)
    (hμ : ∀ r, μ r = if r = z₀ then 1 else 0) (hγ : ∀ r, γ r = α + β * r - ψ r)
    (hsz : α + β * z₀ - ψ z₀ = 0) (hsm : ψ m ≤ α + β * m)
    (hsa : ψ a ≤ α + β * a) (hsb : ψ b ≤ α + β * b) :
    innerApproxObj ψ {m, a, b} μ = ψ z₀ ∧ IsInnerApproxKKT ψ {m, a, b} z₀ μ α β γ := by
  classical
  have hsum3 : ∀ h : ℝ → ℝ, (∑ r ∈ ({m, a, b} : Finset ℝ), h r) = h m + h a + h b := fun h ↦ by
    rw [Finset.sum_insert (by simp [hma, hmb]), Finset.sum_pair hab, add_assoc]
  have hval : ∀ h : ℝ → ℝ, (∑ r ∈ ({m, a, b} : Finset ℝ), μ r * h r) = h z₀ := fun h ↦ by
    rw [hsum3, hμ, hμ, hμ]
    rcases hz0 with rfl | rfl <;> simp [hma, hma.symm, hmb.symm, hab.symm]
  refine ⟨by simpa [innerApproxObj_def] using hval ψ, ?_⟩
  rw [isInnerApproxKKT_iff, innerApproxFeasible_iff]
  refine ⟨⟨fun r _ ↦ by rw [hμ]; split_ifs <;> norm_num,
    by simpa using hval fun _ ↦ (1 : ℝ), by simpa using hval id⟩,
    fun r _ ↦ by rw [hγ]; ring, fun r hr ↦ ?_, fun r _ ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr; rw [hγ]
    rcases hr with rfl | rfl | rfl <;> linarith
  · rw [hμ, hγ]; split_ifs with h
    · subst h; linarith
    · ring

private lemma modSCFeasible_fin1_left {ιM : Type*}
    {P : InverseSProblem (Fin 1) (Fin 1) ιM (Fin 0)} {S : Finset ℝ}
    {q : ModSCPoint (Fin 1) (Fin 1) (Fin 0)}
    (horig : q.toOrig ∈ P.origFeasible) (hl0 : q.l₀ 0 = 1) (hl1 : q.l₁ 0 = 0) (hp : q.p 0 = 0)
    (hz0 : 0 ≤ q.z 0) (hz : q.z 0 ≤ P.z₀ 0) (hw0 : 0 ≤ q.w 0) (hwM : q.w 0 ≤ P.bigM0 0)
    (hζ : q.ζ 0 = q.w 0) (hcup : P.phiCup 0 (q.z 0) ≤ P.bigM1 0)
    (hobj : innerApproxObj (P.phiCap 0) S (q.μ 0) ≤ q.ζ 0)
    (hkkt : IsInnerApproxKKT (P.phiCap 0) S (q.z 0) (q.μ 0) (q.α 0) (q.β 0) (q.γ 0)) :
    q ∈ P.modSCFeasible (fun _ ↦ S) P.bigM0 P.bigM1 := by
  rw [P.mem_modSCFeasible_iff]
  refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [P.mem_binaryFeasible_iff]
    simp only [ModSCPoint.toBinary_toOrig, ModSCPoint.toBinary_l₀, ModSCPoint.toBinary_l₁,
      ModSCPoint.toBinary_z]
    refine ⟨horig, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩ <;> obtain rfl := Subsingleton.elim k 0
    · rw [hl0, hl1]; exact ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩
    · linarith
    · rw [hl0, hl1]; exact ⟨by linarith, by linarith⟩
  · obtain rfl := Subsingleton.elim j 0
    rw [bigMProdFeasible_iff, bigMProdFeasible_iff, hl0, hl1, hp, hζ]
    exact ⟨⟨hw0, by linarith, by linarith⟩, ⟨le_rfl, by linarith, by linarith⟩⟩
  · obtain rfl := Subsingleton.elim j 0; exact hobj
  · obtain rfl := Subsingleton.elim j 0; exact hkkt

private lemma ioaGridSeq_two_step (a b m : ℝ) (q₀ q₁ : ModSCPoint (Fin 1) (Fin 1) (Fin 0))
    (hz0 : q₀.z 0 = m) (hz1 : q₁.z 0 = m ∨ q₁.z 0 = a) (c : ℕ) :
    ioaGridSeq (fun _ ↦ {a, b}) (fun k ↦ if k = 0 then q₀ else q₁) (c + 1) =
      fun _ ↦ {m, a, b} := by
  classical
  induction c with
  | zero =>
    funext j; obtain rfl := Subsingleton.elim j 0
    rw [ioaGridSeq_succ_eq_insert, ioaGridSeq_zero]; simp [hz0]
  | succ c ih =>
    funext j; obtain rfl := Subsingleton.elim j 0
    rw [ioaGridSeq_succ_eq_insert, ih]; ext r
    rcases hz1 with h | h <;> simp only [Nat.succ_ne_zero, ↓reduceIte, h,
      Finset.mem_insert, Finset.mem_singleton] <;> tauto

/-! ### 1. Joint Witness 1: Worked Cubic Problem Through Big-$M$ Tightness and IOA Convergence -/

/-- Explicit primal-dual optimal point of `Mod-S^0` for `exProblem` on `{1, 7}`: attains
`(x₁, x₂) = (3/2, 9/2)` with weights `(11/12, 1/12)` and relaxed objective `-206 / 3`. -/
noncomputable def exModSC0 : ModSCPoint (Fin 1) (Fin 1) (Fin 0) :=
  let _ := Classical.decEq ℝ
  ⟨Matrix.of fun _ _ ↦ 9 / 2, Fin.elim0, fun _ ↦ 3 / 2, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ 199 / 3, fun _ ↦ 0, fun _ ↦ 199 / 3, fun _ ↦ 151 / 3, fun _ ↦ 32 / 3,
    fun _ _ ↦ 0, fun _ r ↦ if r = 1 then 11 / 12 else if r = 7 then 1 / 12 else 0⟩

/-- Explicit primal-dual optimal point of `Mod-S^c` (`c ≥ 1`) for `exProblem` on `{3/2, 1, 7}`:
attains `(x₁, x₂) = (3/2, 9/2)` with point-mass weight at `3/2` and exact objective `-423 / 8`. -/
noncomputable def exModSC1 : ModSCPoint (Fin 1) (Fin 1) (Fin 0) :=
  let _ := Classical.decEq ℝ
  ⟨Matrix.of fun _ _ ↦ 9 / 2, Fin.elim0, fun _ ↦ 3 / 2, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ 657 / 8, fun _ ↦ 0, fun _ ↦ 657 / 8, fun _ ↦ 27, fun _ ↦ 147 / 4,
    fun _ r ↦ 27 + (147 / 4) * r - exProblem.phiCap 0 r, fun _ r ↦ if r = 3 / 2 then 1 else 0⟩

/-- Explicit IOA iterate sequence on `exProblem` initialized from `S₀ = fun _ ↦ {1, 7}`. -/
noncomputable def exIOASeq (c : ℕ) : ModSCPoint (Fin 1) (Fin 1) (Fin 0) :=
  if c = 0 then exModSC0 else exModSC1

/-- Definitional expansion of `exIOASeq`. -/
lemma exIOASeq_def : exIOASeq = fun c ↦ if c = 0 then exModSC0 else exModSC1 := by rfl

@[simp] lemma exIOASeq_zero : exIOASeq 0 = exModSC0 := by rfl
@[simp] lemma exIOASeq_succ (c : ℕ) : exIOASeq (c + 1) = exModSC1 := by rfl

private lemma exProblem_phiCap_eval (z : ℝ) :
    exProblem.phiCap 0 z = if z ≤ 5 then z ^ 3 - 15 * z ^ 2 + 75 * z else 125 := by
  rw [exProblem.phiCap_def, exProblem_φ, exProblem_z₀, exProblem_dMinus, exPhiCap_eq, exPhi_def]

private lemma exProblem_phiCup_eval (z : ℝ) :
    exProblem.phiCup 0 z = if z ≤ 5 then 125 else z ^ 3 - 15 * z ^ 2 + 75 * z := by
  rw [exProblem.phiCup_def, exProblem_φ, exProblem_z₀, exProblem_dPlus, exPhiCup_eq, exPhi_def]

private lemma exProblem_binary_forced {S : Fin 1 → Finset ℝ}
    {r : ModSCPoint (Fin 1) (Fin 1) (Fin 0)}
    (hr : r ∈ exProblem.modSCFeasible S exProblem.bigM0 exProblem.bigM1) :
    exProblem.f (r.x, intVecCast r.y) +
      innerApproxVal (exProblem.phiCap 0) (S 0) (r.z 0) ≤ exProblem.modSCObj r := by
  have hmem := (exProblem.mem_modSCFeasible_iff S _ _).mp hr
  have hbin := exProblem.mem_binaryFeasible_iff.mp hmem.1
  have horig := exProblem.mem_origFeasible_iff.mp hbin.1
  simp only [ModSCPoint.toBinary_toOrig, ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_fst,
    ModSCPoint.toOrig_snd_snd, ModSCPoint.toBinary_z, ModSCPoint.toBinary_l₀,
    ModSCPoint.toBinary_l₁] at hbin horig
  have hg2 : 3 * r.z 0 + r.x 0 0 - 9 ≤ 0 := by simpa using horig.1 2
  have hg3 : 1 - r.x 0 0 ≤ 0 := by simpa using horig.1 3
  have hzI : r.z 0 ∈ Set.Icc (1 : ℝ) 7 := by simpa using horig.2 0
  have hbnd := hbin.2.2.2 0
  simp only [exProblem_z₀, exProblem_K] at hbnd
  have hl : r.l₀ 0 = 1 ∧ r.l₁ 0 = 0 := by
    rcases (Optimization.isBinary_iff (r.l₀ 0)).mp (hbin.2.1 0).1 with hl0 | hl0 <;>
    rcases (Optimization.isBinary_iff (r.l₁ 0)).mp (hbin.2.1 0).2 with hl1 | hl1
    · exfalso; rw [hl0, hl1] at hbnd; linarith [hzI.1, hbnd.2]
    · exfalso; rw [hl0, hl1] at hbnd; linarith [hbnd.1]
    · exact ⟨hl0, hl1⟩
    · exfalso; linarith [hbin.2.2.1 0]
  have hepi := exProblem.modSC_epigraph_lower_bounds hr 0
  have hw : innerApproxVal (exProblem.phiCap 0) (S 0) (r.z 0) ≤ r.w 0 := by
    simpa [hl.1] using hepi.1
  have hp : 0 ≤ r.p 0 := by simpa [hl.2] using hepi.2
  rw [exProblem.modSCObj_def, Fin.sum_univ_one, Fin.sum_univ_one]; linarith

private lemma exModSC0_mem_modSCFeasible :
    exModSC0 ∈ exProblem.modSCFeasible (fun _ ↦ {1, 7}) exProblem.bigM0 exProblem.bigM1 := by
  have htoOrig : exModSC0.toOrig = exOptPoint := by
    rw [ModSCPoint.toOrig_def, exOptPoint_def]; rfl
  obtain ⟨hobj, hkkt⟩ := kkt_pair_zero (ψ := exProblem.phiCap 0) (a := 1) (b := 7)
    (z := 3 / 2) (α := 151 / 3) (β := 32 / 3) (μ := exModSC0.μ 0) (by norm_num)
    (by norm_num [exModSC0]) (by norm_num [exModSC0]) (by norm_num [exModSC0])
    (by norm_num [exModSC0]) (by rw [exProblem_phiCap_eval]; norm_num)
    (by rw [exProblem_phiCap_eval]; norm_num)
  exact modSCFeasible_fin1_left (htoOrig ▸ exOptPoint_mem_origFeasible) rfl rfl rfl
    (by norm_num [exModSC0]) (by norm_num [exModSC0]) (by norm_num [exModSC0])
    (by rw [exProblem_bigM0_eq]; norm_num [exModSC0]) rfl
    (by rw [exProblem_bigM1_eq]; dsimp [exModSC0]; rw [exProblem_phiCup_eval]; norm_num)
    (by rw [hobj]; dsimp [exModSC0]; rw [exProblem_phiCap_eval, exProblem_phiCap_eval]; norm_num)
    hkkt

private lemma exModSC1_mem_modSCFeasible :
    exModSC1 ∈ exProblem.modSCFeasible (fun _ ↦ {3 / 2, 1, 7})
      exProblem.bigM0 exProblem.bigM1 := by
  have htoOrig : exModSC1.toOrig = exOptPoint := by
    rw [ModSCPoint.toOrig_def, exOptPoint_def]; rfl
  obtain ⟨hobj, hkkt⟩ := kkt_triple_mass (ψ := exProblem.phiCap 0) (m := 3 / 2) (a := 1) (b := 7)
    (z₀ := 3 / 2) (α := 27) (β := 147 / 4) (μ := exModSC1.μ 0) (γ := exModSC1.γ 0) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by rw [exProblem_phiCap_eval]; norm_num) (by rw [exProblem_phiCap_eval]; norm_num)
    (by rw [exProblem_phiCap_eval]; norm_num) (by rw [exProblem_phiCap_eval]; norm_num)
  exact modSCFeasible_fin1_left (htoOrig ▸ exOptPoint_mem_origFeasible) rfl rfl rfl
    (by norm_num [exModSC1]) (by norm_num [exModSC1]) (by norm_num [exModSC1])
    (by rw [exProblem_bigM0_eq]; norm_num [exModSC1]) rfl
    (by rw [exProblem_bigM1_eq]; dsimp [exModSC1]; rw [exProblem_phiCup_eval]; norm_num)
    (by rw [hobj, exProblem_phiCap_eval]; norm_num [exModSC1]) hkkt

/-- Initial IOA lower bound `LB_0 = -206 / 3` on `exProblem` from `S₀ = {1, 7}`. -/
theorem exProblem_ioaLB_zero : exProblem.ioaLB exIOASeq 0 = -206 / 3 := by
  rw [exProblem.ioaLB_def, exIOASeq_zero, exProblem.modSCObj_def]
  simp only [exProblem_f, Fin.sum_univ_one, exModSC0, Matrix.of_apply]; norm_num

/-- `exIOASeq` is a valid global-optimal IOA sequence on `exProblem` starting from `{1, 7}`. -/
theorem exProblem_isIOASequence : exProblem.IsIOASequence (fun _ ↦ {1, 7}) exIOASeq := by
  have hconc : ConcaveOn ℝ (Set.Icc (1 : ℝ) 7) (exProblem.phiCap 0) := by
    have heq : exProblem.phiCap 0 = concaveExt exPhi 5 0 := funext fun z ↦ by
      rw [exProblem.phiCap_def, exProblem_φ, exProblem_z₀, exProblem_dMinus]
    rw [heq]; exact isInverseSShaped_exPhi.concaveOn_concaveExt
  rw [exProblem.isIOASequence_iff]
  refine ⟨coversBounds_pair_fin1 exProblem (exProblem_e 0) (exProblem_K 0) (by norm_num),
    fun c ↦ ?_⟩
  cases c with
  | zero =>
    rw [exProblem.isModSCOptimal_iff, ioaGridSeq_zero, exIOASeq_zero]
    refine ⟨exModSC0_mem_modSCFeasible, fun r hr ↦ ?_⟩
    have hobj0 : exProblem.modSCObj exModSC0 = -206 / 3 := by
      simpa [exProblem.ioaLB_def] using exProblem_ioaLB_zero
    have hiter := exProblem_iter1_exact_S17.2.2 r.toOrig
      (exProblem.toOrig_mem_origFeasible_of_modSC hr)
    simp only [ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_fst,
      ModSCPoint.toOrig_snd_snd] at hiter
    exact hobj0 ▸ hiter.trans (exProblem_binary_forced hr)
  | succ c =>
    rw [exProblem.isModSCOptimal_iff, exIOASeq_def,
      ioaGridSeq_two_step 1 7 (3 / 2) exModSC0 exModSC1 rfl (Or.inl rfl) c,
      ← exIOASeq_def, exIOASeq_succ]
    refine ⟨exModSC1_mem_modSCFeasible, fun r hr ↦ ?_⟩
    have hobj1 : exProblem.modSCObj exModSC1 = -423 / 8 := by
      rw [exProblem.modSCObj_def]
      simp only [exProblem_f, Fin.sum_univ_one, exModSC1, Matrix.of_apply]; norm_num
    rw [hobj1]
    have hforced := exProblem_binary_forced hr
    have horig := exProblem.mem_origFeasible_iff.mp
      (exProblem.toOrig_mem_origFeasible_of_modSC hr)
    simp only [ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_fst,
      ModSCPoint.toOrig_snd_snd] at horig
    have hc0 : -9 * r.z 0 + 5 * r.x 0 0 - 9 ≤ 0 := by simpa using horig.1 0
    have hc2 : 3 * r.z 0 + r.x 0 0 - 9 ≤ 0 := by simpa using horig.1 2
    have hz : r.z 0 ∈ Set.Icc (1 : ℝ) 7 := by simpa using horig.2 0
    have hfx : exProblem.f (r.x, intVecCast r.y) = -30 * r.x 0 0 := exProblem_f _
    have hint := interp_triple (z := r.z 0) hconc (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 7)
    rcases le_total (r.z 0) (3 / 2) with hle | hge
    · have hval := hint.1 ⟨hz.1, hle⟩
      rw [exProblem_phiCap_eval, exProblem_phiCap_eval] at hval; norm_num at hval
      linarith [hforced, hfx, hval]
    · have hval := hint.2 ⟨hge, hz.2⟩
      rw [exProblem_phiCap_eval, exProblem_phiCap_eval] at hval; norm_num at hval
      linarith [hforced, hfx, hval]

/-- Joint intended-domain witness on `exProblem` verifying problem convexity, inverse
S-shapedness, tight Big-$M$ constants `M^0 = 125` and `M^1 = 133`, exact first-iteration lower
bound `-206 / 3`, consecutive iterate coincidence at `c = 1, 2`, zero optimality gap `-423 / 8`,
and global optimality of `(exIOASeq 2).toOrig`. -/
theorem exProblem_joint_theorem_1_and_2 :
    ConvexOn ℝ Set.univ exProblem.f ∧ (∀ m, ConvexOn ℝ Set.univ (exProblem.g m)) ∧
    (∀ j, IsInverseSShaped (exProblem.φ j) (exProblem.e j) (exProblem.z₀ j)
      (exProblem.K j) (exProblem.dMinus j) (exProblem.dPlus j)) ∧
    IsGreatest (exProblem.phiCap 0 '' Set.Icc (exProblem.e 0) (exProblem.K 0))
      (exProblem.bigM0 0) ∧
    IsGreatest (exProblem.phiCup 0 '' Set.Icc (exProblem.e 0) (exProblem.K 0))
      (exProblem.bigM1 0) ∧
    exProblem.bigM0 0 = 125 ∧ exProblem.bigM1 0 = 133 ∧
    exProblem.IsIOASequence (fun _ ↦ {1, 7}) exIOASeq ∧
    exProblem.ioaLB exIOASeq 0 = -206 / 3 ∧ (exIOASeq 2).z = (exIOASeq 1).z ∧
    exProblem.ioaLB exIOASeq 2 = exProblem.ioaUB exIOASeq 2 ∧
    exProblem.ioaLB exIOASeq 2 = -423 / 8 ∧ exProblem.IsOrigOptimal (exIOASeq 2).toOrig := by
  have hM0 := (exProblem.theorem_1_bigM0_acceptable 0 (exProblem_isInverseSShaped 0)).2.1
  have hM1 := (exProblem.theorem_1_bigM1_acceptable 0 (exProblem_isInverseSShaped 0)).2.1
  have hconsec : (exIOASeq 2).x = (exIOASeq 1).x ∧ (exIOASeq 2).y = (exIOASeq 1).y ∧
      (exIOASeq 2).z = (exIOASeq 1).z ∧ (exIOASeq 2).w = (exIOASeq 1).w ∧
      (exIOASeq 2).p = (exIOASeq 1).p := by simp
  have hth2 := exProblem.theorem_2_equal_consecutive_solutions exProblem_isInverseSShaped
    exProblem_isIOASequence (c := 1) hconsec
  have hlb2 : exProblem.ioaLB exIOASeq 2 = -423 / 8 := by
    rw [exProblem.ioaLB_def, exIOASeq_succ, exProblem.modSCObj_def]
    simp only [exProblem_f, Fin.sum_univ_one, exModSC1, Matrix.of_apply]; norm_num
  exact ⟨exProblem_f_convexOn, exProblem_g_convexOn, exProblem_isInverseSShaped,
    hM0, hM1, exProblem_bigM0_eq, exProblem_bigM1_eq, exProblem_isIOASequence,
    exProblem_ioaLB_zero, hconsec.2.2.1, hth2.1, hlb2,
    (exProblem.theorem_2_optimal_of_same_z exProblem_isInverseSShaped
      exProblem_isIOASequence hconsec.2.2.1).2⟩

/-! ### 2. Joint Witness 2: Strict Lower-Bound Improvement Under Unique Optimal Projection -/

/-- Smooth piecewise-quadratic inverse S-shaped cost function on `[0, 4]` with deflection point
`z₀ = 2`: strictly concave `5 z - z²` on `[0, 2]` and strictly convex `6 + (z - 2) + (z - 2)²`
on `[2, 4]`. -/
noncomputable def strictImprovePhi (z : ℝ) : ℝ :=
  if z ≤ 2 then 5 * z - z ^ 2 else 6 + (z - 2) + (z - 2) ^ 2

/-- Definitional expansion of `strictImprovePhi`. -/
lemma strictImprovePhi_def (z : ℝ) :
    strictImprovePhi z = if z ≤ 2 then 5 * z - z ^ 2 else 6 + (z - 2) + (z - 2) ^ 2 := by rfl

/-- Evaluation of `strictImprovePhi` on `z ≤ 2`. -/
lemma strictImprovePhi_of_le {z : ℝ} (hz : z ≤ 2) :
    strictImprovePhi z = 5 * z - z ^ 2 := by rw [strictImprovePhi_def]; simp [hz]

/-- Evaluation of `strictImprovePhi` on `2 ≤ z`. -/
lemma strictImprovePhi_of_ge {z : ℝ} (hz : 2 ≤ z) :
    strictImprovePhi z = 6 + (z - 2) + (z - 2) ^ 2 := by
  rw [strictImprovePhi_def]; split_ifs with h
  · obtain rfl : z = 2 := le_antisymm h hz; norm_num
  · rfl

/-- `strictImprovePhi` is inverse S-shaped on `[0, 4]` with deflection point `2` and two-sided
derivative `1` at `2`. -/
theorem isInverseSShaped_strictImprovePhi :
    IsInverseSShaped strictImprovePhi 0 2 4 1 1 where
  e_nonneg := le_rfl
  e_le_z₀ := by norm_num
  z₀_le_K := by norm_num
  strictConcaveOn_left := ⟨convex_Icc 0 2, fun x hx y hy hxy a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    rw [strictImprovePhi_of_le hx.2, strictImprovePhi_of_le hy.2,
      strictImprovePhi_of_le (by nlinarith [hx.2, hy.2])]
    have hpos := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hb' : b = 1 - a := by linarith
    have hid : (5 * (a * x + b * y) - (a * x + b * y) ^ 2) -
        (a * (5 * x - x ^ 2) + b * (5 * y - y ^ 2)) = a * b * (x - y) ^ 2 := by subst hb'; ring
    linarith⟩
  strictConvexOn_right := ⟨convex_Icc 2 4, fun x hx y hy hxy a b ha hb hab ↦ by
    simp only [smul_eq_mul]
    rw [strictImprovePhi_of_ge hx.1, strictImprovePhi_of_ge hy.1,
      strictImprovePhi_of_ge (by nlinarith [hx.1, hy.1])]
    have hpos := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hb' : b = 1 - a := by linarith
    have hid : (a * (6 + (x - 2) + (x - 2) ^ 2) + b * (6 + (y - 2) + (y - 2) ^ 2)) -
        (6 + (a * x + b * y - 2) + (a * x + b * y - 2) ^ 2) = a * b * (x - y) ^ 2 := by
      subst hb'; ring
    linarith⟩
  continuousOn := by
    have h1 : ContinuousOn strictImprovePhi (Set.Icc 0 4 ∩ Set.Iic 2) :=
      (show Continuous (fun z : ℝ ↦ 5 * z - z ^ 2) by fun_prop).continuousOn.congr
        fun _ hz ↦ strictImprovePhi_of_le hz.2
    have h2 : ContinuousOn strictImprovePhi (Set.Icc 0 4 ∩ Set.Ici 2) :=
      (show Continuous (fun z : ℝ ↦ 6 + (z - 2) + (z - 2) ^ 2) by fun_prop).continuousOn.congr
        fun _ hz ↦ strictImprovePhi_of_ge hz.2
    have hunion : Set.Icc (0 : ℝ) 4 =
        (Set.Icc 0 4 ∩ Set.Iic 2) ∪ (Set.Icc 0 4 ∩ Set.Ici 2) := by
      ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ici]
      exact ⟨fun hz ↦ (le_total z 2).imp (⟨hz, ·⟩) (⟨hz, ·⟩), fun h ↦ h.elim And.left And.left⟩
    exact hunion ▸ h1.union_of_isClosed h2
      (isClosed_Icc.inter isClosed_Iic) (isClosed_Icc.inter isClosed_Ici)
  monotoneOn := by
    have hL (u v : ℝ) (huv : u ≤ v) (hv : v ≤ 2) :
        strictImprovePhi u ≤ strictImprovePhi v := by
      rw [strictImprovePhi_of_le (huv.trans hv), strictImprovePhi_of_le hv]; nlinarith
    have hR (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
        strictImprovePhi u ≤ strictImprovePhi v := by
      rw [strictImprovePhi_of_ge hu, strictImprovePhi_of_ge (hu.trans huv)]; nlinarith
    intro u _ v _ huv
    by_cases hv : v ≤ 2
    · exact hL u v huv hv
    · by_cases hu : 2 ≤ u
      · exact hR u v hu huv
      · exact (hL u 2 (le_of_not_ge hu) le_rfl).trans (hR 2 v le_rfl (le_of_not_ge hv))
  nonnegOn := fun z hz ↦ by
    by_cases h : z ≤ 2
    · rw [strictImprovePhi_of_le h]; nlinarith [hz.1]
    · rw [strictImprovePhi_of_ge (le_of_not_ge h)]; nlinarith [sq_nonneg (z - 2)]
  zero_of_e_eq_zero := fun _ ↦ by rw [strictImprovePhi_of_le (by norm_num)]; norm_num
  hasDerivWithinAt_left := by
    have hd : HasDerivAt (fun z : ℝ ↦ 5 * z - z ^ 2) 1 2 := by
      convert ((hasDerivAt_id' (2 : ℝ)).const_mul 5).sub ((hasDerivAt_id' (2 : ℝ)).pow 2) using 1
      norm_num
    exact hd.hasDerivWithinAt.congr (fun _ hz ↦ strictImprovePhi_of_le (le_of_lt hz))
      (strictImprovePhi_of_le le_rfl)
  hasDerivWithinAt_right := by
    have hsub : HasDerivAt (fun z : ℝ ↦ z - 2) 1 2 := (hasDerivAt_id' (2 : ℝ)).sub_const 2
    have hd : HasDerivAt (fun z : ℝ ↦ 6 + (z - 2) + (z - 2) ^ 2) 1 2 := by
      convert (hsub.const_add 6).add (hsub.pow 2) using 1; norm_num
    exact hd.hasDerivWithinAt.congr (fun _ hz ↦ strictImprovePhi_of_ge (le_of_lt hz))
      (strictImprovePhi_of_ge le_rfl)
  dMinus_nonneg := by norm_num
  dPlus_nonneg := by norm_num

/-- Inverse S-shaped problem on `[0, 4]` with linear objective `-(5/2) x` and constraints
`0 ≤ x ≤ z ≤ 2` whose initial inner approximation over `{0, 4}` has a unique optimal solution at
`(2, 2)` and strictly improves at the next IOA iteration. -/
noncomputable def strictImproveProblem : InverseSProblem (Fin 1) (Fin 1) (Fin 3) (Fin 0) where
  f p := -(5 / 2 : ℝ) * p.1 0 0
  g m p := match m with | ⟨0, _⟩ => -p.1 0 0 | ⟨1, _⟩ => p.1 0 0 - p.2.2 0 | ⟨2, _⟩ => p.2.2 0 - 2
  φ _ := strictImprovePhi
  e _ := 0
  z₀ _ := 2
  K _ := 4
  dMinus _ := 1
  dPlus _ := 1

@[simp] lemma strictImproveProblem_f (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℝ)) :
    strictImproveProblem.f p = -(5 / 2 : ℝ) * p.1 0 0 := by rfl
@[simp] lemma strictImproveProblem_g_zero
    (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    strictImproveProblem.g 0 p = -p.1 0 0 := by rfl
@[simp] lemma strictImproveProblem_g_one
    (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    strictImproveProblem.g 1 p = p.1 0 0 - p.2.2 0 := by rfl
@[simp] lemma strictImproveProblem_g_two
    (p : Matrix (Fin 1) (Fin 1) ℝ × (Fin 0 → ℝ) × (Fin 1 → ℝ)) :
    strictImproveProblem.g 2 p = p.2.2 0 - 2 := by rfl
@[simp] lemma strictImproveProblem_φ (j : Fin 1) :
    strictImproveProblem.φ j = strictImprovePhi := by rfl
@[simp] lemma strictImproveProblem_e (j : Fin 1) : strictImproveProblem.e j = 0 := by rfl
@[simp] lemma strictImproveProblem_z₀ (j : Fin 1) : strictImproveProblem.z₀ j = 2 := by rfl
@[simp] lemma strictImproveProblem_K (j : Fin 1) : strictImproveProblem.K j = 4 := by rfl
@[simp] lemma strictImproveProblem_dMinus (j : Fin 1) :
    strictImproveProblem.dMinus j = 1 := by rfl
@[simp] lemma strictImproveProblem_dPlus (j : Fin 1) : strictImproveProblem.dPlus j = 1 := by rfl

private lemma strictImprove_phiCap_eval (z : ℝ) :
    strictImproveProblem.phiCap 0 z = if z ≤ 2 then 5 * z - z ^ 2 else z + 4 := by
  rw [strictImproveProblem.phiCap_def, strictImproveProblem_φ, strictImproveProblem_z₀,
    strictImproveProblem_dMinus, concaveExt_def]
  split_ifs with h
  · exact strictImprovePhi_of_le h
  · rw [strictImprovePhi_of_le le_rfl]; ring

private lemma strictImprove_phiCup_eval (z : ℝ) :
    strictImproveProblem.phiCup 0 z = if z ≤ 2 then z + 4 else 6 + (z - 2) + (z - 2) ^ 2 := by
  rw [strictImproveProblem.phiCup_def, strictImproveProblem_φ, strictImproveProblem_z₀,
    strictImproveProblem_dPlus, convexExt_def]
  split_ifs with h
  · rw [strictImprovePhi_of_le le_rfl]; ring
  · exact strictImprovePhi_of_ge (le_of_not_ge h)

private lemma strictImprove_phiCap_concaveOn :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 4) (strictImproveProblem.phiCap 0) := by
  have heq : strictImproveProblem.phiCap 0 = concaveExt strictImprovePhi 2 1 := funext fun z ↦ by
    rw [strictImproveProblem.phiCap_def, strictImproveProblem_φ, strictImproveProblem_z₀,
      strictImproveProblem_dMinus]
  rw [heq]; exact isInverseSShaped_strictImprovePhi.concaveOn_concaveExt

private lemma strictImprove_bigM_eq :
    strictImproveProblem.bigM0 0 = 8 ∧ strictImproveProblem.bigM1 0 = 12 := by
  rw [InverseSProblem.bigM0_def, InverseSProblem.bigM1_def, strictImproveProblem_K,
    strictImprove_phiCap_eval, strictImprove_phiCup_eval]; norm_num

/-- Explicit primal-dual optimal point of `Mod-S^0` for `strictImproveProblem` on `{0, 4}`:
attains unique optimal `(x, z) = (2, 2)` with relaxed objective `LB_0 = -1`. -/
noncomputable def strictImproveModSC0 : ModSCPoint (Fin 1) (Fin 1) (Fin 0) :=
  let _ := Classical.decEq ℝ
  ⟨Matrix.of fun _ _ ↦ 2, Fin.elim0, fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ 4, fun _ ↦ 0, fun _ ↦ 4, fun _ ↦ 0, fun _ ↦ 2, fun _ _ ↦ 0,
    fun _ r ↦ if r = 0 then 1 / 2 else if r = 4 then 1 / 2 else 0⟩

/-- Explicit primal-dual optimal point of `Mod-S^c` (`c ≥ 1`) for `strictImproveProblem` on
`{2, 0, 4}`: attains `(x, z) = (0, 0)` with exact objective `LB_c = 0 = UB_c`. -/
noncomputable def strictImproveModSC1 : ModSCPoint (Fin 1) (Fin 1) (Fin 0) :=
  let _ := Classical.decEq ℝ
  ⟨Matrix.of fun _ _ ↦ 0, Fin.elim0, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 3,
    fun _ r ↦ 3 * r - strictImproveProblem.phiCap 0 r, fun _ r ↦ if r = 0 then 1 else 0⟩

/-- Explicit IOA iterate sequence on `strictImproveProblem` initialized from `{0, 4}`. -/
noncomputable def strictImproveIOASeq (c : ℕ) : ModSCPoint (Fin 1) (Fin 1) (Fin 0) :=
  if c = 0 then strictImproveModSC0 else strictImproveModSC1

/-- Definitional expansion of `strictImproveIOASeq`. -/
lemma strictImproveIOASeq_def :
    strictImproveIOASeq = fun c ↦ if c = 0 then strictImproveModSC0 else strictImproveModSC1 := by
  rfl

@[simp] lemma strictImproveIOASeq_zero : strictImproveIOASeq 0 = strictImproveModSC0 := by rfl
@[simp] lemma strictImproveIOASeq_succ (c : ℕ) :
    strictImproveIOASeq (c + 1) = strictImproveModSC1 := by rfl

private lemma strictImproveModSC0_mem :
    strictImproveModSC0 ∈ strictImproveProblem.modSCFeasible (fun _ ↦ {0, 4})
      strictImproveProblem.bigM0 strictImproveProblem.bigM1 := by
  have horig : strictImproveModSC0.toOrig ∈ strictImproveProblem.origFeasible := by
    rw [strictImproveProblem.mem_origFeasible_iff]
    simp only [ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_fst, ModSCPoint.toOrig_snd_snd]
    exact ⟨fun m ↦ by fin_cases m <;> norm_num [strictImproveProblem, strictImproveModSC0],
      fun k ↦ by obtain rfl := Subsingleton.elim k 0; norm_num [strictImproveModSC0]⟩
  obtain ⟨hobj, hkkt⟩ := kkt_pair_zero (ψ := strictImproveProblem.phiCap 0) (a := 0) (b := 4)
    (z := 2) (α := 0) (β := 2) (μ := strictImproveModSC0.μ 0) (by norm_num)
    (by norm_num [strictImproveModSC0]) (by norm_num [strictImproveModSC0])
    (by norm_num [strictImproveModSC0]) (by norm_num [strictImproveModSC0])
    (by rw [strictImprove_phiCap_eval]; norm_num) (by rw [strictImprove_phiCap_eval]; norm_num)
  exact modSCFeasible_fin1_left horig rfl rfl rfl
    (by norm_num [strictImproveModSC0]) (by norm_num [strictImproveModSC0])
    (by norm_num [strictImproveModSC0])
    (by rw [strictImprove_bigM_eq.1]; norm_num [strictImproveModSC0]) rfl
    (by rw [strictImprove_bigM_eq.2]; dsimp [strictImproveModSC0]
        rw [strictImprove_phiCup_eval]; norm_num)
    (by rw [hobj]; dsimp [strictImproveModSC0]
        rw [strictImprove_phiCap_eval, strictImprove_phiCap_eval]; norm_num) hkkt

private lemma strictImproveModSC1_mem :
    strictImproveModSC1 ∈ strictImproveProblem.modSCFeasible (fun _ ↦ {2, 0, 4})
      strictImproveProblem.bigM0 strictImproveProblem.bigM1 := by
  have horig : strictImproveModSC1.toOrig ∈ strictImproveProblem.origFeasible := by
    rw [strictImproveProblem.mem_origFeasible_iff]
    simp only [ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_fst, ModSCPoint.toOrig_snd_snd]
    exact ⟨fun m ↦ by fin_cases m <;> norm_num [strictImproveProblem, strictImproveModSC1],
      fun k ↦ by obtain rfl := Subsingleton.elim k 0; norm_num [strictImproveModSC1]⟩
  obtain ⟨hobj, hkkt⟩ := kkt_triple_mass (ψ := strictImproveProblem.phiCap 0) (m := 2) (a := 0)
    (b := 4) (z₀ := 0) (α := 0) (β := 3) (μ := strictImproveModSC1.μ 0)
    (γ := strictImproveModSC1.γ 0) (by norm_num) (by norm_num) (by norm_num) (Or.inr rfl)
    (fun _ ↦ rfl) (fun _ ↦ by dsimp [strictImproveModSC1]; ring)
    (by rw [strictImprove_phiCap_eval]; norm_num) (by rw [strictImprove_phiCap_eval]; norm_num)
    (by rw [strictImprove_phiCap_eval]; norm_num) (by rw [strictImprove_phiCap_eval]; norm_num)
  exact modSCFeasible_fin1_left horig rfl rfl rfl
    (by norm_num [strictImproveModSC1]) (by norm_num [strictImproveModSC1])
    (by norm_num [strictImproveModSC1])
    (by rw [strictImprove_bigM_eq.1]; norm_num [strictImproveModSC1]) rfl
    (by rw [strictImprove_bigM_eq.2]; dsimp [strictImproveModSC1]
        rw [strictImprove_phiCup_eval]; norm_num)
    (by rw [hobj, strictImprove_phiCap_eval]; norm_num [strictImproveModSC1]) hkkt

private lemma strictImprove_modSC_cases {S : Fin 1 → Finset ℝ}
    {r : ModSCPoint (Fin 1) (Fin 1) (Fin 0)}
    (hr : r ∈ strictImproveProblem.modSCFeasible S
      strictImproveProblem.bigM0 strictImproveProblem.bigM1) :
    0 ≤ r.x 0 0 ∧ r.x 0 0 ≤ r.z 0 ∧ r.z 0 ∈ Set.Icc (0 : ℝ) 2 ∧
      ((r.z 0 = 0 ∧ 0 ≤ r.w 0 ∧ 0 ≤ r.p 0) ∨ (r.z 0 = 2 ∧ 0 ≤ r.w 0 ∧ 6 ≤ r.p 0) ∨
        (innerApproxVal (strictImproveProblem.phiCap 0) (S 0) (r.z 0) ≤ r.w 0 ∧ 0 ≤ r.p 0)) := by
  have hmem := (strictImproveProblem.mem_modSCFeasible_iff _ _ _).mp hr
  have hbin := strictImproveProblem.mem_binaryFeasible_iff.mp hmem.1
  have horig := strictImproveProblem.mem_origFeasible_iff.mp hbin.1
  simp only [ModSCPoint.toBinary_toOrig, ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_fst,
    ModSCPoint.toOrig_snd_snd, ModSCPoint.toBinary_z, ModSCPoint.toBinary_l₀,
    ModSCPoint.toBinary_l₁] at hbin horig
  have hx0 : 0 ≤ r.x 0 0 := by have h := horig.1 0; dsimp [strictImproveProblem] at h; linarith
  have hxz : r.x 0 0 ≤ r.z 0 := by
    have h := horig.1 1; dsimp [strictImproveProblem] at h; linarith
  have hz2 : r.z 0 ≤ 2 := by have h := horig.1 2; dsimp [strictImproveProblem] at h; linarith
  have hz0 : 0 ≤ r.z 0 := by simpa using (horig.2 0).1
  have hbnd := hbin.2.2.2 0
  simp only [strictImproveProblem_z₀, strictImproveProblem_K] at hbnd
  have hepi := strictImproveProblem.modSC_epigraph_lower_bounds hr 0
  refine ⟨hx0, hxz, ⟨hz0, hz2⟩, ?_⟩
  rcases (Optimization.isBinary_iff (r.l₀ 0)).mp (hbin.2.1 0).1 with hl0 | hl0 <;>
  rcases (Optimization.isBinary_iff (r.l₁ 0)).mp (hbin.2.1 0).2 with hl1 | hl1
  · exact Or.inl ⟨by rw [hl0, hl1] at hbnd; linarith [hbnd.2],
      by simpa [hl0] using hepi.1, by simpa [hl1] using hepi.2⟩
  · have hzeq2 : r.z 0 = 2 := by rw [hl0, hl1] at hbnd; linarith [hbnd.1]
    have hp6 : 6 ≤ r.p 0 := by
      have hp := hepi.2; rw [hl1, one_mul, hzeq2, strictImprove_phiCup_eval] at hp
      norm_num at hp; exact hp
    exact Or.inr (Or.inl ⟨hzeq2, by simpa [hl0] using hepi.1, hp6⟩)
  · exact Or.inr (Or.inr ⟨by simpa [hl0] using hepi.1, by simpa [hl1] using hepi.2⟩)
  · exfalso; linarith [hbin.2.2.1 0]

private lemma strictImprove_modSC0_bound_and_unique (r : ModSCPoint (Fin 1) (Fin 1) (Fin 0))
    (hr : r ∈ strictImproveProblem.modSCFeasible (fun _ ↦ {0, 4})
      strictImproveProblem.bigM0 strictImproveProblem.bigM1) :
    -1 ≤ strictImproveProblem.modSCObj r ∧
      (strictImproveProblem.modSCObj r ≤ -1 → r.toOrig = strictImproveModSC0.toOrig) := by
  obtain ⟨hx0, hxz, hzI2, hcases⟩ := strictImprove_modSC_cases hr
  have hval := interp_pair strictImprove_phiCap_concaveOn (by norm_num : (0 : ℝ) < 4)
    ⟨hzI2.1, by linarith [hzI2.2]⟩
  rw [strictImprove_phiCap_eval, strictImprove_phiCap_eval] at hval; norm_num at hval
  rw [strictImproveProblem.modSCObj_def, Fin.sum_univ_one, Fin.sum_univ_one,
    strictImproveProblem_f]; dsimp only
  rcases hcases with ⟨hz0, hw0, hp0⟩ | ⟨hz2, hw0, hp6⟩ | ⟨hw, hp0⟩
  · exact ⟨by linarith, fun hle ↦ by exfalso; linarith⟩
  · exact ⟨by linarith, fun hle ↦ by exfalso; linarith⟩
  · refine ⟨by linarith [hzI2.2], fun hle ↦ ?_⟩
    have hxeq : r.x 0 0 = 2 := by linarith [hzI2.2]
    have hzeq : r.z 0 = 2 := by linarith [hzI2.2]
    rw [ModSCPoint.toOrig_def, ModSCPoint.toOrig_def]
    exact Prod.ext (by ext i j; fin_cases i; fin_cases j; simpa [strictImproveModSC0] using hxeq)
      (Prod.ext (funext fun i ↦ Fin.elim0 i)
        (by funext j; fin_cases j; simpa [strictImproveModSC0] using hzeq))

private lemma strictImprove_modSC1_bound (r : ModSCPoint (Fin 1) (Fin 1) (Fin 0))
    (hr : r ∈ strictImproveProblem.modSCFeasible (fun _ ↦ {2, 0, 4})
      strictImproveProblem.bigM0 strictImproveProblem.bigM1) :
    0 ≤ strictImproveProblem.modSCObj r := by
  obtain ⟨hx0, hxz, hzI2, hcases⟩ := strictImprove_modSC_cases hr
  have hval := (interp_triple (z := r.z 0) strictImprove_phiCap_concaveOn
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4)).1 hzI2
  rw [strictImprove_phiCap_eval, strictImprove_phiCap_eval] at hval; norm_num at hval
  rw [strictImproveProblem.modSCObj_def, Fin.sum_univ_one, Fin.sum_univ_one,
    strictImproveProblem_f]; dsimp only
  rcases hcases with ⟨_, hw0, hp0⟩ | ⟨_, hw0, hp6⟩ | ⟨hw, hp0⟩ <;> linarith [hzI2.1, hzI2.2]

/-- Joint intended-domain witness for strict lower-bound improvement under unique optimal
projection: `strictImproveProblem` and `strictImproveIOASeq` satisfy all convexity,
inverse S-shapedness, IOA sequence, suboptimality, and optimal-uniqueness hypotheses of
`theorem_3_lower_bound_strict_of_unique_opt` and `theorem_3_lower_bound_strict_of_unique_orig`,
strictly improving from `LB_0 = -1` to `LB_1 = 0 = UB_1`. -/
theorem strictImprove_joint_theorem_3 :
    ConvexOn ℝ Set.univ strictImproveProblem.f ∧
    (∀ m, ConvexOn ℝ Set.univ (strictImproveProblem.g m)) ∧
    (∀ j, IsInverseSShaped (strictImproveProblem.φ j) (strictImproveProblem.e j)
      (strictImproveProblem.z₀ j) (strictImproveProblem.K j)
      (strictImproveProblem.dMinus j) (strictImproveProblem.dPlus j)) ∧
    strictImproveProblem.IsIOASequence (fun _ ↦ {0, 4}) strictImproveIOASeq ∧
    ¬ strictImproveProblem.IsOrigOptimal (strictImproveIOASeq 0).toOrig ∧
    (∀ q' ∈ strictImproveProblem.modSCFeasible
        (ioaGridSeq (fun _ ↦ {0, 4}) strictImproveIOASeq 0)
        strictImproveProblem.bigM0 strictImproveProblem.bigM1,
      strictImproveProblem.modSCObj q' ≤ strictImproveProblem.modSCObj (strictImproveIOASeq 0) →
        q'.toOrig = (strictImproveIOASeq 0).toOrig ∧ q'.z = (strictImproveIOASeq 0).z) ∧
    strictImproveProblem.ioaLB strictImproveIOASeq 0 = -1 ∧
    strictImproveProblem.ioaLB strictImproveIOASeq 1 = 0 ∧
    strictImproveProblem.ioaLB strictImproveIOASeq 0 <
      strictImproveProblem.ioaLB strictImproveIOASeq 1 ∧
    strictImproveProblem.IsOrigOptimal (strictImproveIOASeq 1).toOrig := by
  have hf_conv : ConvexOn ℝ Set.univ strictImproveProblem.f :=
    convexOn_univ_of_affine' fun u v a b _ ↦ by
      simp only [strictImproveProblem_f, Prod.smul_fst, Prod.fst_add, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]; ring
  have hg_conv : ∀ m, ConvexOn ℝ Set.univ (strictImproveProblem.g m) := fun m ↦
    convexOn_univ_of_affine' fun u v a b hab ↦ by
      fin_cases m <;> dsimp only [strictImproveProblem, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul] <;> linarith
  have hφ : ∀ j : Fin 1, IsInverseSShaped (strictImproveProblem.φ j) (strictImproveProblem.e j)
      (strictImproveProblem.z₀ j) (strictImproveProblem.K j)
      (strictImproveProblem.dMinus j) (strictImproveProblem.dPlus j) := fun j ↦ by
    obtain rfl := Subsingleton.elim j 0; exact isInverseSShaped_strictImprovePhi
  have hobj0 : strictImproveProblem.modSCObj strictImproveModSC0 = -1 := by
    rw [strictImproveProblem.modSCObj_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [strictImproveProblem_f, strictImproveModSC0, Matrix.of_apply]; norm_num
  have hobj1 : strictImproveProblem.modSCObj strictImproveModSC1 = 0 := by
    rw [strictImproveProblem.modSCObj_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [strictImproveProblem_f, strictImproveModSC1, Matrix.of_apply]; norm_num
  have hseq : strictImproveProblem.IsIOASequence (fun _ ↦ {0, 4}) strictImproveIOASeq := by
    rw [strictImproveProblem.isIOASequence_iff]
    refine ⟨coversBounds_pair_fin1 strictImproveProblem rfl rfl (by norm_num), fun c ↦ ?_⟩
    cases c with
    | zero =>
      rw [strictImproveProblem.isModSCOptimal_iff, ioaGridSeq_zero, strictImproveIOASeq_zero]
      exact ⟨strictImproveModSC0_mem, fun r hr ↦
        hobj0 ▸ (strictImprove_modSC0_bound_and_unique r hr).1⟩
    | succ c =>
      rw [strictImproveProblem.isModSCOptimal_iff, strictImproveIOASeq_def,
        ioaGridSeq_two_step 0 4 2 strictImproveModSC0 strictImproveModSC1 rfl (Or.inr rfl) c,
        ← strictImproveIOASeq_def, strictImproveIOASeq_succ]
      exact ⟨strictImproveModSC1_mem, fun r hr ↦ hobj1 ▸ strictImprove_modSC1_bound r hr⟩
  have hnotopt : ¬ strictImproveProblem.IsOrigOptimal (strictImproveIOASeq 0).toOrig := by
    intro hopt
    have horig1 := strictImproveProblem.toOrig_mem_origFeasible_of_modSC strictImproveModSC1_mem
    have hle := ((strictImproveProblem.isOrigOptimal_iff _).mp hopt).2 _ horig1
    rw [strictImproveProblem.origObj_def, strictImproveProblem.origObj_def] at hle
    simp only [strictImproveIOASeq_zero, strictImproveModSC0, strictImproveModSC1,
      ModSCPoint.toOrig_fst, ModSCPoint.toOrig_snd_snd, strictImproveProblem_f,
      strictImproveProblem_φ, Fin.sum_univ_one, Matrix.of_apply] at hle
    rw [strictImprovePhi_of_le le_rfl, strictImprovePhi_of_le (by norm_num)] at hle
    norm_num at hle
  have huniq : ∀ q' ∈ strictImproveProblem.modSCFeasible
      (ioaGridSeq (fun _ ↦ {0, 4}) strictImproveIOASeq 0)
      strictImproveProblem.bigM0 strictImproveProblem.bigM1,
      strictImproveProblem.modSCObj q' ≤ strictImproveProblem.modSCObj (strictImproveIOASeq 0) →
      q'.toOrig = (strictImproveIOASeq 0).toOrig ∧ q'.z = (strictImproveIOASeq 0).z := by
    intro q' hq' hle; rw [ioaGridSeq_zero] at hq'; rw [strictImproveIOASeq_zero, hobj0] at hle
    have heq := (strictImprove_modSC0_bound_and_unique q' hq').2 hle
    rw [strictImproveIOASeq_zero]
    exact ⟨heq, by simpa only [ModSCPoint.toOrig_snd_snd] using congrArg (fun t ↦ t.2.2) heq⟩
  exact ⟨hf_conv, hg_conv, hφ, hseq, hnotopt, huniq,
    by simpa [strictImproveProblem.ioaLB_def] using hobj0,
    by simpa [strictImproveProblem.ioaLB_def] using hobj1,
    strictImproveProblem.theorem_3_lower_bound_strict_of_unique_opt hφ hseq hnotopt
      (fun q' hq' hle ↦ (huniq q' hq' hle).2),
    strictImproveProblem.theorem_2_prev_optimal_of_same_z hφ hseq (c := 1) (by simp)⟩

/-! ### 3. Joint Witness 3: Concrete Non-Differentiable Multi-Facility FLP (`flpSample`) -/

/-- Concrete two-customer, two-facility location instance with non-differentiable square-root /
quadratic production cost `costType1 40 (1/2) 50`, capacities `K_j = 100`, deflection points
`z_j^0 = 50`, fixed costs `F_j = 300`, demands `d_i = 20`, and unit shipping costs `4` (local) /
`10` (cross-facility). -/
noncomputable def flpSample : FacilityLocationProblem (Fin 2) (Fin 2) where
  F _ := 300
  c := Matrix.of fun i j ↦ if i = j then 4 else 10
  d _ := 20
  K _ := 100
  z₀ _ := 50
  φ _ := costType1 40 (1 / 2) 50
  dMinus _ := 40 / (2 * Real.sqrt 50)
  dPlus _ := 0

@[simp] lemma flpSample_F (j : Fin 2) : flpSample.F j = 300 := by rfl
@[simp] lemma flpSample_c (i j : Fin 2) : flpSample.c i j = if i = j then 4 else 10 := by rfl
@[simp] lemma flpSample_d (i : Fin 2) : flpSample.d i = 20 := by rfl
@[simp] lemma flpSample_K (j : Fin 2) : flpSample.K j = 100 := by rfl
@[simp] lemma flpSample_z₀ (j : Fin 2) : flpSample.z₀ j = 50 := by rfl
@[simp] lemma flpSample_φ (j : Fin 2) : flpSample.φ j = costType1 40 (1 / 2) 50 := by rfl
@[simp] lemma flpSample_dMinus (j : Fin 2) :
    flpSample.dMinus j = 40 / (2 * Real.sqrt 50) := by rfl
@[simp] lemma flpSample_dPlus (j : Fin 2) : flpSample.dPlus j = 0 := by rfl

/-- Explicit feasible FLP solution opening facility `0` under economies of scale
(`z_0 = 40 ≤ 50`) to serve both customers (`x_{00} = x_{10} = 20`) while keeping facility `1`
closed (`z_1 = 0`). -/
def flpSamplePoint : FLPPoint (Fin 2) (Fin 2) where
  x := Matrix.of fun _ j ↦ if j = 0 then 20 else 0
  z j := if j = 0 then 40 else 0
  l₀ j := if j = 0 then 1 else 0
  l₁ _ := 0
  lam j := if j = 0 then 1 else 0

/-- Definitional expansion of `flpSamplePoint`. -/
lemma flpSamplePoint_def : flpSamplePoint =
    ⟨Matrix.of fun _ j ↦ if j = 0 then 20 else 0, fun j ↦ if j = 0 then 40 else 0,
      fun j ↦ if j = 0 then 1 else 0, fun _ ↦ 0, fun j ↦ if j = 0 then 1 else 0⟩ := by rfl

/-- Explicit Big-$M$ feasible lift of `flpSamplePoint` into `flpSample.toInverseSProblem` under
tight Big-$M$ constants `bigM0` and `bigM1`. -/
noncomputable def flpSampleBigMPoint : BigMPoint (Fin 2) (Fin 2) (Fin 2 ⊕ Fin 2) where
  x := flpSamplePoint.x
  y := (flpToOrig flpSamplePoint).2.1
  z := flpSamplePoint.z
  l₀ := flpSamplePoint.l₀
  l₁ := flpSamplePoint.l₁
  w j := flpSamplePoint.l₀ j * flpSample.toInverseSProblem.phiCap j (flpSamplePoint.z j)
  p j := flpSamplePoint.l₁ j * flpSample.toInverseSProblem.phiCup j (flpSamplePoint.z j)

/-- Definitional expansion of `flpSampleBigMPoint`. -/
lemma flpSampleBigMPoint_def : flpSampleBigMPoint =
    ⟨flpSamplePoint.x, (flpToOrig flpSamplePoint).2.1, flpSamplePoint.z,
      flpSamplePoint.l₀, flpSamplePoint.l₁,
      fun j ↦ flpSamplePoint.l₀ j * flpSample.toInverseSProblem.phiCap j (flpSamplePoint.z j),
      fun j ↦ flpSamplePoint.l₁ j * flpSample.toInverseSProblem.phiCup j (flpSamplePoint.z j)⟩ :=
  by rfl

/-- Every facility cost function of `flpSample` satisfies `IsInverseSShaped` on `[0, 100]` with
deflection point `50` and is genuinely non-differentiable at `50`. -/
theorem flpSample_isInverseSShaped (j : Fin 2) :
    IsInverseSShaped (flpSample.toInverseSProblem.φ j) (flpSample.toInverseSProblem.e j)
      (flpSample.toInverseSProblem.z₀ j) (flpSample.toInverseSProblem.K j)
      (flpSample.toInverseSProblem.dMinus j) (flpSample.toInverseSProblem.dPlus j) ∧
    ¬ DifferentiableAt ℝ (flpSample.φ j) (flpSample.z₀ j) := by
  simp only [FacilityLocationProblem.toInverseSProblem_φ,
    FacilityLocationProblem.toInverseSProblem_e, FacilityLocationProblem.toInverseSProblem_z₀,
    FacilityLocationProblem.toInverseSProblem_K, FacilityLocationProblem.toInverseSProblem_dMinus,
    FacilityLocationProblem.toInverseSProblem_dPlus, flpSample_φ, flpSample_z₀, flpSample_K,
    flpSample_dMinus, flpSample_dPlus]
  exact ⟨isInverseSShaped_costType1 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    costType1_not_differentiableAt (by norm_num) (by norm_num) (by norm_num)⟩

/-- Joint intended-domain non-vacuity of the multi-facility reduction and Big-$M$ reformulation
on `flpSample`: verifies convexity of `f` and all `g_m`, FLP feasibility of `flpSamplePoint`,
embedded feasibility of `flpToOrig flpSamplePoint`, tight Big-$M$ feasibility of
`flpSampleBigMPoint` with `M^0 = bigM0` and `M^1 = bigM1`, and exact objective preservation. -/
theorem flpSample_feasible_nonempty :
    ConvexOn ℝ Set.univ flpSample.toInverseSProblem.f ∧
    (∀ m, ConvexOn ℝ Set.univ (flpSample.toInverseSProblem.g m)) ∧
    flpSamplePoint ∈ flpSample.flpFeasible ∧
    flpToOrig flpSamplePoint ∈ flpSample.toInverseSProblem.origFeasible ∧
    flpSampleBigMPoint ∈ flpSample.toInverseSProblem.bigMFeasible
      flpSample.toInverseSProblem.bigM0 flpSample.toInverseSProblem.bigM1 ∧
    flpSample.toInverseSProblem.bigMObj flpSampleBigMPoint =
      flpSample.flpObj flpSamplePoint := by
  have hdom : ∀ j : Fin 2, 0 ≤ flpSample.z₀ j ∧ flpSample.z₀ j ≤ flpSample.K j := fun _ ↦ by
    simp only [flpSample_z₀, flpSample_K]; norm_num
  have hflp : flpSamplePoint ∈ flpSample.flpFeasible := by
    rw [flpSample.mem_flpFeasible_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, flpSamplePoint, flpSample],
      fun j ↦ by fin_cases j <;> norm_num [flpSamplePoint],
      fun j ↦ by fin_cases j <;> norm_num [flpSamplePoint],
      fun j ↦ by fin_cases j <;> norm_num [flpSamplePoint, flpSample],
      fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, flpSamplePoint],
      fun j ↦ by fin_cases j <;> simp [flpSamplePoint],
      fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [flpSamplePoint]⟩
  have horig : flpToOrig flpSamplePoint ∈ flpSample.toInverseSProblem.origFeasible :=
    flpToOrig_mem flpSample hdom hflp
  have htoOrig : flpSampleBigMPoint.toBinary.toOrig = flpToOrig flpSamplePoint := by
    rw [BigMPoint.toBinary_toOrig, BigMPoint.toOrig_def]
    have hrt := origToFlp_flpToOrig flpSample hflp
    have hx : (flpToOrig flpSamplePoint).1 = flpSamplePoint.x := by
      simpa [origToFlp_def] using congrArg FLPPoint.x hrt
    have hz : (flpToOrig flpSamplePoint).2.2 = flpSamplePoint.z := by
      simpa [origToFlp_def] using congrArg FLPPoint.z hrt
    exact Prod.ext hx.symm (Prod.ext rfl hz.symm)
  have hbin : flpSampleBigMPoint.toBinary ∈ flpSample.toInverseSProblem.binaryFeasible := by
    rw [flpSample.toInverseSProblem.mem_binaryFeasible_iff]
    simp only [BigMPoint.toBinary_l₀, BigMPoint.toBinary_l₁, BigMPoint.toBinary_z]
    exact ⟨htoOrig ▸ horig,
      fun j ↦ by fin_cases j <;> simp [flpSampleBigMPoint, flpSamplePoint],
      fun j ↦ by fin_cases j <;> norm_num [flpSampleBigMPoint, flpSamplePoint],
      fun j ↦ by fin_cases j <;> norm_num [flpSampleBigMPoint, flpSamplePoint, flpSample]⟩
  have hφ : ∀ j : Fin 2, IsInverseSShaped (flpSample.toInverseSProblem.φ j)
      (flpSample.toInverseSProblem.e j) (flpSample.toInverseSProblem.z₀ j)
      (flpSample.toInverseSProblem.K j) (flpSample.toInverseSProblem.dMinus j)
      (flpSample.toInverseSProblem.dPlus j) := fun j ↦ (flpSample_isInverseSShaped j).1
  have hbm : flpSampleBigMPoint ∈ flpSample.toInverseSProblem.bigMFeasible
      flpSample.toInverseSProblem.bigM0 flpSample.toInverseSProblem.bigM1 := by
    rw [flpSample.toInverseSProblem.mem_bigMFeasible_iff]
    have hbin_mem := flpSample.toInverseSProblem.mem_binaryFeasible_iff.mp hbin
    have horig_mem := flpSample.toInverseSProblem.mem_origFeasible_iff.mp hbin_mem.1
    simp only [BigMPoint.toBinary_l₀, BigMPoint.toBinary_l₁, BigMPoint.toBinary_z,
      flpSampleBigMPoint] at hbin_mem
    simp only [BigMPoint.toBinary_toOrig, BigMPoint.toOrig_snd_snd,
      flpSampleBigMPoint] at horig_mem
    refine ⟨hbin, fun j ↦ ⟨?_, ?_⟩⟩
    · exact (flpSample.toInverseSProblem.theorem_1_bigM0_acceptable j (hφ j)).2.2.1
        (flpSamplePoint.l₀ j) (flpSamplePoint.z j) (hbin_mem.2.1 j).1 (horig_mem.2 j)
    · exact (flpSample.toInverseSProblem.theorem_1_bigM1_acceptable j (hφ j)).2.2.1
        (flpSamplePoint.l₁ j) (flpSamplePoint.z j) (hbin_mem.2.1 j).2 (horig_mem.2 j)
        (fun h1 ↦ by dsimp [flpSamplePoint] at h1; norm_num at h1)
  have hobj : flpSample.toInverseSProblem.bigMObj flpSampleBigMPoint =
      flpSample.flpObj flpSamplePoint := by
    calc flpSample.toInverseSProblem.bigMObj flpSampleBigMPoint
        = flpSample.toInverseSProblem.binaryObj flpSampleBigMPoint.toBinary := by
            rw [flpSample.toInverseSProblem.bigMObj_def,
              flpSample.toInverseSProblem.binaryObj_def, BigMPoint.toBinary_x,
              BigMPoint.toBinary_y]
            simp only [BigMPoint.toBinary_l₀, BigMPoint.toBinary_l₁, BigMPoint.toBinary_z,
              flpSampleBigMPoint]
      _ = flpSample.toInverseSProblem.origObj (flpToOrig flpSamplePoint) := by
            rw [flpSample.toInverseSProblem.binaryObj_eq_origObj hφ hbin, htoOrig]
      _ = flpSample.flpObj flpSamplePoint := origObj_flpToOrig flpSample hflp
  exact ⟨flp_f_convexOn flpSample, flp_g_convexOn flpSample, hflp, horig, hbm, hobj⟩

/-! ### 4. Joint Witnesses 4: Unconditional IOA & Kelley Cutting-Plane Convergence -/

/-- Compactness of the original feasible set of `exProblem`. -/
theorem exProblem_isCompact_origFeasible : IsCompact exProblem.origFeasible := by
  refine exProblem.isCompact_origFeasible_of_convex exProblem_g_convexOn
    ⟨7, fun p hp ↦ ⟨fun i j ↦ ?_, fun n ↦ Fin.elim0 n⟩⟩
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  have hg := (exProblem.mem_origFeasible_iff.mp hp).1
  have hg3 : 1 - p.1 0 0 ≤ 0 := by simpa using hg 3
  have hg4 : p.1 0 0 - 7 ≤ 0 := by simpa using hg 4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Unconditional global convergence and finite `ε`-termination of Algorithm 1 (`IOAalgo`) on
`exProblem` from `S₀ = {1, 7}` to the optimal value `-423 / 8`. -/
theorem exProblem_unconditional_ioa_convergence :
    ∃ q : ℕ → ModSCPoint (Fin 1) (Fin 1) (Fin 0),
      exProblem.IsIOASequence (fun _ ↦ {1, 7}) q ∧
      Monotone (exProblem.ioaLB q) ∧
      Filter.Tendsto (exProblem.ioaLB q) Filter.atTop (nhds (-423 / 8)) ∧
      Filter.Tendsto (exProblem.ioaUB q) Filter.atTop (nhds (-423 / 8)) ∧
      Filter.Tendsto (fun c ↦ exProblem.ioaUB q c - exProblem.ioaLB q c)
        Filter.atTop (nhds 0) ∧
      ∀ ε > 0, ∃ c, exProblem.ioaUB q c - exProblem.ioaLB q c ≤ ε := by
  have hS₀ : exProblem.CoversBounds (fun _ ↦ {1, 7}) :=
    coversBounds_pair_fin1 exProblem (exProblem_e 0) (exProblem_K 0) (by norm_num)
  obtain ⟨q, rStar, hseq, hrStar, _, hmono, _, _, hlb_lim, hub_lim, hgap_lim, heps⟩ :=
    exProblem.algorithm_1_unconditional_convergence exProblem_isInverseSShaped
      (convexOn_univ_continuous_prod2 exProblem_f_convexOn)
      exProblem_isCompact_origFeasible ⟨exOptPoint, exOptPoint_mem_origFeasible⟩ hS₀
  have hobj : exProblem.origObj rStar = -423 / 8 := by
    have hle1 := ((exProblem.isOrigOptimal_iff _).mp hrStar).2 exOptPoint
      exOptPoint_mem_origFeasible
    have hle2 := ((exProblem.isOrigOptimal_iff _).mp exProblem_isOrigOptimal).2 rStar
      ((exProblem.isOrigOptimal_iff _).mp hrStar).1
    rw [exProblem_opt_value] at hle1 hle2
    linarith
  rw [hobj] at hlb_lim hub_lim
  exact ⟨q, hseq, hmono, hlb_lim, hub_lim, hgap_lim, heps⟩

private lemma exProblem_phiCup_hasDerivAt (v : ℝ) :
    HasDerivAt (exProblem.phiCup 0) (if v ≤ 5 then 0 else 3 * v ^ 2 - 30 * v + 75) v := by
  have hpoly : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 3 - 15 * z ^ 2 + 75 * z)
      (3 * x ^ 2 - 30 * x + 75) x := fun x ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ z ^ 3) (3 * x ^ 2) x := by
      convert (hasDerivAt_id' x).pow 3 using 1; ring
    have h2 : HasDerivAt (fun z : ℝ ↦ 15 * z ^ 2) (30 * x) x := by
      convert ((hasDerivAt_id' x).pow 2).const_mul (15 : ℝ) using 1; ring
    have h3 : HasDerivAt (fun z : ℝ ↦ 75 * z) 75 x := by
      simpa using (hasDerivAt_id' x).const_mul (75 : ℝ)
    convert (h1.sub h2).add h3 using 1
  rcases lt_trichotomy v 5 with hvlt | rfl | hvgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hvlt) h]
    refine (hasDerivAt_const v (125 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hvlt] with z hz
    rw [exProblem_phiCup_eval, ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hz) h]
  · norm_num
    have hleft : HasDerivWithinAt (exProblem.phiCup 0) 0 (Set.Iic (5 : ℝ)) 5 :=
      (hasDerivAt_const (5 : ℝ) (125 : ℝ)).hasDerivWithinAt.congr
        (fun z hz ↦ by
          rw [exProblem_phiCup_eval]
          exact ite_eq_left_iff.mpr fun h ↦ absurd hz h)
        (by rw [exProblem_phiCup_eval]; norm_num)
    have hright : HasDerivWithinAt (exProblem.phiCup 0) 0 (Set.Ici (5 : ℝ)) 5 := by
      have hp5 : HasDerivAt (fun z : ℝ ↦ z ^ 3 - 15 * z ^ 2 + 75 * z) 0 5 := by
        convert hpoly 5 using 1; norm_num
      refine hp5.hasDerivWithinAt.congr (fun z hz ↦ ?_) (by rw [exProblem_phiCup_eval]; norm_num)
      rw [exProblem_phiCup_eval]
      split_ifs with hle
      · obtain rfl : z = 5 := le_antisymm hle hz; norm_num
      · rfl
    have huniv : HasDerivWithinAt (exProblem.phiCup 0) 0 Set.univ 5 := by
      rw [← Set.Iic_union_Ici]; exact hleft.union hright
    exact hasDerivWithinAt_univ.mp huniv
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hvgt)]
    refine (hpoly v).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hvgt] with z hz
    rw [exProblem_phiCup_eval, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz)]

/-- Unconditional existence and global convergence of a Kelley cutting-plane sequence for
`Mod-S^c-Linear` on `exProblem` from `S = {1, 7}` and `F₀ = ∅`. -/
theorem exProblem_unconditional_cuttingPlane :
    ∃ (M2 : Fin 1 → ℝ) (seq : ℕ → ModSCLinearPoint (Fin 1) (Fin 1) (Fin 0)),
      (∀ j, 0 ≤ M2 j) ∧
      Optimization.IsKelleySeq
        (exProblem.modSCLinearBaseSet (fun _ ↦ {1, 7}) exProblem.bigM0 exProblem.bigM1
          M2 (fun _ ↦ 1))
        exProblem.modSCLinearObj
        (exProblem.cpCut (fun _ v ↦ if v ≤ 5 then 0 else 3 * v ^ 2 - 30 * v + 75))
        (Optimization.kelleyCutSeq ∅ seq) seq ∧
      Filter.Tendsto (fun t ↦ exProblem.cpUpperBound (seq t) - exProblem.cpLowerBound (seq t))
        Filter.atTop (nhds 0) ∧
      ∀ ε > 0, ∃ t : ℕ, exProblem.cpUpperBound (seq t) - exProblem.cpLowerBound (seq t) ≤ ε := by
  let slope : Fin 1 → ℝ → ℝ := fun _ v ↦ if v ≤ 5 then 0 else 3 * v ^ 2 - 30 * v + 75
  have hS : exProblem.CoversBounds (fun _ ↦ {1, 7}) :=
    coversBounds_pair_fin1 exProblem (exProblem_e 0) (exProblem_K 0) (by norm_num)
  have hconv0 : ConvexOn ℝ (Set.Icc (exProblem.e 0) (exProblem.K 0)) (exProblem.phiCup 0) := by
    have heq : exProblem.phiCup 0 = convexExt exPhi 5 0 := funext fun z ↦ by
      rw [exProblem.phiCup_def, exProblem_φ, exProblem_z₀, exProblem_dPlus]
    rw [exProblem_e, exProblem_K, heq]
    exact isInverseSShaped_exPhi.convexOn_convexExt
  have hSub : ∀ j, ∀ v ∈ Set.Icc (exProblem.e j) (exProblem.K j),
      IsConvexSubgrad (exProblem.phiCup j) (Set.Icc (exProblem.e j) (exProblem.K j)) v
        (slope j v) := by
    intro j v hv
    obtain rfl := Subsingleton.elim j 0
    exact isConvexSubgrad_of_hasDerivAt hconv0 hv (exProblem_phiCup_hasDerivAt v)
  have hSlopeBdd : ∀ j, ∃ C : ℝ, ∀ v ∈ Set.Icc (exProblem.e j) (exProblem.K j),
      |slope j v| ≤ C := by
    intro j
    obtain rfl := Subsingleton.elim j 0
    refine ⟨100, fun v hv ↦ ?_⟩
    simp only [exProblem_e, exProblem_K, Set.mem_Icc] at hv
    dsimp only [slope]
    split_ifs with hle
    · norm_num
    · have hgt : 5 < v := lt_of_not_ge hle
      exact abs_le.mpr ⟨by nlinarith [hv.2], by nlinarith [hv.2]⟩
  have hconc0 : ConcaveOn ℝ (Set.Icc (exProblem.e 0) (exProblem.K 0)) (exProblem.phiCap 0) := by
    have heq : exProblem.phiCap 0 = concaveExt exPhi 5 0 := funext fun z ↦ by
      rw [exProblem.phiCap_def, exProblem_φ, exProblem_z₀, exProblem_dMinus]
    rw [exProblem_e, exProblem_K, heq]
    exact isInverseSShaped_exPhi.concaveOn_concaveExt
  have hS0 := (exProblem.coversBounds_iff _).mp hS 0
  obtain ⟨M2_0, hM2_0_nn, hM2_0⟩ := exists_uniform_bigM2 hconc0 hS0.1 hS0.2.1 hS0.2.2
  let M2 : Fin 1 → ℝ := fun _ ↦ M2_0
  have hM2_nn : ∀ j, 0 ≤ M2 j := fun _ ↦ hM2_0_nn
  have hM2 : ∀ j, ∀ z ∈ Set.Icc (exProblem.e j) (exProblem.K j),
      ∃ μ α β γ u, IsInnerApproxKKT (exProblem.phiCap j) ({1, 7}) z μ α β γ ∧
        IsCompSlackLinearized ({1, 7}) (M2 j) 1 μ γ u := fun j z hz ↦ by
    obtain rfl := Subsingleton.elim j 0
    exact hM2_0 z hz
  obtain ⟨seq, hSeq⟩ := exProblem.exists_isKelleySeq_modSCLinear exProblem_isInverseSShaped
    (convexOn_univ_continuous_prod2 exProblem_f_convexOn)
    exProblem_isCompact_origFeasible ⟨exOptPoint, exOptPoint_mem_origFeasible⟩
    hS (fun _ ↦ le_rfl) hM2 hSub ∅
  exact ⟨M2, seq, hM2_nn, hSeq,
    exProblem.cuttingPlane_gap_tendsto_zero exProblem_isInverseSShaped hSub hSlopeBdd hSeq,
    fun _ hε ↦ exProblem.cuttingPlane_terminates_eps exProblem_isInverseSShaped hSub hSlopeBdd
      hSeq hε⟩

/-- Unconditional optimal-solution attainment, IOA sequence existence, and global Algorithm 1
convergence on the non-differentiable multi-facility location instance `flpSample` initialized
from `S₀ = fun _ ↦ {0, 100}`. -/
theorem flpSample_unconditional_convergence :
    (∃ qOpt, flpSample.IsFLPOptimal qOpt) ∧
    (∃ qSeq : ℕ → ModSCPoint (Fin 2) (Fin 2) (Fin 2 ⊕ Fin 2),
      flpSample.toInverseSProblem.IsIOASequence (fun _ ↦ {0, 100}) qSeq) ∧
    ∃ (q : ℕ → ModSCPoint (Fin 2) (Fin 2) (Fin 2 ⊕ Fin 2)) (qStar : FLPPoint (Fin 2) (Fin 2)),
      flpSample.toInverseSProblem.IsIOASequence (fun _ ↦ {0, 100}) q ∧
      flpSample.IsFLPOptimal qStar ∧
      (∀ c, flpSample.toInverseSProblem.ioaLB q c ≤ flpSample.flpObj qStar) ∧
      Monotone (flpSample.toInverseSProblem.ioaLB q) ∧
      (∀ c, ¬ flpSample.IsFLPOptimal (origToFlp (q c).toOrig) →
        (∀ q' ∈ flpSample.toInverseSProblem.modSCFeasible
            (ioaGridSeq (fun _ ↦ {0, 100}) q c)
            flpSample.toInverseSProblem.bigM0 flpSample.toInverseSProblem.bigM1,
          flpSample.toInverseSProblem.modSCObj q' ≤
            flpSample.toInverseSProblem.modSCObj (q c) →
          q'.z = (q c).z) →
        flpSample.toInverseSProblem.ioaLB q c <
          flpSample.toInverseSProblem.ioaLB q (c + 1)) ∧
      (∀ c, (q (c + 1)).z = (q c).z →
        flpSample.toInverseSProblem.ioaLB q (c + 1) =
          flpSample.toInverseSProblem.ioaUB q (c + 1) ∧
        flpSample.IsFLPOptimal (origToFlp (q (c + 1)).toOrig)) ∧
      Filter.Tendsto (flpSample.toInverseSProblem.ioaLB q) Filter.atTop
        (nhds (flpSample.flpObj qStar)) ∧
      Filter.Tendsto (flpSample.toInverseSProblem.ioaUB q) Filter.atTop
        (nhds (flpSample.flpObj qStar)) ∧
      Filter.Tendsto (fun c ↦ flpSample.toInverseSProblem.ioaUB q c -
          flpSample.toInverseSProblem.ioaLB q c)
        Filter.atTop (nhds 0) ∧
      ∀ ε > 0, ∃ c, flpSample.toInverseSProblem.ioaUB q c -
        flpSample.toInverseSProblem.ioaLB q c ≤ ε := by
  have hφ : ∀ j : Fin 2, IsInverseSShaped (flpSample.φ j) 0 (flpSample.z₀ j)
      (flpSample.K j) (flpSample.dMinus j) (flpSample.dPlus j) := by
    intro j
    have h := (flpSample_isInverseSShaped j).1
    simp only [FacilityLocationProblem.toInverseSProblem_φ,
      FacilityLocationProblem.toInverseSProblem_e, FacilityLocationProblem.toInverseSProblem_z₀,
      FacilityLocationProblem.toInverseSProblem_K, FacilityLocationProblem.toInverseSProblem_dMinus,
      FacilityLocationProblem.toInverseSProblem_dPlus] at h
    exact h
  have hne : flpSample.flpFeasible.Nonempty := ⟨flpSamplePoint, flpSample_feasible_nonempty.2.2.1⟩
  have hS₀ : flpSample.toInverseSProblem.CoversBounds (fun _ ↦ {0, 100}) := by
    rw [flpSample.toInverseSProblem.coversBounds_iff]
    intro j
    simp only [FacilityLocationProblem.toInverseSProblem_e,
      FacilityLocationProblem.toInverseSProblem_K, flpSample_K]
    refine ⟨by simp, by simp, fun r hr ↦ ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
  exact ⟨flpSample.exists_isFLPOptimal hφ hne,
    flpSample.exists_isIOASequence hφ hne hS₀,
    flpSample.algorithm_1_unconditional_convergence hφ hne hS₀⟩

end Papers.arxiv_2307_13781

end
