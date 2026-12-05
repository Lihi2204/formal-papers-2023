module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Saif R. Kazi, Anatoly
   Zlotnik, "Transitions from Monotonicity to Chaos in Gas Mixture Dynamics in Pipeline
   Networks", arXiv:2303.17692, https://arxiv.org/abs/2303.17692. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_17692.EquivalentSystems

/-!
# Looped Network Case Study and Lower-Bound Ordering (Section 6)

Formalization of Section 6 (`arXiv:2303.17692`, ): the 5-node looped
Gyrya–Zlotnik test network, its 240-edge 1 km spatial refinement, boundary conditions and controls
for Examples 1–5, and the lower-bound non-crossing theorem for zero-hydrogen trajectories in
Example 5.

## Main declarations

- `uniformTrunkPipe`, `branchDiameterPipe`, `gyryaZlotnikNetwork`,
  `gyryaZlotnikNetwork_totalLength`, `gyryaZlotnikNetwork_noIncomingToSlack`.
- `gyryaZlotnikRefinedNetwork`, `gyryaZlotnikRefinedNetwork_counts`,
  `gyryaZlotnikRefinedNetwork_pipe_length`, `gyryaZlotnikRefinedNetwork_totalLength`,
  `gyryaZlotnikRefinedNetwork_noIncomingToSlack`.
- `gyryaZlotnikControls`, `ex1Controls`, `ex3Controls`, `ex5Controls`, `ex1SlackPressure`,
  `ex2SlackPressure`, `ex5SlackPressure`, `ex1SlackConc`, `ex1InjConc`, `ex1InjFlow`,
  `ex1Withdraw`, `ex3InjFlow`, `ex3Withdraw`, `ex5Withdraw`, `ex1_to_ex5_bc_wellPosed`,
  `ex5_no_strict_concentration_crossing`.

## Source correspondence

- `main.tex`: network topology (Fig. 2),
  240-edge 1 km discretization, Examples 1–5 parameters (with $\underline{\mu}_{\text{red}}$,
  $\underline{\mu}_{\text{yellow}}$, $\underline{\mu}_{\text{purple}}$ bound to edges `0`, `1`,
  `4`), and Example 5 lower-bound non-crossing property.

## Formalization Notes

None.
-/

@[expose] public section

open Set PaperLib PaperLib.PipeFlow
open scoped Topology BigOperators

namespace Papers.arxiv_2303_17692

/-! ### 1. Network Case Study (Section 6) -/

section NetworkCaseStudy

/-- Uniform trunk-diameter pipe ($D = 0.9144\ \mathrm{m}$, $\lambda = 0.01$) of length `len`. -/
def uniformTrunkPipe (len : ℝ) (hlen : 0 < len) : GasPipe :=
  { length := len, diameter := 0.9144, friction := 0.01,
    length_pos := hlen, diameter_pos := by norm_num, friction_pos := by norm_num }

/-- Branch-diameter pipe ($D = 0.635\ \mathrm{m}$, $\lambda = 0.015$) of length `len`. -/
def branchDiameterPipe (len : ℝ) (hlen : 0 < len) : GasPipe :=
  { length := len, diameter := 0.635, friction := 0.015,
    length_pos := hlen, diameter_pos := by norm_num, friction_pos := by norm_num }

/-- Five-node, five-edge looped Gyrya–Zlotnik test network (`slack 0`, `injection 1`,
`withdrawals 2, 3, 4`). -/
def gyryaZlotnikNetwork : GasNetwork :=
  { edgeCount := 5, nodeCount := 5, src := ![0, 2, 1, 2, 3], tgt := ![2, 1, 3, 3, 4],
    noSelfLoop := by intro k; fin_cases k <;> decide,
    slackCount := 1, injCount := 1, withdrawCount := 3, nodeCount_eq := rfl,
    pipe := ![trunkGasPipe, uniformTrunkPipe 70000 (by norm_num),
      uniformTrunkPipe 10000 (by norm_num), branchGasPipe, uniformTrunkPipe 80000 (by norm_num)],
    waves := hydrogenMethaneWaveSpeeds }

/-- Total pipeline length of `gyryaZlotnikNetwork` equals $240{,}000\ \mathrm{m}$. -/
theorem gyryaZlotnikNetwork_totalLength :
    (∑ k : Fin gyryaZlotnikNetwork.edgeCount, (gyryaZlotnikNetwork.pipe k).length) = 240000 := by
  have he : (∑ k : Fin gyryaZlotnikNetwork.edgeCount, (gyryaZlotnikNetwork.pipe k).length) =
      ∑ k : Fin 5, (gyryaZlotnikNetwork.pipe (finCongr rfl k)).length :=
    (Fintype.sum_equiv (finCongr (rfl : 5 = gyryaZlotnikNetwork.edgeCount))
      _ _ (fun _ ↦ rfl)).symm
  rw [he, Fin.sum_univ_five]
  change trunkGasPipe.length + 70000 + 10000 + branchGasPipe.length + 80000 = 240000
  rw [show trunkGasPipe.length = 20000 from rfl, show branchGasPipe.length = 60000 from rfl]
  norm_num

/-- No edge of `gyryaZlotnikNetwork` enters its slack node. -/
theorem gyryaZlotnikNetwork_noIncomingToSlack : gyryaZlotnikNetwork.NoIncomingToSlack := by
  intro i; ext k; fin_cases i; fin_cases k <;>
    simp only [GasNetwork.mem_inEdges, Finset.notMem_empty, iff_false] <;>
    intro h <;> have hv := congrArg Fin.val h <;>
    rw [GasNetwork.slackNode_val] at hv <;> revert hv <;> decide

/-- Edge source index map for the 1 km refined Gyrya–Zlotnik network. -/
def refinedEdgeSrcNat (k : ℕ) : ℕ :=
  if k < 20 then if k = 0 then 0 else 4 + k
  else if k < 90 then if k = 20 then 2 else 3 + k
  else if k < 100 then if k = 90 then 1 else 2 + k
  else if k < 160 then if k = 100 then 2 else 1 + k
  else if k = 160 then 3 else k

/-- Edge target index map for the 1 km refined Gyrya–Zlotnik network. -/
def refinedEdgeTgtNat (k : ℕ) : ℕ :=
  if k < 20 then if k = 19 then 2 else 5 + k
  else if k < 90 then if k = 89 then 1 else 4 + k
  else if k < 100 then if k = 99 then 3 else 3 + k
  else if k < 160 then if k = 159 then 3 else 2 + k
  else if k = 239 then 4 else 1 + k

/-- Index bound `refinedEdgeSrcNat k < 240` for `k < 240`. -/
lemma refinedEdgeSrcNat_lt {k : ℕ} (hk : k < 240) : refinedEdgeSrcNat k < 240 := by
  dsimp only [refinedEdgeSrcNat]; split_ifs <;> omega
/-- Index bound `refinedEdgeTgtNat k < 240` for `k < 240`. -/
lemma refinedEdgeTgtNat_lt {k : ℕ} (hk : k < 240) : refinedEdgeTgtNat k < 240 := by
  dsimp only [refinedEdgeTgtNat]; split_ifs <;> omega
/-- Distinctness `refinedEdgeSrcNat k ≠ refinedEdgeTgtNat k` on all refined edges. -/
lemma refinedEdgeSrcNat_ne_tgt (k : ℕ) : refinedEdgeSrcNat k ≠ refinedEdgeTgtNat k := by
  dsimp only [refinedEdgeSrcNat, refinedEdgeTgtNat]; split_ifs <;> omega

private lemma refinedEdgeTgtNat_ne_zero {k : ℕ} (hk : k < 240) : refinedEdgeTgtNat k ≠ 0 := by
  dsimp only [refinedEdgeTgtNat]; split_ifs <;> omega

/-- One-kilometer spatial refinement of `gyryaZlotnikNetwork`: $240$ edges of length
$1000\ \mathrm{m}$ and $240$ nodes ($1$ slack, $1$ injection, $238$ withdrawal/auxiliary). -/
def gyryaZlotnikRefinedNetwork : GasNetwork :=
  { edgeCount := 240, nodeCount := 240,
    src := fun k ↦ ⟨refinedEdgeSrcNat k.val, refinedEdgeSrcNat_lt k.isLt⟩,
    tgt := fun k ↦ ⟨refinedEdgeTgtNat k.val, refinedEdgeTgtNat_lt k.isLt⟩,
    noSelfLoop := fun k h ↦ refinedEdgeSrcNat_ne_tgt k.val (congrArg Fin.val h),
    slackCount := 1, injCount := 1, withdrawCount := 238, nodeCount_eq := rfl,
    pipe := fun k ↦ if 100 ≤ k.val ∧ k.val < 160 then branchDiameterPipe 1000 (by norm_num)
      else uniformTrunkPipe 1000 (by norm_num),
    waves := hydrogenMethaneWaveSpeeds }

/-- Cardinality and segment-endpoint summary for `gyryaZlotnikRefinedNetwork`. -/
theorem gyryaZlotnikRefinedNetwork_counts :
    gyryaZlotnikRefinedNetwork.edgeCount = 240 ∧ gyryaZlotnikRefinedNetwork.nodeCount = 240 ∧
      gyryaZlotnikRefinedNetwork.slackCount = 1 ∧ gyryaZlotnikRefinedNetwork.injCount = 1 ∧
      gyryaZlotnikRefinedNetwork.withdrawCount = 238 ∧
      (gyryaZlotnikRefinedNetwork.src ⟨0, by decide⟩).val = 0 ∧
      (gyryaZlotnikRefinedNetwork.tgt ⟨19, by decide⟩).val = 2 ∧
      (gyryaZlotnikRefinedNetwork.src ⟨20, by decide⟩).val = 2 ∧
      (gyryaZlotnikRefinedNetwork.tgt ⟨89, by decide⟩).val = 1 ∧
      (gyryaZlotnikRefinedNetwork.src ⟨90, by decide⟩).val = 1 ∧
      (gyryaZlotnikRefinedNetwork.tgt ⟨99, by decide⟩).val = 3 ∧
      (gyryaZlotnikRefinedNetwork.src ⟨100, by decide⟩).val = 2 ∧
      (gyryaZlotnikRefinedNetwork.tgt ⟨159, by decide⟩).val = 3 ∧
      (gyryaZlotnikRefinedNetwork.src ⟨160, by decide⟩).val = 3 ∧
      (gyryaZlotnikRefinedNetwork.tgt ⟨239, by decide⟩).val = 4 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩; repeat' constructor

/-- Every edge of `gyryaZlotnikRefinedNetwork` has length $1000\ \mathrm{m}$ ($1\ \mathrm{km}$). -/
theorem gyryaZlotnikRefinedNetwork_pipe_length (k : Fin gyryaZlotnikRefinedNetwork.edgeCount) :
    (gyryaZlotnikRefinedNetwork.pipe k).length = 1000 := by
  change (if 100 ≤ k.val ∧ k.val < 160 then branchDiameterPipe 1000 _
    else uniformTrunkPipe 1000 _).length = 1000
  split_ifs <;> rfl

/-- Total length of `gyryaZlotnikRefinedNetwork` equals $240{,}000\ \mathrm{m}$. -/
theorem gyryaZlotnikRefinedNetwork_totalLength :
    (∑ k : Fin gyryaZlotnikRefinedNetwork.edgeCount,
      (gyryaZlotnikRefinedNetwork.pipe k).length) = 240000 := by
  simp_rw [gyryaZlotnikRefinedNetwork_pipe_length, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  change (240 : ℝ) * 1000 = 240000; norm_num

/-- No edge of `gyryaZlotnikRefinedNetwork` enters its slack node. -/
theorem gyryaZlotnikRefinedNetwork_noIncomingToSlack :
    gyryaZlotnikRefinedNetwork.NoIncomingToSlack := by
  intro i; ext k; simp only [GasNetwork.mem_inEdges, Finset.notMem_empty, iff_false]; intro h
  have hv := congrArg Fin.val h; rw [GasNetwork.slackNode_val] at hv
  have hi0 : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  change refinedEdgeTgtNat k.val = i.val at hv; rw [hi0] at hv
  exact refinedEdgeTgtNat_ne_zero k.isLt hv

/-- Compressor controls on `gyryaZlotnikNetwork` parameterized by `(μRed, μYellow, μPurple)`. -/
def gyryaZlotnikControls (μRed μYellow μPurple : ℝ) (h1 : 1 ≤ μRed) (h2 : 1 ≤ μYellow)
    (h3 : 1 ≤ μPurple) : NetworkControls gyryaZlotnikNetwork.edgeCount :=
  { muUnder := ![μRed, μYellow, 1, 1, μPurple], muOver := fun _ ↦ 1,
    one_le_muUnder := fun k ↦ by fin_cases k; exacts [h1, h2, le_rfl, le_rfl, h3],
    one_le_muOver := fun _ ↦ le_rfl }

/-- Compressor controls for Examples 1–2 (`1.0678`, `1.0140`, `1.0734`). -/
def ex1Controls : NetworkControls gyryaZlotnikNetwork.edgeCount :=
  gyryaZlotnikControls 1.0678 1.0140 1.0734 (by norm_num) (by norm_num) (by norm_num)
/-- Compressor controls for Examples 3–4 (`1.1096`, `1.0057`, `1.1301`). -/
def ex3Controls : NetworkControls gyryaZlotnikNetwork.edgeCount :=
  gyryaZlotnikControls 1.1096 1.0057 1.1301 (by norm_num) (by norm_num) (by norm_num)
/-- Compressor controls for Example 5 (`1.0240`, `1.0029`, `1.0199`). -/
def ex5Controls : NetworkControls gyryaZlotnikNetwork.edgeCount :=
  gyryaZlotnikControls 1.0240 1.0029 1.0199 (by norm_num) (by norm_num) (by norm_num)
/-- Slack pressure in Examples 1 and 3 ($5\ \mathrm{MPa}$). -/
def ex1SlackPressure : ℝ := 5e6
/-- Slack pressure in Examples 2 and 4 ($10\ \mathrm{MPa}$). -/
def ex2SlackPressure : ℝ := 10e6
/-- Slack pressure in Example 5 ($11\ \mathrm{MPa}$). -/
def ex5SlackPressure : ℝ := 11e6
/-- Slack-node hydrogen mass fraction in Examples 1–2: $0.01 (1 + \sin(4\pi t / T))$. -/
noncomputable def ex1SlackConc (T t : ℝ) : ℝ := 0.01 * (1 + Real.sin (4 * Real.pi * t / T))
/-- Injection-node hydrogen mass fraction in Examples 1–2: $0.125 (1 + \sin(12\pi t / T))$. -/
noncomputable def ex1InjConc (T t : ℝ) : ℝ := 0.125 * (1 + Real.sin (12 * Real.pi * t / T))
/-- Injection mass inflow in Examples 1–2 ($3\ \mathrm{kg/s}$). -/
def ex1InjFlow (_t : ℝ) : ℝ := 3
/-- Withdrawal vector `(black, maroon, cyan)` in Examples 1–2. -/
noncomputable def ex1Withdraw (T wCyan t : ℝ) (j : Fin gyryaZlotnikNetwork.withdrawCount) : ℝ :=
  if j.val = 0 then 60 * (1 - Real.sin (6 * Real.pi * t / T)) else if j.val = 1 then 0 else wCyan
/-- Injection mass inflow in Examples 3–4: $9 (1 + \sin(6\pi t / T))\ (\mathrm{kg/s})$. -/
noncomputable def ex3InjFlow (T t : ℝ) : ℝ := 9 * (1 + Real.sin (6 * Real.pi * t / T))
/-- Withdrawal vector `(black, maroon, cyan)` in Examples 3–4. -/
noncomputable def ex3Withdraw (T wCyan t : ℝ) (j : Fin gyryaZlotnikNetwork.withdrawCount) : ℝ :=
  if j.val = 0 then 100 * (1 - Real.sin (6 * Real.pi * t / T)) else if j.val = 1 then 0 else wCyan
/-- Withdrawal vector `(black, maroon, cyan)` in Example 5. -/
noncomputable def ex5Withdraw (T t : ℝ) (j : Fin gyryaZlotnikNetwork.withdrawCount) : ℝ :=
  if j.val = 0 then 100 * (1 - Real.sin (6 * Real.pi * t / T))
  else if j.val = 1 then 0 else 130 * (1 + 0.5 * Real.sin (6 * Real.pi * t / T))

/-- Physical bounds, control positivity, and ordered perturbations for Examples 1–5. -/
theorem ex1_to_ex5_bc_wellPosed (T t : ℝ) :
    ex1SlackPressure < ex2SlackPressure ∧ ex2SlackPressure < ex5SlackPressure ∧
      (∀ k, 1 ≤ ex1Controls.muUnder k ∧ 1 ≤ ex3Controls.muUnder k ∧
        1 ≤ ex5Controls.muUnder k) ∧
      ex1SlackConc T t ∈ Icc 0 1 ∧ ex1InjConc T t ∈ Icc 0 1 ∧
      0 ≤ ex1InjFlow t ∧ (∀ j, 0 ≤ ex1Withdraw T 110 t j) ∧
      (∀ j, ex1Withdraw T 110 t j ≤ ex1Withdraw T 130 t j) ∧
      0 ≤ ex3InjFlow T t ∧ (∀ j, 0 ≤ ex3Withdraw T 130 t j) ∧
      (∀ j, ex3Withdraw T 130 t j ≤ ex3Withdraw T 150 t j) ∧
      (∀ j, 0 ≤ ex5Withdraw T t j) := by
  have h1a := Real.neg_one_le_sin (4 * Real.pi * t / T)
  have h1b := Real.sin_le_one (4 * Real.pi * t / T)
  have h2a := Real.neg_one_le_sin (12 * Real.pi * t / T)
  have h2b := Real.sin_le_one (12 * Real.pi * t / T)
  have h3a := Real.neg_one_le_sin (6 * Real.pi * t / T)
  have h3b := Real.sin_le_one (6 * Real.pi * t / T)
  refine ⟨by norm_num [ex1SlackPressure, ex2SlackPressure],
    by norm_num [ex2SlackPressure, ex5SlackPressure],
    fun k ↦ ⟨ex1Controls.one_le_muUnder k, ex3Controls.one_le_muUnder k,
      ex5Controls.one_le_muUnder k⟩,
    ⟨by dsimp only [ex1SlackConc]; linarith, by dsimp only [ex1SlackConc]; linarith⟩,
    ⟨by dsimp only [ex1InjConc]; linarith, by dsimp only [ex1InjConc]; linarith⟩,
    by dsimp only [ex1InjFlow]; norm_num, fun j ↦ ?_, fun j ↦ ?_,
    by dsimp only [ex3InjFlow]; linarith, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases j <;> dsimp only [ex1Withdraw] <;> first | (simp; done) | (simp; linarith)
  · fin_cases j <;> dsimp only [ex1Withdraw] <;> simp; norm_num
  · fin_cases j <;> dsimp only [ex3Withdraw] <;> first | (simp; done) | (simp; linarith)
  · fin_cases j <;> dsimp only [ex3Withdraw] <;> simp; norm_num
  · fin_cases j <;> dsimp only [ex5Withdraw] <;> first | (simp; done) | (simp; linarith)

/-- Example 5 lower-bound theorem: for any positive-methane, zero-hydrogen solution
(`0 < ρ₁⁽¹⁾`, `ρ₁⁽²⁾ ≡ 0`) and any nonnegative-density solution (`0 ≤ ρ₂⁽¹⁾`, `0 ≤ ρ₂⁽²⁾`,
`0 < ρ₂⁽¹⁾ + ρ₂⁽²⁾`), both $\eta^{(2)}$ and $\nu^{(2)}$ satisfy $0 = \eta_1^{(2)} \le
\eta_2^{(2)}$ and $0 = \nu_1^{(2)} \le \nu_2^{(2)}$ at all times and nodes. -/
theorem ex5_no_strict_concentration_crossing {ι : Type*} (w : GasMixtureWaveSpeeds)
    (ρ₁₁ ρ₂₁ ρ₂₂ : ℝ → ι → ℝ) (h₁₁ : ∀ t j, 0 < ρ₁₁ t j)
    (h₂₁ : ∀ t j, 0 ≤ ρ₂₁ t j) (h₂₂ : ∀ t j, 0 ≤ ρ₂₂ t j)
    (h₂sum : ∀ t j, 0 < ρ₂₁ t j + ρ₂₂ t j) :
    ∀ t j,
      massFraction (ρ₁₁ t j) 0 1 = 0 ∧
      massFraction (ρ₁₁ t j) 0 1 ≤ massFraction (ρ₂₁ t j) (ρ₂₂ t j) 1 ∧
      ¬ (massFraction (ρ₁₁ t j) 0 1 > massFraction (ρ₂₁ t j) (ρ₂₂ t j) 1) ∧
      volumetricConcentration w.sigma1 w.sigma2 (ρ₁₁ t j) 0 1 = 0 ∧
      volumetricConcentration w.sigma1 w.sigma2 (ρ₁₁ t j) 0 1 ≤
        volumetricConcentration w.sigma1 w.sigma2 (ρ₂₁ t j) (ρ₂₂ t j) 1 ∧
      ¬ (volumetricConcentration w.sigma1 w.sigma2 (ρ₁₁ t j) 0 1 >
          volumetricConcentration w.sigma1 w.sigma2 (ρ₂₁ t j) (ρ₂₂ t j) 1) := by
  intro t j
  have hpos₁ : 0 < ρ₁₁ t j + 0 := by simpa using h₁₁ t j
  have hm1 : massFraction (ρ₁₁ t j) 0 1 = 0 := by simp [massFraction_one]
  have hm2 : 0 ≤ massFraction (ρ₂₁ t j) (ρ₂₂ t j) 1 := massFraction_nonneg (h₂₁ t j) (h₂₂ t j) 1
  have hp1_pos := daltonPressure_pos w.sigma1_pos w.sigma2_pos (h₁₁ t j).le le_rfl hpos₁
  have hv1 : volumetricConcentration w.sigma1 w.sigma2 (ρ₁₁ t j) 0 1 = 0 := by
    simp [volumetricConcentration_one]
  have hp2_pos := daltonPressure_pos w.sigma1_pos w.sigma2_pos (h₂₁ t j) (h₂₂ t j) (h₂sum t j)
  rw [daltonPressure_def] at hp2_pos
  have hv2 : 0 ≤ volumetricConcentration w.sigma1 w.sigma2 (ρ₂₁ t j) (ρ₂₂ t j) 1 := by
    rw [volumetricConcentration_one]
    exact div_nonneg (mul_nonneg (sq_nonneg _) (h₂₂ t j)) hp2_pos.le
  refine ⟨hm1, ?_, ?_, hv1, ?_, ?_⟩ <;> [rw [hm1]; rw [hm1, not_lt]; rw [hv1]; rw [hv1, not_lt]]
  exacts [hm2, hm2, hv2, hv2]

end NetworkCaseStudy

end Papers.arxiv_2303_17692
