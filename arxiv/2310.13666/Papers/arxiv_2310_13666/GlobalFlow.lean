module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Anna C Nelson, Melissa M Rolls,
Maria-Veronica Ciocanel, and Scott A McKinley, "Minimal Mechanisms of Microtubule Length
Regulation in Living Cells", arXiv:2310.13666 (v3), https://arxiv.org/abs/2310.13666v3.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2310_13666.DeterministicModel
public import PaperLib.Analysis.ODE.CompactExit

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.PeanoDissipative

/-!
# Forward Invariance and Global ODE Well-Posedness

Formalizes the boundary inward-pointing dynamics, compact forward-invariant trapping boxes, and
global forward ordinary differential equation existence and uniqueness for the nondimensional
microtubule length-regulation system from Section 3.2 of Anna C Nelson, Melissa M Rolls,
Maria-Veronica Ciocanel, and Scott A McKinley, *"Minimal Mechanisms of Microtubule Length
Regulation in Living Cells"* (`arXiv:2310.13666v3`, Proposition `prop:ode-well-posed`,
lines 532–540), verified under standard Lean axioms.

## Main declarations

- Boundary inward-pointing sign and non-equilibrium lemmas on `odeDomainClosure p`:
  - `Papers.arxiv_2310_13666.nondimVectorField_one_of_zero`,
    `Papers.arxiv_2310_13666.nondimVectorField_one_pos_of_zero`,
    `Papers.arxiv_2310_13666.nondimVectorField_two_of_zero`,
    `Papers.arxiv_2310_13666.nondimVectorField_two_pos_of_zero`: positive rescue inflow on the
    `g^+ = 0` and `g^- = 0` boundary faces.
  - `Papers.arxiv_2310_13666.nondimVectorField_one_neg_of_one`,
    `Papers.arxiv_2310_13666.nondimVectorField_one_lt_zero_of_one`,
    `Papers.arxiv_2310_13666.nondimVectorField_two_neg_of_one`,
    `Papers.arxiv_2310_13666.nondimVectorField_two_lt_zero_of_one`: negative catastrophe inflow
    on the `g^+ = 1` and `g^- = 1` boundary faces via the positive rate floor `ndLamMin`.
  - `Papers.arxiv_2310_13666.nondimVectorField_zero_pos_of_zero`,
    `Papers.arxiv_2310_13666.nondimVectorField_zero_neg_of_top`,
    `Papers.arxiv_2310_13666.nondimVectorField_origin`,
    `Papers.arxiv_2310_13666.nondimVectorField_top_corner_zero`: length-coordinate signs on the
    `ℓ = 0` and `ℓ = Tnd / N` faces and corner behavior at `(0, 0, 0)` and `(Tnd / N, 1, 1)`.
  - `Papers.arxiv_2310_13666.frontier_odeDomain_eq`,
    `Papers.arxiv_2310_13666.not_fixedPoint_boundary`: absence of fixed points anywhere on the
    boundary `odeDomainClosure p \ odeDomain p`.
- Compact forward-invariant trapping boxes inside `odeDomain p`:
  - `Papers.arxiv_2310_13666.compactBox`,
    `Papers.arxiv_2310_13666.isClosed_compactBox`,
    `Papers.arxiv_2310_13666.isCompact_compactBox`,
    `Papers.arxiv_2310_13666.convex_compactBox`,
    `Papers.arxiv_2310_13666.compactBox_subset_odeDomain`: closed compact coordinate boxes
    strictly contained in `odeDomain p`.
  - `Papers.arxiv_2310_13666.exists_trapping_compactBox`: every initial state `x₀ ∈ odeDomain p`
    lies inside a compact forward-invariant box `K ⊆ odeDomain p` trapping all local forward
    trajectories starting anywhere in `K`.
- Global forward ODE existence and uniqueness:
  - `Papers.arxiv_2310_13666.exists_globalForwardODESol_peano`: Cauchy–Peano global forward ODE
    existence on `[0, ∞)` inside `odeDomain p` for all admissible `(φ, ψ)` without assuming local
    Lipschitzness of `φ`.
  - `Papers.arxiv_2310_13666.existsUnique_globalForwardODESol_nondim`,
    `Papers.arxiv_2310_13666.existsUnique_globalForwardODESol_linear`: global forward ODE
    existence and uniqueness on `[0, ∞)` inside `odeDomain p` when `LocallyLipschitzOn (Ioi 0) φ`
    (in particular for `φ = linearCatastropheShape` and `ψ = weibullActiveMT p.alpha`).

## Source correspondence

- `prop:ode-well-posed` (`arXiv:2310.13666v3`, Section 3.2, lines 532–540): boundary inward-pointing
  flow analysis, forward invariance of the phase-space parallelepiped, and global forward existence
  and uniqueness of solutions to Eq. `(12)`.

## Formalization Notes

In the proof of Proposition 3.3 (`arXiv:2310.13666v3`, line 539), the authors assert that all
functions in the nondimensional ODE system have bounded derivatives on the domain and are therefore
Lipschitz continuous. As witnessed by `exists_isCatastropheShape_not_locallyLipschitzOn` in
`DeterministicModel`, the qualitative admissibility hypothesis `IsCatastropheShape φ` permits
monotone continuous shapes with vertical tangents (such as a square-root cusp) for which
`nondimVectorField p φ ψ` fails local Lipschitz continuity on `odeDomain p`. We establish
unconditionally via Cauchy–Peano continuation and compact box trapping
(`exists_globalForwardODESol_peano`) that global forward solutions exist on `[0, ∞)` inside
`odeDomain p` for *all* admissible `(φ, ψ)`, and via the Compact-Exit Theorem
(`existsUnique_globalForwardODESol_nondim`) that global forward solutions exist and are unique
whenever `LocallyLipschitzOn (Ioi 0) φ` holds, including the canonical linear model
`φ = linearCatastropheShape` (`existsUnique_globalForwardODESol_linear`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_13666

open Filter Function Metric Set
open scoped NNReal Topology

/-! ### Boundary inward-pointing sign lemmas and absence of boundary fixed points -/

/-- On the boundary face `g^+ = 0` (`x 1 = 0`), the plus-end growth-fraction velocity equals `1`. -/
theorem nondimVectorField_one_of_zero {p : NondimParams} {φ ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : x 1 = 0) :
    nondimVectorField p φ ψ x 1 = 1 := by
  simp [nondimVectorField_apply_one, hx1]

/-- On the boundary face `g^+ = 0` (`x 1 = 0`), the plus-end growth-fraction velocity is strictly
positive. -/
theorem nondimVectorField_one_pos_of_zero {p : NondimParams} {φ ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : x 1 = 0) :
    0 < nondimVectorField p φ ψ x 1 := by
  rw [nondimVectorField_one_of_zero hx1]
  exact zero_lt_one

/-- On the boundary face `g^- = 0` (`x 2 = 0`), the minus-end growth-fraction velocity equals
`1 / p.lamSg`. -/
theorem nondimVectorField_two_of_zero {p : NondimParams} {φ ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx2 : x 2 = 0) :
    nondimVectorField p φ ψ x 2 = 1 / p.lamSg := by
  simp [nondimVectorField_apply_two, hx2]

/-- For valid nondimensional parameters, on the boundary face `g^- = 0` (`x 2 = 0`), the minus-end
growth-fraction velocity is strictly positive. -/
theorem nondimVectorField_two_pos_of_zero {p : NondimParams} (hp : p.IsValid) {φ ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx2 : x 2 = 0) :
    0 < nondimVectorField p φ ψ x 2 := by
  rw [nondimVectorField_two_of_zero hx2]
  exact one_div_pos.mpr hp.lamSg_pos

/-- On the boundary face `g^+ = 1` (`x 1 = 1`), the plus-end growth-fraction velocity is bounded
above by `-p.ndLamMin`. -/
theorem nondimVectorField_one_neg_of_one {p : NondimParams} {φ ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : x 1 = 1) :
    nondimVectorField p φ ψ x 1 ≤ -p.ndLamMin := by
  rw [nondimVectorField_apply_one, hx1, sub_self, one_mul, zero_sub, neg_le_neg_iff]
  exact le_max_left _ _

/-- For valid nondimensional parameters, on the boundary face `g^+ = 1` (`x 1 = 1`), the plus-end
growth-fraction velocity is strictly negative. -/
theorem nondimVectorField_one_lt_zero_of_one {p : NondimParams} (hp : p.IsValid) {φ ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : x 1 = 1) :
    nondimVectorField p φ ψ x 1 < 0 :=
  (nondimVectorField_one_neg_of_one hx1).trans_lt (neg_lt_zero.mpr hp.ndLamMin_pos)

/-- For valid nondimensional parameters, on the boundary face `g^- = 1` (`x 2 = 1`), the minus-end
growth-fraction velocity is bounded above by `-p.ndLamMin / p.lamSg`. -/
theorem nondimVectorField_two_neg_of_one {p : NondimParams} (hp : p.IsValid) {φ ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx2 : x 2 = 1) :
    nondimVectorField p φ ψ x 2 ≤ -p.ndLamMin / p.lamSg := by
  have hsg := hp.lamSg_pos
  rw [nondimVectorField_apply_two, hx2, sub_self, one_mul, zero_sub, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (neg_le_neg (le_max_left _ _)) hsg.le

/-- For valid nondimensional parameters, on the boundary face `g^- = 1` (`x 2 = 1`), the minus-end
growth-fraction velocity is strictly negative. -/
theorem nondimVectorField_two_lt_zero_of_one {p : NondimParams} (hp : p.IsValid) {φ ψ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hx2 : x 2 = 1) :
    nondimVectorField p φ ψ x 2 < 0 := by
  refine (nondimVectorField_two_neg_of_one hp hx2).trans_lt ?_
  rw [neg_div]
  exact neg_lt_zero.mpr (div_pos hp.ndLamMin_pos hp.lamSg_pos)

/-- On the lower length face `ℓ = 0` (`x 0 = 0`) of `odeDomainClosure p`, whenever at least one of
`g^+ = x 1` or `g^- = x 2` is strictly positive, the length velocity `ℓ'` is strictly positive. -/
theorem nondimVectorField_zero_pos_of_zero {p : NondimParams} (hp : p.IsValid) {φ ψ : ℝ → ℝ}
    (hψ : IsActiveMTProp ψ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ odeDomainClosure p)
    (hx0 : x 0 = 0) (hg : 0 < x 1 ∨ 0 < x 2) :
    0 < nondimVectorField p φ ψ x 0 := by
  rcases mem_odeDomainClosure_iff.mp hx with ⟨_, ⟨hx1_lo, _⟩, ⟨hx2_lo, _⟩⟩
  have hvg := hp.vg_pos
  have hg_sum : 0 < x 1 + x 2 / p.vg := by
    rcases hg with h1 | h2
    · exact add_pos_of_pos_of_nonneg h1 (div_nonneg hx2_lo hvg.le)
    · exact add_pos_of_nonneg_of_pos hx1_lo (div_pos h2 hvg)
  have hmm : 0 < p.Tnd / (p.fHalf + p.Tnd) :=
    div_pos hp.Tnd_pos (add_pos hp.fHalf_pos hp.Tnd_pos)
  simp only [nondimVectorField_apply_zero, hx0, mul_zero, sub_zero, zero_div, hψ.eval_zero]
  exact mul_pos hp.deltaSPlus_pos (mul_pos (mul_pos hp.vPlus_pos hg_sum) hmm)

/-- On the upper length face `ℓ = p.Tnd / p.N` (`x 0 = p.Tnd / p.N`) of `odeDomainClosure p`,
whenever at least one of `g^+ = x 1` or `g^- = x 2` is strictly less than `1`, the length velocity
`ℓ'` is strictly negative. -/
theorem nondimVectorField_zero_neg_of_top {p : NondimParams} (hp : p.IsValid) {φ ψ : ℝ → ℝ}
    (hψ : IsActiveMTProp ψ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ odeDomainClosure p)
    (hx0 : x 0 = p.Tnd / p.N) (hg : x 1 < 1 ∨ x 2 < 1) :
    nondimVectorField p φ ψ x 0 < 0 := by
  rcases mem_odeDomainClosure_iff.mp hx with ⟨_, ⟨_, hx1_hi⟩, ⟨_, hx2_hi⟩⟩
  have hvs := hp.vs_pos
  have hs_sum : 0 < (1 - x 1) + (1 / p.vs) * (1 - x 2) := by
    rcases hg with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h1)
        (mul_nonneg (one_div_nonneg.mpr hvs.le) (sub_nonneg.mpr hx2_hi))
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx1_hi)
        (mul_pos (one_div_pos.mpr hvs) (sub_pos.mpr h2))
  have hψ_pos : 0 < ψ ((p.Tnd / p.N) / p.ellCrit) :=
    hψ.pos (div_pos hp.Tnd_div_N_pos hp.ellCrit_pos)
  rw [nondimVectorField_apply_zero, hx0, mul_div_cancel₀ _ hp.N_cast_pos.ne', sub_self, zero_div,
    mul_zero, zero_sub]
  exact mul_neg_of_pos_of_neg hp.deltaSPlus_pos (neg_lt_zero.mpr (mul_pos hs_sum hψ_pos))

/-- At the origin corner `(0, 0, 0)`, the length velocity vanishes while the growth-fraction
velocities equal `1` and `1 / p.lamSg` respectively, pushing trajectories off the corner. -/
theorem nondimVectorField_origin (p : NondimParams) (φ : ℝ → ℝ) {ψ : ℝ → ℝ}
    (hψ : IsActiveMTProp ψ) :
    nondimVectorField p φ ψ (stateVec 0 0 0) = stateVec 0 1 (1 / p.lamSg) := by
  rw [nondimVectorField_def, stateVec_inj]
  simp [hψ.eval_zero]

/-- At the upper corner `(p.Tnd / p.N, 1, 1)`, the length velocity vanishes while both
growth-fraction velocities are strictly negative for valid parameters. -/
theorem nondimVectorField_top_corner_zero {p : NondimParams} (hp : p.IsValid) (φ ψ : ℝ → ℝ) :
    nondimVectorField p φ ψ (stateVec (p.Tnd / p.N) 1 1) 0 = 0 := by
  simp [nondimVectorField_apply_zero, mul_div_cancel₀ _ hp.N_cast_pos.ne']

/-- For valid nondimensional parameters, the topological frontier of `odeDomain p` coincides with
`odeDomainClosure p \ odeDomain p`. -/
theorem frontier_odeDomain_eq {p : NondimParams} (hp : p.IsValid) :
    frontier (odeDomain p) = odeDomainClosure p \ odeDomain p := by
  rw [(isOpen_odeDomain p).frontier_eq, closure_odeDomain_eq hp]

/-- No boundary point of `odeDomainClosure p \ odeDomain p` (including faces, edges, and corners)
is a fixed point of `nondimVectorField p φ ψ`. -/
theorem not_fixedPoint_boundary {p : NondimParams} (hp : p.IsValid) (φ : ℝ → ℝ) {ψ : ℝ → ℝ}
    (hψ : IsActiveMTProp ψ) :
    ∀ x ∈ odeDomainClosure p \ odeDomain p, nondimVectorField p φ ψ x ≠ 0 := by
  rintro x ⟨hx_cl, hx_not_dom⟩ hzero
  have hv0 : nondimVectorField p φ ψ x 0 = 0 := by simpa using congrArg (· 0) hzero
  have hv1 : nondimVectorField p φ ψ x 1 = 0 := by simpa using congrArg (· 1) hzero
  have hv2 : nondimVectorField p φ ψ x 2 = 0 := by simpa using congrArg (· 2) hzero
  rcases mem_odeDomainClosure_iff.mp hx_cl with ⟨⟨h0_lo, h0_hi⟩, ⟨h1_lo, h1_hi⟩, ⟨h2_lo, h2_hi⟩⟩
  have hx1_pos : 0 < x 1 := lt_of_le_of_ne h1_lo fun h ↦
    (nondimVectorField_one_pos_of_zero (p := p) (φ := φ) (ψ := ψ) h.symm).ne' hv1
  have hx1_lt : x 1 < 1 := lt_of_le_of_ne h1_hi fun h ↦
    (nondimVectorField_one_lt_zero_of_one hp (φ := φ) (ψ := ψ) h).ne hv1
  have hx2_pos : 0 < x 2 := lt_of_le_of_ne h2_lo fun h ↦
    (nondimVectorField_two_pos_of_zero hp (φ := φ) (ψ := ψ) h.symm).ne' hv2
  have hx2_lt : x 2 < 1 := lt_of_le_of_ne h2_hi fun h ↦
    (nondimVectorField_two_lt_zero_of_one hp (φ := φ) (ψ := ψ) h).ne hv2
  have hx0_not : x 0 ∉ Ioo 0 (p.Tnd / p.N) := fun hx0_in ↦
    hx_not_dom (mem_odeDomain_iff.mpr ⟨hx0_in, ⟨hx1_pos, hx1_lt⟩, ⟨hx2_pos, hx2_lt⟩⟩)
  rcases eq_or_lt_of_le h0_lo with hx0_eq | hx0_pos
  · exact (nondimVectorField_zero_pos_of_zero hp hψ hx_cl hx0_eq.symm (Or.inl hx1_pos)).ne' hv0
  · rcases eq_or_lt_of_le h0_hi with hx0_top | hx0_lt
    · exact (nondimVectorField_zero_neg_of_top hp hψ hx_cl hx0_top (Or.inl hx1_lt)).ne hv0
    · exact hx0_not ⟨hx0_pos, hx0_lt⟩

/-! ### Compact coordinate boxes and forward-invariant trapping inside `odeDomain p` -/

/-- Closed coordinate box `[aℓ, bℓ] × [ag, bg] × [ag, bg]` in `EuclideanSpace ℝ (Fin 3)`. -/
def compactBox (aℓ bℓ ag bg : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc aℓ bℓ ∧ x 1 ∈ Icc ag bg ∧ x 2 ∈ Icc ag bg}

/-- Definitional unfolding of `compactBox`. -/
theorem compactBox_def (aℓ bℓ ag bg : ℝ) :
    compactBox aℓ bℓ ag bg = {x | x 0 ∈ Icc aℓ bℓ ∧ x 1 ∈ Icc ag bg ∧ x 2 ∈ Icc ag bg} := by
  rfl

/-- Membership characterization for `compactBox`. -/
@[simp, grind =]
theorem mem_compactBox_iff {aℓ bℓ ag bg : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ compactBox aℓ bℓ ag bg ↔ x 0 ∈ Icc aℓ bℓ ∧ x 1 ∈ Icc ag bg ∧ x 2 ∈ Icc ag bg := by
  rfl

private def boxIntervals (aℓ bℓ ag bg : ℝ) : Fin 3 → Set ℝ
  | 0 => Icc aℓ bℓ
  | 1 => Icc ag bg
  | 2 => Icc ag bg

private lemma preimage_boxIntervals (aℓ bℓ ag bg : ℝ) :
    compactBox aℓ bℓ ag bg =
      (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)) ⁻¹' (Set.univ.pi (boxIntervals aℓ bℓ ag bg)) := by
  ext x
  simp [mem_compactBox_iff, Fin.forall_fin_succ]
  rfl

/-- Every coordinate box `compactBox aℓ bℓ ag bg` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_compactBox (aℓ bℓ ag bg : ℝ) : IsClosed (compactBox aℓ bℓ ag bg) := by
  rw [preimage_boxIntervals]
  exact (isClosed_set_pi fun i _ ↦ by fin_cases i <;> exact isClosed_Icc).preimage
    (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).continuous

/-- Every coordinate box `compactBox aℓ bℓ ag bg` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_compactBox (aℓ bℓ ag bg : ℝ) : IsCompact (compactBox aℓ bℓ ag bg) := by
  rw [preimage_boxIntervals, (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).isCompact_preimage]
  exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc

/-- Every coordinate box `compactBox aℓ bℓ ag bg` is convex. -/
theorem convex_compactBox (aℓ bℓ ag bg : ℝ) : Convex ℝ (compactBox aℓ bℓ ag bg) := by
  rw [show compactBox aℓ bℓ ag bg =
      ((EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 3)) ⁻¹' Icc aℓ bℓ) ∩
      (((EuclideanSpace.projₗ (𝕜 := ℝ) (1 : Fin 3)) ⁻¹' Icc ag bg) ∩
      ((EuclideanSpace.projₗ (𝕜 := ℝ) (2 : Fin 3)) ⁻¹' Icc ag bg)) by
    ext x; simp [mem_compactBox_iff, and_assoc]]
  exact ((convex_Icc aℓ bℓ).linear_preimage _).inter
    (((convex_Icc ag bg).linear_preimage _).inter ((convex_Icc ag bg).linear_preimage _))

/-- When `0 < aℓ`, `bℓ < p.Tnd / p.N`, `0 < ag`, and `bg < 1`, the compact box
`compactBox aℓ bℓ ag bg` lies strictly inside `odeDomain p`. -/
theorem compactBox_subset_odeDomain {p : NondimParams} {aℓ bℓ ag bg : ℝ}
    (haℓ : 0 < aℓ) (hbℓ : bℓ < p.Tnd / p.N) (hag : 0 < ag) (hbg : bg < 1) :
    compactBox aℓ bℓ ag bg ⊆ odeDomain p := fun _ hx ↦
  mem_odeDomain_iff.mpr ⟨⟨haℓ.trans_le hx.1.1, hx.1.2.trans_lt hbℓ⟩,
    ⟨hag.trans_le hx.2.1.1, hx.2.1.2.trans_lt hbg⟩,
    ⟨hag.trans_le hx.2.2.1, hx.2.2.2.trans_lt hbg⟩⟩

private lemma closedBall_subset_compactBox {aℓ bℓ ag bg aℓ' bℓ' ag' bg' r : ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ compactBox aℓ bℓ ag bg)
    (hr_aℓ : r ≤ aℓ - aℓ') (hr_bℓ : r ≤ bℓ' - bℓ) (hr_ag : r ≤ ag - ag') (hr_bg : r ≤ bg' - bg) :
    closedBall z r ⊆ compactBox aℓ' bℓ' ag' bg' := by
  intro y hy
  have hdist : ∀ i : Fin 3, |y i - z i| ≤ r := fun i ↦ by
    have hi := PiLp.dist_apply_le y z i
    rw [Real.dist_eq] at hi
    exact hi.trans (mem_closedBall.mp hy)
  have h0 := abs_sub_le_iff.mp (hdist 0)
  have h1 := abs_sub_le_iff.mp (hdist 1)
  have h2 := abs_sub_le_iff.mp (hdist 2)
  rcases mem_compactBox_iff.mp hz with ⟨⟨hz0_lo, hz0_hi⟩, ⟨hz1_lo, hz1_hi⟩, ⟨hz2_lo, hz2_hi⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma le_Icc_of_hasDerivWithinAt_nonpos_of_gt {y y' : ℝ → ℝ} {T B : ℝ}
    (hT : 0 ≤ T) (hy : ContinuousOn y (Icc 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hy0 : y 0 ≤ B) (hdec : ∀ s ∈ Ico 0 T, B < y s → y' s ≤ 0) :
    ∀ t ∈ Icc 0 T, y t ≤ B := by
  have hIco : ∀ s ∈ Ico 0 T, y s ≤ B :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt (hy.mono Ico_subset_Icc_self) hyd hy0 hdec
  intro t ht
  rcases lt_or_eq_of_le ht.2 with hlt | htT
  · exact hIco t ⟨ht.1, hlt⟩
  · subst htT
    rcases eq_or_lt_of_le hT with h0 | hT_pos
    · rw [← h0]; exact hy0
    · have htend : Tendsto y (𝓝[<] t) (𝓝 (y t)) :=
        (hy t ⟨hT, le_rfl⟩).mono_left
          (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hT_pos) Ioo_subset_Icc_self))
      exact le_of_tendsto htend
        (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ hIco s (Ioo_subset_Ico_self hs))

private lemma ge_Icc_of_hasDerivWithinAt_nonneg_of_lt {y y' : ℝ → ℝ} {T A : ℝ}
    (hT : 0 ≤ T) (hy : ContinuousOn y (Icc 0 T))
    (hyd : ∀ s ∈ Ico 0 T, HasDerivWithinAt y (y' s) (Ici s) s)
    (hy0 : A ≤ y 0) (hinc : ∀ s ∈ Ico 0 T, y s < A → 0 ≤ y' s) :
    ∀ t ∈ Icc 0 T, A ≤ y t := fun t ht ↦ by
  have h := le_Icc_of_hasDerivWithinAt_nonpos_of_gt (y := fun τ ↦ -y τ) (y' := fun τ ↦ -y' τ)
    (B := -A) hT (continuous_neg.comp_continuousOn hy) (fun s hs ↦ (hyd s hs).neg)
    (neg_le_neg hy0) (fun s hs hgt ↦ neg_nonpos.mpr (hinc s hs (neg_lt_neg_iff.mp hgt))) t ht
  exact neg_le_neg_iff.mp h

private lemma hasDerivWithinAt_coord_Ici {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} {T s : ℝ} (hs : s ∈ Ico 0 T)
    (hd : HasDerivWithinAt x v (Icc 0 T) s) (i : Fin 3) :
    HasDerivWithinAt (fun τ ↦ x τ i) (v i) (Ici s) s := by
  have hnhds : Icc s T ∈ 𝓝[Ici s] s :=
    mem_of_superset (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2)) fun _ hr ↦ ⟨hr.1, hr.2.le⟩
  have hd_Ici : HasDerivWithinAt x v (Ici s) s :=
    (hd.mono (Icc_subset_Icc_left hs.1)).mono_of_mem_nhdsWithin hnhds
  simpa only [Function.comp_def, ContinuousLinearMap.coe_coe, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt s hd_Ici

/-- **Compact forward-invariant trapping box**: for valid nondimensional parameters `p`, any
admissible catastrophe shape `φ` and active microtubule proportion `ψ`, and any initial state
`x₀ ∈ odeDomain p`, there exists a compact coordinate box `K = compactBox aℓ bℓ ag bg` with
`0 < aℓ`, `bℓ < p.Tnd / p.N`, `0 < ag`, `bg < 1`, `x₀ ∈ K`, and `K ⊆ odeDomain p` such that every
local forward trajectory in `odeDomain p` starting anywhere in `K` remains in `K` on `[0, T]`. -/
theorem exists_trapping_compactBox {p : NondimParams} (hp : p.IsValid)
    {φ ψ : ℝ → ℝ} (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ odeDomain p) :
    ∃ aℓ bℓ ag bg : ℝ,
      0 < aℓ ∧ bℓ < p.Tnd / p.N ∧ 0 < ag ∧ bg < 1 ∧
      x₀ ∈ compactBox aℓ bℓ ag bg ∧
      compactBox aℓ bℓ ag bg ⊆ odeDomain p ∧
      ∀ T ≥ 0, ∀ z ∈ compactBox aℓ bℓ ag bg, ∀ x : ℝ → EuclideanSpace ℝ (Fin 3),
        x 0 = z →
        (∀ t ∈ Icc 0 T, x t ∈ odeDomain p) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt x (nondimVectorField p φ ψ (x t)) (Icc 0 T) t) →
        ∀ t ∈ Icc 0 T, x t ∈ compactBox aℓ bℓ ag bg := by
  rcases mem_odeDomain_iff.mp hx₀ with ⟨⟨hx₀0_lo, hx₀0_hi⟩, ⟨hx₀1_lo, hx₀1_hi⟩, ⟨hx₀2_lo, hx₀2_hi⟩⟩
  have hTndN_pos : 0 < p.Tnd / p.N := hp.Tnd_div_N_pos
  have hell0_pos : 0 < p.ell0 := hp.ell0_pos
  have hnd_pos : 0 < p.ndLamMin := hp.ndLamMin_pos
  let Mφ : ℝ := max 0 (φ ((p.Tnd / p.N) / p.ell0))
  let RPlus : ℝ := max p.ndLamMin ((1 + p.etaPlus * Mφ) * p.lamPlus)
  let RMinus : ℝ := max p.ndLamMin ((1 + p.etaMinus * Mφ) * p.lamMinus)
  let R : ℝ := max RPlus RMinus
  have hR_pos : 0 < R := hnd_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hcat_le : ∀ {η lam : ℝ}, 0 ≤ η → 0 < lam → ∀ ℓ ∈ Icc 0 (p.Tnd / p.N),
      max p.ndLamMin ((1 + η * φ (ℓ / p.ell0)) * lam) ≤ max p.ndLamMin ((1 + η * Mφ) * lam) :=
    fun {η lam} hη hlam ℓ hℓ ↦ by
      have hφ_le : φ (ℓ / p.ell0) ≤ Mφ :=
        (hφ.monotoneOn (div_nonneg hℓ.1 hell0_pos.le) (div_nonneg hTndN_pos.le hell0_pos.le)
          (div_le_div_of_nonneg_right hℓ.2 hell0_pos.le)).trans (le_max_right _ _)
      have h1 : 1 + η * φ (ℓ / p.ell0) ≤ 1 + η * Mφ := by
        linarith [mul_le_mul_of_nonneg_left hφ_le hη]
      exact max_le (le_max_left _ _)
        ((mul_le_mul_of_nonneg_right h1 hlam.le).trans (le_max_right _ _))
  let ag : ℝ := min (min (x₀ 1) (x₀ 2)) (1 / (2 * (1 + R)))
  have hag_pos : 0 < ag := lt_min (lt_min hx₀1_lo hx₀2_lo) (by positivity)
  have hag_le_R : ag * (1 + R) ≤ 1 / 2 := by
    have h1R : 0 < 1 + R := by linarith
    calc ag * (1 + R)
        ≤ (1 / (2 * (1 + R))) * (1 + R) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) h1R.le
      _ = 1 / 2 := by field_simp [h1R.ne']
  let ghi : ℝ := (1 + 1 / (1 + p.ndLamMin)) / 2
  have hghi_lt_one : ghi < 1 := by
    have h1 : 1 / (1 + p.ndLamMin) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    dsimp [ghi]; linarith
  have hghi_prod : 1 < ghi * (1 + p.ndLamMin) := by
    have h1nd : (1 + p.ndLamMin : ℝ) ≠ 0 := by linarith
    have heq : ghi * (1 + p.ndLamMin) = 1 + p.ndLamMin / 2 := by
      dsimp [ghi]; field_simp [h1nd]; ring
    linarith
  let bg : ℝ := max (max (x₀ 1) (x₀ 2)) ghi
  have hbg_lt_one : bg < 1 := max_lt (max_lt hx₀1_hi hx₀2_hi) hghi_lt_one
  let Glow : ℝ := p.vPlus * ag * ((p.Tnd / 2) / (p.fHalf + p.Tnd))
  have hGlow_pos : 0 < Glow :=
    mul_pos (mul_pos hp.vPlus_pos hag_pos)
      (div_pos (half_pos hp.Tnd_pos) (add_pos hp.fHalf_pos hp.Tnd_pos))
  let Sup : ℝ := 1 + 1 / p.vs
  have hSup_pos : 0 < Sup := by have := hp.vs_pos; positivity
  obtain ⟨δψ, hδψ_pos, hδψ⟩ := Metric.continuousWithinAt_iff.mp (hψ.continuousOn 0 le_rfl)
    (Glow / (2 * Sup)) (by positivity)
  let Lmid : ℝ := p.Tnd / (2 * p.N)
  have hLmid_pos : 0 < Lmid := div_pos hp.Tnd_pos (mul_pos two_pos hp.N_cast_pos)
  let aℓ : ℝ := min (x₀ 0) (min Lmid (p.ellCrit * (δψ / 2)))
  have haℓ_pos : 0 < aℓ :=
    lt_min hx₀0_lo (lt_min hLmid_pos (mul_pos hp.ellCrit_pos (half_pos hδψ_pos)))
  let Dlow : ℝ := (1 - bg) * ψ (Lmid / p.ellCrit)
  have hDlow_pos : 0 < Dlow :=
    mul_pos (sub_pos.mpr hbg_lt_one) (hψ.pos (div_pos hLmid_pos hp.ellCrit_pos))
  let Pup : ℝ := p.vPlus * (1 + 1 / p.vg)
  have hPup_pos : 0 < Pup := mul_pos hp.vPlus_pos (by have := hp.vg_pos; positivity)
  let εℓ : ℝ := min Lmid ((Dlow * p.fHalf) / (2 * Pup * p.N))
  have hεℓ_pos : 0 < εℓ :=
    lt_min hLmid_pos (div_pos (mul_pos hDlow_pos hp.fHalf_pos)
      (mul_pos (mul_pos two_pos hPup_pos) hp.N_cast_pos))
  let bℓ : ℝ := max (x₀ 0) (p.Tnd / p.N - εℓ / 2)
  have hbℓ_lt : bℓ < p.Tnd / p.N := max_lt hx₀0_hi (by linarith [half_pos hεℓ_pos])
  have hx₀_mem : x₀ ∈ compactBox aℓ bℓ ag bg :=
    ⟨⟨min_le_left _ _, le_max_left _ _⟩,
      ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩,
      ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩⟩
  refine ⟨aℓ, bℓ, ag, bg, haℓ_pos, hbℓ_lt, hag_pos, hbg_lt_one, hx₀_mem,
    compactBox_subset_odeDomain haℓ_pos hbℓ_lt hag_pos hbg_lt_one, ?_⟩
  intro T hT z hz x hx0 hx_dom hx_deriv
  have hx_cont : ContinuousOn x (Icc 0 T) := fun s hs ↦ (hx_deriv s hs).continuousWithinAt
  have hcoord_cont : ∀ i : Fin 3, ContinuousOn (fun τ ↦ x τ i) (Icc 0 T) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn hx_cont
  have hcoord_deriv : ∀ (i : Fin 3), ∀ s ∈ Ico 0 T,
      HasDerivWithinAt (fun τ ↦ x τ i) (nondimVectorField p φ ψ (x s) i) (Ici s) s :=
    fun i s hs ↦ hasDerivWithinAt_coord_Ici hs (hx_deriv s (Ico_subset_Icc_self hs)) i
  rcases mem_compactBox_iff.mp hz with ⟨⟨hz0_lo, hz0_hi⟩, ⟨hz1_lo, hz1_hi⟩, ⟨hz2_lo, hz2_hi⟩⟩
  have hg1_hi : ∀ t ∈ Icc 0 T, x t 1 ≤ bg := by
    refine le_Icc_of_hasDerivWithinAt_nonpos_of_gt hT (hcoord_cont 1) (hcoord_deriv 1)
      (hx0.symm ▸ hz1_hi) fun s hs hgt ↦ ?_
    have hdom_s := mem_odeDomain_iff.mp (hx_dom s (Ico_subset_Icc_self hs))
    have hge_ghi : ghi ≤ x s 1 := (le_max_right _ _).trans hgt.le
    rw [nondimVectorField_apply_one]
    have hmin_le := mul_le_mul_of_nonneg_left (le_max_left p.ndLamMin
      ((1 + p.etaPlus * φ (x s 0 / p.ell0)) * p.lamPlus)) hdom_s.2.1.1.le
    have hghi_le : ghi * (1 + p.ndLamMin) ≤ x s 1 * (1 + p.ndLamMin) :=
      mul_le_mul_of_nonneg_right hge_ghi (by linarith)
    linarith
  have hg1_lo : ∀ t ∈ Icc 0 T, ag ≤ x t 1 := by
    refine ge_Icc_of_hasDerivWithinAt_nonneg_of_lt hT (hcoord_cont 1) (hcoord_deriv 1)
      (hx0.symm ▸ hz1_lo) fun s hs hlt ↦ ?_
    have hdom_s := mem_odeDomain_iff.mp (hx_dom s (Ico_subset_Icc_self hs))
    have hcat : max p.ndLamMin ((1 + p.etaPlus * φ (x s 0 / p.ell0)) * p.lamPlus) ≤ R :=
      (hcat_le hp.etaPlus_nonneg hp.lamPlus_pos (x s 0) (Ioo_subset_Icc_self hdom_s.1)).trans
        (le_max_left _ _)
    rw [nondimVectorField_apply_one]
    have hmul_le := mul_le_mul_of_nonneg_left hcat hdom_s.2.1.1.le
    have hprod_le : x s 1 * (1 + R) ≤ ag * (1 + R) :=
      mul_le_mul_of_nonneg_right hlt.le (by linarith)
    linarith
  have hg2_hi : ∀ t ∈ Icc 0 T, x t 2 ≤ bg := by
    refine le_Icc_of_hasDerivWithinAt_nonpos_of_gt hT (hcoord_cont 2) (hcoord_deriv 2)
      (hx0.symm ▸ hz2_hi) fun s hs hgt ↦ ?_
    have hdom_s := mem_odeDomain_iff.mp (hx_dom s (Ico_subset_Icc_self hs))
    have hge_ghi : ghi ≤ x s 2 := (le_max_right _ _).trans hgt.le
    rw [nondimVectorField_apply_two]
    have hmin_le := mul_le_mul_of_nonneg_left (le_max_left p.ndLamMin
      ((1 + p.etaMinus * φ (x s 0 / p.ell0)) * p.lamMinus)) hdom_s.2.2.1.le
    have hghi_le : ghi * (1 + p.ndLamMin) ≤ x s 2 * (1 + p.ndLamMin) :=
      mul_le_mul_of_nonneg_right hge_ghi (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hp.lamSg_pos.le) (by linarith)
  have hg2_lo : ∀ t ∈ Icc 0 T, ag ≤ x t 2 := by
    refine ge_Icc_of_hasDerivWithinAt_nonneg_of_lt hT (hcoord_cont 2) (hcoord_deriv 2)
      (hx0.symm ▸ hz2_lo) fun s hs hlt ↦ ?_
    have hdom_s := mem_odeDomain_iff.mp (hx_dom s (Ico_subset_Icc_self hs))
    have hcat : max p.ndLamMin ((1 + p.etaMinus * φ (x s 0 / p.ell0)) * p.lamMinus) ≤ R :=
      (hcat_le hp.etaMinus_nonneg hp.lamMinus_pos (x s 0) (Ioo_subset_Icc_self hdom_s.1)).trans
        (le_max_right _ _)
    rw [nondimVectorField_apply_two]
    have hmul_le := mul_le_mul_of_nonneg_left hcat hdom_s.2.2.1.le
    have hprod_le : x s 2 * (1 + R) ≤ ag * (1 + R) :=
      mul_le_mul_of_nonneg_right hlt.le (by linarith)
    exact mul_nonneg (one_div_nonneg.mpr hp.lamSg_pos.le) (by linarith)
  have hℓ_hi : ∀ t ∈ Icc 0 T, x t 0 ≤ bℓ := by
    refine le_Icc_of_hasDerivWithinAt_nonpos_of_gt hT (hcoord_cont 0) (hcoord_deriv 0)
      (hx0.symm ▸ hz0_hi) fun s hs hgt ↦ ?_
    have hs_Icc := Ico_subset_Icc_self hs
    have hdom_s := mem_odeDomain_iff.mp (hx_dom s hs_Icc)
    have hN_pos : (0 : ℝ) < p.N := hp.N_cast_pos
    have hrem_pos : 0 < p.Tnd - p.N * x s 0 := sub_pos.mpr ((lt_div_iff₀' hN_pos).mp hdom_s.1.2)
    have hge_bℓ : p.Tnd / p.N - εℓ ≤ x s 0 := by
      linarith [le_max_right (x₀ 0) (p.Tnd / p.N - εℓ / 2)]
    have hge_mid : Lmid ≤ x s 0 := by
      have hmid_eq : p.Tnd / p.N - Lmid = Lmid := by dsimp [Lmid]; field_simp [hN_pos.ne']; ring
      linarith [min_le_left Lmid ((Dlow * p.fHalf) / (2 * Pup * p.N))]
    have hrem_le : p.Tnd - p.N * x s 0 ≤ (Dlow * p.fHalf) / (2 * Pup) := by
      have hmul := mul_le_mul_of_nonneg_left hge_bℓ hN_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hN_pos.ne'] at hmul
      have hNε : (p.N : ℝ) * εℓ ≤ (Dlow * p.fHalf) / (2 * Pup) := by
        calc (p.N : ℝ) * εℓ ≤ p.N * ((Dlow * p.fHalf) / (2 * Pup * p.N)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hN_pos.le
          _ = (Dlow * p.fHalf) / (2 * Pup) := by field_simp [hPup_pos.ne', hN_pos.ne']
      linarith
    have hmm_le : (p.Tnd - p.N * x s 0) / (p.fHalf + p.Tnd - p.N * x s 0) ≤ Dlow / (2 * Pup) := by
      calc (p.Tnd - p.N * x s 0) / (p.fHalf + p.Tnd - p.N * x s 0)
          ≤ (p.Tnd - p.N * x s 0) / p.fHalf :=
            div_le_div_of_nonneg_left hrem_pos.le hp.fHalf_pos (by linarith)
        _ ≤ ((Dlow * p.fHalf) / (2 * Pup)) / p.fHalf :=
            div_le_div_of_nonneg_right hrem_le hp.fHalf_pos.le
        _ = Dlow / (2 * Pup) := by field_simp [hp.fHalf_pos.ne', hPup_pos.ne']
    have hvp_le : p.vPlus * (x s 1 + x s 2 / p.vg) ≤ Pup := by
      have h2 := div_le_div_of_nonneg_right hdom_s.2.2.2.le hp.vg_pos.le
      exact mul_le_mul_of_nonneg_left (by linarith [hdom_s.2.1.2]) hp.vPlus_pos.le
    have hgain_le : p.vPlus * (x s 1 + x s 2 / p.vg) *
        ((p.Tnd - p.N * x s 0) / (p.fHalf + p.Tnd - p.N * x s 0)) ≤ Dlow / 2 := by
      have hmm_nn := div_nonneg hrem_pos.le (by linarith [hp.fHalf_pos] :
        0 ≤ p.fHalf + p.Tnd - p.N * x s 0)
      calc p.vPlus * (x s 1 + x s 2 / p.vg) *
            ((p.Tnd - p.N * x s 0) / (p.fHalf + p.Tnd - p.N * x s 0))
          ≤ Pup * (Dlow / (2 * Pup)) := mul_le_mul hvp_le hmm_le hmm_nn hPup_pos.le
        _ = Dlow / 2 := by field_simp [hPup_pos.ne']
    have hψ_ge : ψ (Lmid / p.ellCrit) ≤ ψ (x s 0 / p.ellCrit) :=
      hψ.monotoneOn (div_nonneg hLmid_pos.le hp.ellCrit_pos.le)
        (div_nonneg hdom_s.1.1.le hp.ellCrit_pos.le)
        (div_le_div_of_nonneg_right hge_mid hp.ellCrit_pos.le)
    have hsh_ge : 1 - bg ≤ (1 - x s 1) + (1 / p.vs) * (1 - x s 2) := by
      linarith [hg1_hi s hs_Icc,
        mul_nonneg (one_div_nonneg.mpr hp.vs_pos.le) (sub_nonneg.mpr hdom_s.2.2.2.le)]
    have hloss_ge : Dlow ≤ ((1 - x s 1) + (1 / p.vs) * (1 - x s 2)) * ψ (x s 0 / p.ellCrit) :=
      mul_le_mul hsh_ge hψ_ge (hψ.pos (div_pos hLmid_pos hp.ellCrit_pos)).le
        ((sub_pos.mpr hbg_lt_one).le.trans hsh_ge)
    rw [nondimVectorField_apply_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hp.deltaSPlus_pos.le (by linarith)
  have hℓ_lo : ∀ t ∈ Icc 0 T, aℓ ≤ x t 0 := by
    refine ge_Icc_of_hasDerivWithinAt_nonneg_of_lt hT (hcoord_cont 0) (hcoord_deriv 0)
      (hx0.symm ▸ hz0_lo) fun s hs hlt ↦ ?_
    have hs_Icc := Ico_subset_Icc_self hs
    have hdom_s := mem_odeDomain_iff.mp (hx_dom s hs_Icc)
    have hxs0_pos : 0 < x s 0 := hdom_s.1.1
    have hN_pos : (0 : ℝ) < p.N := hp.N_cast_pos
    have hxs0_le_mid : x s 0 ≤ Lmid := hlt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hNx_le : (p.N : ℝ) * x s 0 ≤ p.Tnd / 2 := by
      calc (p.N : ℝ) * x s 0 ≤ p.N * Lmid := mul_le_mul_of_nonneg_left hxs0_le_mid hN_pos.le
        _ = p.Tnd / 2 := by dsimp [Lmid]; field_simp [hN_pos.ne']
    have hmm_ge : (p.Tnd / 2) / (p.fHalf + p.Tnd) ≤
        (p.Tnd - p.N * x s 0) / (p.fHalf + p.Tnd - p.N * x s 0) := by
      have hden_pos : 0 < p.fHalf + p.Tnd - p.N * x s 0 := by linarith [hp.fHalf_pos, hp.Tnd_pos]
      have hNx_nn : 0 ≤ (p.N : ℝ) * x s 0 := mul_nonneg hN_pos.le hxs0_pos.le
      calc (p.Tnd / 2) / (p.fHalf + p.Tnd)
          ≤ (p.Tnd / 2) / (p.fHalf + p.Tnd - p.N * x s 0) :=
            div_le_div_of_nonneg_left (half_pos hp.Tnd_pos).le hden_pos (by linarith)
        _ ≤ (p.Tnd - p.N * x s 0) / (p.fHalf + p.Tnd - p.N * x s 0) :=
            div_le_div_of_nonneg_right (by linarith) hden_pos.le
    have hg_ge : ag ≤ x s 1 + x s 2 / p.vg := by
      linarith [hg1_lo s hs_Icc, div_nonneg hdom_s.2.2.1.le hp.vg_pos.le]
    have hgain_ge : Glow ≤ p.vPlus * (x s 1 + x s 2 / p.vg) *
        ((p.Tnd - p.N * x s 0) / (p.fHalf + p.Tnd - p.N * x s 0)) := by
      have hvp_ge := mul_le_mul_of_nonneg_left hg_ge hp.vPlus_pos.le
      exact mul_le_mul hvp_ge hmm_ge
        (div_nonneg (half_pos hp.Tnd_pos).le (add_pos hp.fHalf_pos hp.Tnd_pos).le)
        ((mul_pos hp.vPlus_pos hag_pos).le.trans hvp_ge)
    have hu_nn : 0 ≤ x s 0 / p.ellCrit := div_nonneg hxs0_pos.le hp.ellCrit_pos.le
    have hu_lt : dist (x s 0 / p.ellCrit) 0 < δψ := by
      have haℓ_δ : aℓ ≤ p.ellCrit * (δψ / 2) := (min_le_right _ _).trans (min_le_right _ _)
      have hle_half : x s 0 / p.ellCrit ≤ δψ / 2 := by
        calc x s 0 / p.ellCrit ≤ (p.ellCrit * (δψ / 2)) / p.ellCrit :=
              div_le_div_of_nonneg_right (hlt.le.trans haℓ_δ) hp.ellCrit_pos.le
          _ = δψ / 2 := mul_div_cancel_left₀ _ hp.ellCrit_pos.ne'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nn]; linarith [half_lt_self hδψ_pos]
    have hψ_le : ψ (x s 0 / p.ellCrit) ≤ Glow / (2 * Sup) := by
      have hd := hδψ hu_nn hu_lt
      rw [hψ.eval_zero, Real.dist_eq, sub_zero, abs_of_nonneg (hψ.nonneg hu_nn)] at hd
      exact hd.le
    have hsh_le : (1 - x s 1) + (1 / p.vs) * (1 - x s 2) ≤ Sup := by
      have h2 := mul_le_of_le_one_right (one_div_nonneg.mpr hp.vs_pos.le)
        (by linarith [hdom_s.2.2.1] : 1 - x s 2 ≤ 1)
      dsimp [Sup]; linarith [hdom_s.2.1.1]
    have hloss_le :
        ((1 - x s 1) + (1 / p.vs) * (1 - x s 2)) * ψ (x s 0 / p.ellCrit) ≤ Glow / 2 := by
      calc ((1 - x s 1) + (1 / p.vs) * (1 - x s 2)) * ψ (x s 0 / p.ellCrit)
          ≤ Sup * (Glow / (2 * Sup)) := mul_le_mul hsh_le hψ_le (hψ.nonneg hu_nn) hSup_pos.le
        _ = Glow / 2 := by field_simp [hSup_pos.ne']
    rw [nondimVectorField_apply_zero]
    exact mul_nonneg hp.deltaSPlus_pos.le (by linarith)
  exact fun t ht ↦ ⟨⟨hℓ_lo t ht, hℓ_hi t ht⟩, ⟨hg1_lo t ht, hg1_hi t ht⟩,
    ⟨hg2_lo t ht, hg2_hi t ht⟩⟩

/-! ### Global forward ODE existence (Cauchy–Peano) and existence/uniqueness (Compact-Exit) -/

private lemma exists_globalForwardODESol_of_uniform_step {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {K : Set E} {x₀ : E} {δ : ℝ} (hδ_pos : 0 < δ) (hx₀K : x₀ ∈ K)
    (hstep : ∀ y ∈ K, ∃ α : ℝ → E, ODE.IsLocalForwardODESol v K y δ α) :
    ∃ x : ℝ → E, ODE.IsGlobalForwardODESol v K x₀ x := by
  classical
  choose nextSeg hnextSeg using fun y : K ↦ hstep y.1 y.2
  let solPkg : (n : ℕ) → {f : ℝ → E // ODE.IsLocalForwardODESol v K x₀ ((n : ℝ) * δ) f} :=
    Nat.rec
      ⟨fun _ ↦ x₀, by
        simpa only [Nat.cast_zero, zero_mul] using
          ODE.IsLocalForwardODESol.of_zero (v := v) (Ω := K) (x := fun _ ↦ x₀) rfl hx₀K⟩
      fun n pkg ↦
        let yn : K := ⟨pkg.1 ((n : ℝ) * δ),
          pkg.2.mem_domain ⟨mul_nonneg (Nat.cast_nonneg n) hδ_pos.le, le_rfl⟩⟩
        ⟨ODE.glueForward ((n : ℝ) * δ) pkg.1 (nextSeg yn), by
          simpa only [Nat.cast_succ, add_one_mul] using pkg.2.glue (hnextSeg yn)⟩
  have hstep_eq : ∀ (n : ℕ) {s : ℝ}, s ≤ (n : ℝ) * δ → (solPkg (n + 1)).1 s = (solPkg n).1 s :=
    fun n _ hs ↦ ODE.glueForward_of_le _ _ hs
  have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ {s : ℝ}, s ≤ (m : ℝ) * δ →
      (solPkg n).1 s = (solPkg m).1 s := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => intro _ _; rfl
    | succ k hmk ih =>
      intro s hs
      have hsk : s ≤ (k : ℝ) * δ :=
        hs.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) hδ_pos.le)
      rw [hstep_eq k hsk, ih hs]
  let x : ℝ → E := fun t ↦ (solPkg (⌊t / δ⌋₊ + 1)).1 t
  have hlt_floor : ∀ s : ℝ, s < (((⌊s / δ⌋₊ + 1 : ℕ) : ℝ) * δ) := fun s ↦ by
    rcases lt_or_ge s 0 with hs_neg | hs_nn
    · exact hs_neg.trans (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) hδ_pos)
    · exact (div_lt_iff₀ hδ_pos).mp (by simpa using Nat.lt_floor_add_one (s / δ))
  have hx_eq : ∀ (n : ℕ) {s : ℝ}, s ≤ (n : ℝ) * δ → x s = (solPkg n).1 s := fun n s hs ↦ by
    let m : ℕ := ⌊s / δ⌋₊ + 1
    have hsm : s ≤ (m : ℝ) * δ := (hlt_floor s).le
    rcases le_total m n with hmn | hnm
    · exact (hagree hmn hsm).symm
    · exact hagree hnm hs
  refine ⟨x, ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hx_eq 0 (by simp), (solPkg 0).2.apply_zero]
  · let n : ℕ := ⌊t / δ⌋₊ + 1
    have hlt : t < (n : ℝ) * δ := hlt_floor t
    rw [hx_eq n hlt.le]
    exact (solPkg n).2.mem_domain ⟨ht, hlt.le⟩
  · let n : ℕ := ⌊t / δ⌋₊ + 1
    have hlt : t < (n : ℝ) * δ := hlt_floor t
    have hxt : x t = (solPkg n).1 t := hx_eq n hlt.le
    have hnhds : Icc 0 ((n : ℝ) * δ) ∈ 𝓝[Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt)) fun _ hr ↦ ⟨hr.1, hr.2.le⟩
    rw [hxt]
    exact (((solPkg n).2.hasDerivWithinAt ⟨ht, hlt.le⟩).congr
      (fun s hs ↦ hx_eq n hs.2) hxt).mono_of_mem_nhdsWithin hnhds

/-- **Cauchy–Peano global forward ODE existence**: for valid nondimensional parameters `p`, every
admissible catastrophe shape `φ`, every active microtubule proportion `ψ`, and every initial state
`x₀ ∈ odeDomain p`, there exists a global forward ODE solution on `[0, ∞)` inside `odeDomain p`. -/
theorem exists_globalForwardODESol_peano {p : NondimParams} (hp : p.IsValid)
    {φ ψ : ℝ → ℝ} (hφ : IsCatastropheShape φ) (hψ : IsActiveMTProp ψ)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ odeDomain p) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (nondimVectorField p φ ψ) (odeDomain p) x₀ x := by
  obtain ⟨aℓ, bℓ, ag, bg, haℓ, hbℓ, hag, hbg, hx₀K, hK_dom, htrap⟩ :=
    exists_trapping_compactBox hp hφ hψ hx₀
  let K := compactBox aℓ bℓ ag bg
  let aℓ' : ℝ := aℓ / 2
  let bℓ' : ℝ := (bℓ + p.Tnd / p.N) / 2
  let ag' : ℝ := ag / 2
  let bg' : ℝ := (bg + 1) / 2
  let K_outer := compactBox aℓ' bℓ' ag' bg'
  have hK_outer_dom : K_outer ⊆ odeDomain p :=
    compactBox_subset_odeDomain (half_pos haℓ) (by dsimp [bℓ']; linarith)
      (half_pos hag) (by dsimp [bg']; linarith)
  have hK_outer_cl : K_outer ⊆ odeDomainClosure p :=
    hK_outer_dom.trans (odeDomain_subset_odeDomainClosure p)
  let v := nondimVectorField p φ ψ
  have hv_cont : ContinuousOn v K_outer :=
    (continuousOn_nondimVectorField hp hφ.continuousOn hψ.continuousOn).mono hK_outer_cl
  obtain ⟨M₀, hM₀⟩ := (isCompact_compactBox aℓ' bℓ' ag' bg').exists_bound_of_continuousOn hv_cont
  let L : ℝ := max M₀ 1
  have hL_pos : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  let r : ℝ := min (min (aℓ / 2) ((p.Tnd / p.N - bℓ) / 2)) (min (ag / 2) ((1 - bg) / 2))
  have hr_pos : 0 < r :=
    lt_min (lt_min (half_pos haℓ) (half_pos (sub_pos.mpr hbℓ)))
      (lt_min (half_pos hag) (half_pos (sub_pos.mpr hbg)))
  have hr1 : r ≤ aℓ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hr2 : r ≤ (p.Tnd / p.N - bℓ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr3 : r ≤ ag / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr4 : r ≤ (1 - bg) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hball_outer : ∀ z ∈ K, closedBall z r ⊆ K_outer := fun z hz ↦
    closedBall_subset_compactBox hz
      (by dsimp [aℓ']; linarith) (by dsimp [bℓ']; linarith)
      (by dsimp [ag']; linarith) (by dsimp [bg']; linarith)
  let δ : ℝ := r / L
  have hδ_pos : 0 < δ := div_pos hr_pos hL_pos
  have hmul : L * max (δ - 0) (0 - 0) ≤ r := by
    rw [sub_zero, sub_self, max_eq_left hδ_pos.le, mul_div_cancel₀ r hL_pos.ne']
  have hstep : ∀ z ∈ K, ∃ α : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsLocalForwardODESol v K z δ α := fun z hz ↦ by
    have hbz : closedBall z r ⊆ K_outer := hball_outer z hz
    have hf_cont : ContinuousOn (uncurry fun _ : ℝ ↦ v) (Icc 0 δ ×ˢ closedBall z r) :=
      (hv_cont.mono hbz).comp continuousOn_snd fun _ hq ↦ hq.2
    have hf_bound : ∀ t ∈ Icc 0 δ, ∀ y ∈ closedBall z r, ‖v y‖ ≤ L :=
      fun _ _ y hy ↦ (hM₀ y (hbz hy)).trans (le_max_left _ _)
    obtain ⟨α, _, hα0, hα_ball, hα_deriv⟩ :=
      ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
        (f := fun _ y ↦ v y) ⟨le_rfl, hδ_pos.le⟩ hr_pos.le hL_pos.le hmul hf_cont hf_bound
    have hα_dom : ∀ t ∈ Icc 0 δ, α t ∈ odeDomain p :=
      fun t ht ↦ hK_outer_dom (hbz (hα_ball t ht))
    exact ⟨α, hδ_pos.le, hα0, htrap δ hδ_pos.le z hz α hα0 hα_dom hα_deriv, hα_deriv⟩
  obtain ⟨x, hx⟩ := exists_globalForwardODESol_of_uniform_step hδ_pos hx₀K hstep
  exact ⟨x, hx.mono_domain hK_dom⟩

/-- **Global forward ODE existence and uniqueness**: for valid nondimensional parameters `p`, an
admissible catastrophe shape `φ` that is locally Lipschitz continuous on `(0, ∞)`, an active
microtubule proportion `ψ`, and any initial state `x₀ ∈ odeDomain p`, there exists a unique global
forward ODE solution on `[0, ∞)` inside `odeDomain p`. -/
theorem existsUnique_globalForwardODESol_nondim {p : NondimParams} (hp : p.IsValid)
    {φ ψ : ℝ → ℝ} (hφ : IsCatastropheShape φ) (hφ_lip : LocallyLipschitzOn (Ioi 0) φ)
    (hψ : IsActiveMTProp ψ) {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ odeDomain p) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol (nondimVectorField p φ ψ) (odeDomain p) x₀ x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsGlobalForwardODESol (nondimVectorField p φ ψ) (odeDomain p) x₀ y →
        EqOn y x (Ici 0) := by
  obtain ⟨aℓ, bℓ, ag, bg, _, _, _, _, hx₀K, hK_dom, htrap⟩ :=
    exists_trapping_compactBox hp hφ hψ hx₀
  obtain ⟨x, hx, _, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    (isOpen_odeDomain p) (locallyLipschitzOn_nondimVectorField hp hφ_lip hψ)
    (isCompact_compactBox aℓ bℓ ag bg) hK_dom hx₀K
    (fun T hT x hx ↦ htrap T hT x₀ hx₀K x hx.apply_zero
      (fun t ht ↦ hx.mem_domain ht) (fun t ht ↦ hx.hasDerivWithinAt ht))
  exact ⟨x, hx, huniq⟩

/-- **Global forward ODE existence and uniqueness for the canonical linear-Weibull model**: for
valid nondimensional parameters `p` and any initial state `x₀ ∈ odeDomain p`, the nondimensional
ODE system with `φ = linearCatastropheShape` and `ψ = weibullActiveMT p.alpha` admits a unique
global forward ODE solution on `[0, ∞)` inside `odeDomain p`. -/
theorem existsUnique_globalForwardODESol_linear {p : NondimParams} (hp : p.IsValid)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ odeDomain p) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 3),
      ODE.IsGlobalForwardODESol
        (nondimVectorField p linearCatastropheShape (weibullActiveMT p.alpha))
        (odeDomain p) x₀ x ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
        ODE.IsGlobalForwardODESol
          (nondimVectorField p linearCatastropheShape (weibullActiveMT p.alpha))
          (odeDomain p) x₀ y →
        EqOn y x (Ici 0) :=
  existsUnique_globalForwardODESol_nondim hp isCatastropheShape_linearCatastropheShape
    lipschitzWith_one_linearCatastropheShape.locallyLipschitz.locallyLipschitzOn
    (isActiveMTProp_weibullActiveMT hp.alpha_pos) hx₀

end Papers.arxiv_2310_13666
