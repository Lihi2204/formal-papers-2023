module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350 (v2), https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2309_16350.KineticOperators
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic
/-! # Intrinsic Hölder Spaces and Taylor Polynomials on the Galilean Group
Anisotropic Hölder spaces $C^\alpha_{Z_i}, C^\alpha_Y, C^\alpha$ on $\mathbb{G}(\mathbb{R}^d)$,
jump index set $\mathcal{I}(\vartheta)$, intrinsic Taylor polynomial $T_\alpha u(z_0; z)$,
and worked examples ($\vartheta = 1/3, 4/3$) from `arXiv:2309.16350v2` under standard Lean axioms.
-/
public section
noncomputable section
open Finset Filter Set KineticTransport.GalileanGroup
namespace Papers.arxiv_2309_16350
variable {d : ℕ} {θ α : ℝ}
/-! ### 1. Linear Combination Helper along Flows -/
private lemma deriv0_lincomb (flow : ℝ → PhaseSpace d → PhaseSpace d) (c₁ c₂ : ℝ)
    {f g : PhaseSpace d → ℝ} (hf : ∀ z, DifferentiableAt ℝ (fun τ ↦ f (flow τ z)) 0)
    (hg : ∀ z, DifferentiableAt ℝ (fun τ ↦ g (flow τ z)) 0) :
    (fun z ↦ deriv (fun τ ↦ (c₁ • f + c₂ • g) (flow τ z)) 0) =
      c₁ • (fun z ↦ deriv (fun τ ↦ f (flow τ z)) 0) +
        c₂ • (fun z ↦ deriv (fun τ ↦ g (flow τ z)) 0) := by
  ext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [deriv_fun_add ((hf z).const_mul c₁) ((hg z).const_mul c₂),
    deriv_const_mul _ (hf z), deriv_const_mul _ (hg z)]
/-! ### 2. Directional Hölder Spaces $C^\alpha_{Z_i}$ and $C^\alpha_Y$ -/
private abbrev StepDom (d : ℕ) := PhaseSpace d × {τ : ℝ // τ ≠ 0}
private instance instNonemptyStepDomain (d : ℕ) : Nonempty (StepDom d) :=
  ⟨⟨⟨0, 0, 0⟩, ⟨1, one_ne_zero⟩⟩⟩
private def InFlowHolder (flow : ℝ → PhaseSpace d → PhaseSpace d) (exp : ℝ) (u : PhaseSpace d → ℝ) :
    Prop := BddAbove (Set.range fun p : StepDom d ↦ |u (flow p.2.1 p.1) - u p.1| / |p.2.1| ^ exp)
private def flowSeminorm (flow : ℝ → PhaseSpace d → PhaseSpace d) (exp : ℝ) (u : PhaseSpace d → ℝ) :
    ℝ := sSup (Set.range fun p : StepDom d ↦ |u (flow p.2.1 p.1) - u p.1| / |p.2.1| ^ exp)
private lemma flowSeminorm_nonneg (flow : ℝ → PhaseSpace d → PhaseSpace d) (exp : ℝ)
    (u : PhaseSpace d → ℝ) : 0 ≤ flowSeminorm flow exp u :=
  Real.sSup_nonneg fun _ ⟨_, h⟩ ↦ h ▸ div_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
private lemma abs_flow_sub_le {flow : ℝ → PhaseSpace d → PhaseSpace d}
    (h0 : ∀ z, flow 0 z = z) {exp : ℝ} {u : PhaseSpace d → ℝ} (hexp : exp ≠ 0)
    (hu : InFlowHolder flow exp u) (z : PhaseSpace d) (τ : ℝ) :
    |u (flow τ z) - u z| ≤ flowSeminorm flow exp u * |τ| ^ exp := by
  by_cases hτ : τ = 0
  · subst hτ; simp [h0, Real.zero_rpow hexp]
  · exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr hτ) exp)).mp
      (le_csSup hu ⟨⟨z, ⟨τ, hτ⟩⟩, rfl⟩)
private lemma flowHolder_of_bound {flow : ℝ → PhaseSpace d → PhaseSpace d}
    {exp C : ℝ} {u : PhaseSpace d → ℝ}
    (h : ∀ z τ, τ ≠ 0 → |u (flow τ z) - u z| ≤ C * |τ| ^ exp) :
    InFlowHolder flow exp u ∧ flowSeminorm flow exp u ≤ C :=
  let hb : ∀ p : StepDom d, |u (flow p.2.1 p.1) - u p.1| / |p.2.1| ^ exp ≤ C := fun p ↦
    (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr p.2.2) exp)).mpr (h p.1 p.2.1 p.2.2)
  ⟨⟨C, fun _ ⟨p, hp⟩ ↦ hp ▸ hb p⟩, csSup_le (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ hp ▸ hb p⟩
private lemma flowHolder_add {flow : ℝ → PhaseSpace d → PhaseSpace d} {exp : ℝ}
    {u v : PhaseSpace d → ℝ} (hu : InFlowHolder flow exp u) (hv : InFlowHolder flow exp v) :
    InFlowHolder flow exp (u + v) ∧
      flowSeminorm flow exp (u + v) ≤ flowSeminorm flow exp u + flowSeminorm flow exp v :=
  flowHolder_of_bound fun z τ hτ ↦ by
    have hr := add_le_add (le_csSup hu ⟨⟨z, ⟨τ, hτ⟩⟩, rfl⟩) (le_csSup hv ⟨⟨z, ⟨τ, hτ⟩⟩, rfl⟩)
    rw [← add_div, div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr hτ) exp)] at hr
    exact le_trans (by
      simpa [Pi.add_apply, add_sub_add_comm] using
        abs_add_le (u (flow τ z) - u z) (v (flow τ z) - v z)) hr
private lemma flowHolder_smul (c : ℝ) {flow : ℝ → PhaseSpace d → PhaseSpace d} {exp : ℝ}
    {u : PhaseSpace d → ℝ} (hu : InFlowHolder flow exp u) : InFlowHolder flow exp (c • u) ∧
      flowSeminorm flow exp (c • u) = |c| * flowSeminorm flow exp u := by
  have hrat : ∀ p : StepDom d, |(c • u) (flow p.2.1 p.1) - (c • u) p.1| / |p.2.1| ^ exp =
      |c| * (|u (flow p.2.1 p.1) - u p.1| / |p.2.1| ^ exp) := fun p ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, mul_div_assoc]
  have h := flowHolder_of_bound (C := |c| * flowSeminorm flow exp u) (u := c • u) fun z τ hτ ↦ by
    have hr := mul_le_mul_of_nonneg_left (le_csSup hu ⟨⟨z, ⟨τ, hτ⟩⟩, rfl⟩) (abs_nonneg c)
    rwa [← hrat ⟨z, ⟨τ, hτ⟩⟩, div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr hτ) exp)] at hr
  refine ⟨h.1, le_antisymm h.2 ?_⟩
  by_cases hc : c = 0
  · subst hc; simp [flowSeminorm_nonneg]
  · exact (le_div_iff₀' (abs_pos.mpr hc)).mp (csSup_le (Set.range_nonempty _) fun _ ⟨p, hp⟩ ↦ hp ▸
      (le_div_iff₀' (abs_pos.mpr hc)).mpr (by rw [← hrat]; exact le_csSup h.1 ⟨p, rfl⟩))
/-- Directional Hölder membership $u \in C^a_{Z_i}$ along $Z_i$. -/
def InZHolder (i : Fin d) (a : ℝ) (u : PhaseSpace d → ℝ) : Prop :=
  InFlowHolder (expZ (EuclideanSpace.single i (1 : ℝ))) a u
theorem inZHolder_def (i : Fin d) (a : ℝ) (u : PhaseSpace d → ℝ) : InZHolder i a u =
    BddAbove (Set.range fun p : PhaseSpace d × {τ : ℝ // τ ≠ 0} ↦
      |u (expZ (EuclideanSpace.single i (1 : ℝ)) p.2.1 p.1) - u p.1| / |p.2.1| ^ a) := by
  rw [InZHolder, InFlowHolder]
/-- Directional Hölder seminorm $\|u\|_{C^a_{Z_i}}$ along $Z_i$. -/
def zHolderSeminorm (i : Fin d) (a : ℝ) (u : PhaseSpace d → ℝ) : ℝ :=
  flowSeminorm (expZ (EuclideanSpace.single i (1 : ℝ))) a u
theorem zHolderSeminorm_def (i : Fin d) (a : ℝ) (u : PhaseSpace d → ℝ) : zHolderSeminorm i a u =
    sSup (Set.range fun p : PhaseSpace d × {τ : ℝ // τ ≠ 0} ↦
      |u (expZ (EuclideanSpace.single i (1 : ℝ)) p.2.1 p.1) - u p.1| / |p.2.1| ^ a) := by
  rw [zHolderSeminorm, flowSeminorm]
theorem zHolderSeminorm_nonneg (i : Fin d) (a : ℝ) (u : PhaseSpace d → ℝ) :
    0 ≤ zHolderSeminorm i a u := flowSeminorm_nonneg _ a u
theorem abs_expZ_sub_le_zHolderSeminorm {i : Fin d} {a : ℝ} {u : PhaseSpace d → ℝ}
    (ha : 0 < a) (hu : InZHolder i a u) (z : PhaseSpace d) (τ : ℝ) :
    |u (expZ (EuclideanSpace.single i (1 : ℝ)) τ z) - u z| ≤ zHolderSeminorm i a u * |τ| ^ a :=
  abs_flow_sub_le (expZ_zero _) ha.ne' hu z τ
theorem inZHolder_of_bound {i : Fin d} {a C : ℝ} {u : PhaseSpace d → ℝ}
    (h : ∀ z τ, τ ≠ 0 → |u (expZ (EuclideanSpace.single i (1 : ℝ)) τ z) - u z| ≤ C * |τ| ^ a) :
    InZHolder i a u := (flowHolder_of_bound h).1
theorem zHolderSeminorm_le_of_bound {i : Fin d} {a C : ℝ} {u : PhaseSpace d → ℝ}
    (h : ∀ z τ, τ ≠ 0 → |u (expZ (EuclideanSpace.single i (1 : ℝ)) τ z) - u z| ≤ C * |τ| ^ a) :
    zHolderSeminorm i a u ≤ C := (flowHolder_of_bound h).2
theorem inZHolder_add {i : Fin d} {a : ℝ} {u v : PhaseSpace d → ℝ} (hu : InZHolder i a u)
    (hv : InZHolder i a v) : InZHolder i a (u + v) := (flowHolder_add hu hv).1
theorem zHolderSeminorm_add_le {i : Fin d} {a : ℝ} {u v : PhaseSpace d → ℝ}
    (hu : InZHolder i a u) (hv : InZHolder i a v) :
    zHolderSeminorm i a (u + v) ≤ zHolderSeminorm i a u + zHolderSeminorm i a v :=
  (flowHolder_add hu hv).2
theorem inZHolder_smul (c : ℝ) {i : Fin d} {a : ℝ} {u : PhaseSpace d → ℝ}
    (hu : InZHolder i a u) : InZHolder i a (c • u) := (flowHolder_smul c hu).1
theorem zHolderSeminorm_smul (c : ℝ) {i : Fin d} {a : ℝ} {u : PhaseSpace d → ℝ}
    (hu : InZHolder i a u) : zHolderSeminorm i a (c • u) = |c| * zHolderSeminorm i a u :=
  (flowHolder_smul c hu).2
/-- Directional Hölder membership $u \in C^\alpha_Y$ along $Y$. -/
def InYHolder (θ α : ℝ) (u : PhaseSpace d → ℝ) : Prop := InFlowHolder expY (α / θ) u
theorem inYHolder_def (θ α : ℝ) (u : PhaseSpace d → ℝ) : InYHolder θ α u =
    BddAbove (Set.range fun p : PhaseSpace d × {τ : ℝ // τ ≠ 0} ↦
      |u (expY p.2.1 p.1) - u p.1| / |p.2.1| ^ (α / θ)) := by rw [InYHolder, InFlowHolder]
/-- Directional Hölder seminorm $\|u\|_{C^\alpha_Y}$ along $Y$. -/
def yHolderSeminorm (θ α : ℝ) (u : PhaseSpace d → ℝ) : ℝ := flowSeminorm expY (α / θ) u
theorem yHolderSeminorm_def (θ α : ℝ) (u : PhaseSpace d → ℝ) : yHolderSeminorm θ α u =
    sSup (Set.range fun p : PhaseSpace d × {τ : ℝ // τ ≠ 0} ↦
      |u (expY p.2.1 p.1) - u p.1| / |p.2.1| ^ (α / θ)) := by rw [yHolderSeminorm, flowSeminorm]
theorem yHolderSeminorm_nonneg (θ α : ℝ) (u : PhaseSpace d → ℝ) :
    0 ≤ yHolderSeminorm θ α u := flowSeminorm_nonneg _ (α / θ) u
theorem abs_expY_sub_le_yHolderSeminorm {u : PhaseSpace d → ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (hu : InYHolder θ α u) (z : PhaseSpace d) (τ : ℝ) :
    |u (expY τ z) - u z| ≤ yHolderSeminorm θ α u * |τ| ^ (α / θ) :=
  abs_flow_sub_le expY_zero (div_pos hα hθ).ne' hu z τ
theorem inYHolder_of_bound {C : ℝ} {u : PhaseSpace d → ℝ}
    (h : ∀ z τ, τ ≠ 0 → |u (expY τ z) - u z| ≤ C * |τ| ^ (α / θ)) :
    InYHolder θ α u := (flowHolder_of_bound h).1
theorem yHolderSeminorm_le_of_bound {C : ℝ} {u : PhaseSpace d → ℝ}
    (h : ∀ z τ, τ ≠ 0 → |u (expY τ z) - u z| ≤ C * |τ| ^ (α / θ)) :
    yHolderSeminorm θ α u ≤ C := (flowHolder_of_bound h).2
theorem inYHolder_add {u v : PhaseSpace d → ℝ} (hu : InYHolder θ α u)
    (hv : InYHolder θ α v) : InYHolder θ α (u + v) := (flowHolder_add hu hv).1
theorem yHolderSeminorm_add_le {u v : PhaseSpace d → ℝ}
    (hu : InYHolder θ α u) (hv : InYHolder θ α v) :
    yHolderSeminorm θ α (u + v) ≤ yHolderSeminorm θ α u + yHolderSeminorm θ α v :=
  (flowHolder_add hu hv).2
theorem inYHolder_smul (c : ℝ) {u : PhaseSpace d → ℝ} (hu : InYHolder θ α u) :
    InYHolder θ α (c • u) := (flowHolder_smul c hu).1
theorem yHolderSeminorm_smul (c : ℝ) {u : PhaseSpace d → ℝ} (hu : InYHolder θ α u) :
    yHolderSeminorm θ α (c • u) = |c| * yHolderSeminorm θ α u := (flowHolder_smul c hu).2
/-! ### 3. Jump Index Set $\mathcal{I}(\vartheta)$ and Global Intrinsic Hölder Spaces $C^\alpha$ -/
/-- Jump index set $\mathcal{I}(\vartheta) = \{k + j\vartheta \mid k, j \in \mathbb{N}_0\}$. -/
def jumpIndexSet (θ : ℝ) : Set ℝ := {α : ℝ | ∃ k j : ℕ, α = (k : ℝ) + (j : ℝ) * θ}
theorem jumpIndexSet_def (θ : ℝ) :
    jumpIndexSet θ = {α : ℝ | ∃ k j : ℕ, α = (k : ℝ) + (j : ℝ) * θ} := by rw [jumpIndexSet]
@[simp] theorem mem_jumpIndexSet_iff :
    α ∈ jumpIndexSet θ ↔ ∃ k j : ℕ, α = (k : ℝ) + (j : ℝ) * θ := by rw [jumpIndexSet]; rfl

private lemma ceil_div_sub_lt {m c : ℝ} (hm : 0 < m) (hc : m ≤ c) (hα : c < α) :
    Nat.ceil ((α - c) / m) < Nat.ceil (α / m) := by
  have hx : 0 < (α - c) / m := div_pos (sub_pos.mpr hα) hm
  have h1 : 1 ≤ c / m := (one_le_div hm).mpr hc
  have hsub : (α - c) / m ≤ α / m - 1 := by rw [sub_div]; linarith
  by_contra hle; push Not at hle
  have := Nat.ceil_lt_add_one hx.le; have := Nat.le_ceil (α / m)
  have : (Nat.ceil (α / m) : ℝ) ≤ (Nat.ceil ((α - c) / m) : ℝ) := Nat.cast_le.mpr hle; linarith
private lemma dec_Y (hθ0 : 0 < θ) (h : θ < α) :
    Nat.ceil ((α - θ) / min 1 θ) < Nat.ceil (α / min 1 θ) :=
  ceil_div_sub_lt (lt_min zero_lt_one hθ0) (min_le_right 1 θ) h
private lemma dec_Z (hθ0 : 0 < θ) (h : 1 < α) :
    Nat.ceil ((α - 1) / min 1 θ) < Nat.ceil (α / min 1 θ) :=
  ceil_div_sub_lt (lt_min zero_lt_one hθ0) (min_le_left 1 θ) h

private abbrev DiffY (u : PhaseSpace d → ℝ) := ∀ z, DifferentiableAt ℝ (fun τ ↦ u (expY τ z)) 0
private abbrev DiffZ (u : PhaseSpace d → ℝ) : Prop :=
  ∀ (i : Fin d) z, DifferentiableAt ℝ (fun τ ↦ u (expZ (EuclideanSpace.single i (1 : ℝ)) τ z)) 0

/-- Global intrinsic Hölder regularity predicate $u \in C^\alpha$ on $\mathbb{G}(\mathbb{R}^d)$. -/
def InIntrinsicHolder (θ α : ℝ) (u : PhaseSpace d → ℝ) : Prop :=
  if h : 0 < θ ∧ 0 < α then
    if h1 : α ≤ min 1 θ then InYHolder θ α u ∧ ∀ i : Fin d, InZHolder i α u
    else if h2 : α ≤ max 1 θ then
      if hθ : θ < 1 then
        DiffY u ∧ InIntrinsicHolder θ (α - θ) (YDeriv u) ∧ ∀ i : Fin d, InZHolder i α u
      else InYHolder θ α u ∧ DiffZ u ∧ ∀ i : Fin d, InIntrinsicHolder θ (α - 1) (ZiDeriv i u)
    else DiffY u ∧ InIntrinsicHolder θ (α - θ) (YDeriv u) ∧ DiffZ u ∧
      ∀ i : Fin d, InIntrinsicHolder θ (α - 1) (ZiDeriv i u)
  else False
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dec_Y h.1 (lt_of_not_ge (min_eq_right hθ.le ▸ h1))
  | exact dec_Z h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt hθ) ▸ h1))
  | exact dec_Y h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge h2))
  | exact dec_Z h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge h2))

/-- Global intrinsic Hölder seminorm $\|u\|_{C^\alpha}$ on $\mathbb{G}(\mathbb{R}^d)$. -/
def intrinsicHolderSeminorm (θ α : ℝ) (u : PhaseSpace d → ℝ) : ℝ :=
  if _h : 0 < θ ∧ 0 < α then
    if _h1 : α ≤ min 1 θ then yHolderSeminorm θ α u + ∑ i : Fin d, zHolderSeminorm i α u
    else if _h2 : α ≤ max 1 θ then
      if _hθ : θ < 1 then
        intrinsicHolderSeminorm θ (α - θ) (YDeriv u) + ∑ i : Fin d, zHolderSeminorm i α u
      else yHolderSeminorm θ α u + ∑ i : Fin d, intrinsicHolderSeminorm θ (α - 1) (ZiDeriv i u)
    else
      intrinsicHolderSeminorm θ (α - θ) (YDeriv u) +
        ∑ i : Fin d, intrinsicHolderSeminorm θ (α - 1) (ZiDeriv i u)
  else 0
termination_by Nat.ceil (α / min 1 θ)
decreasing_by all_goals first
  | exact dec_Y _h.1 (lt_of_not_ge (min_eq_right _hθ.le ▸ _h1))
  | exact dec_Z _h.1 (lt_of_not_ge (min_eq_left (le_of_not_gt _hθ) ▸ _h1))
  | exact dec_Y _h.1 (lt_of_le_of_lt (le_max_right 1 θ) (lt_of_not_ge _h2))
  | exact dec_Z _h.1 (lt_of_le_of_lt (le_max_left 1 θ) (lt_of_not_ge _h2))
private lemma mid_lt_conds (hθ0 : 0 < θ) (hθ : θ < 1) (hα1 : θ < α) (hα2 : α ≤ 1) :
    (0 < θ ∧ 0 < α) ∧ ¬ (α ≤ min 1 θ) ∧ α ≤ max 1 θ ∧ θ < 1 :=
  ⟨⟨hθ0, lt_trans hθ0 hα1⟩, not_le.mpr (lt_of_le_of_lt (min_le_right 1 θ) hα1),
    le_trans hα2 (le_max_left 1 θ), hθ⟩
private lemma mid_gt_conds (hθ : 1 < θ) (hα1 : 1 < α) (hα2 : α ≤ θ) :
    (0 < θ ∧ 0 < α) ∧ ¬ (α ≤ min 1 θ) ∧ α ≤ max 1 θ ∧ ¬ (θ < 1) :=
  ⟨⟨lt_trans zero_lt_one hθ, lt_trans zero_lt_one hα1⟩,
    not_le.mpr (lt_of_le_of_lt (min_le_left 1 θ) hα1), le_trans hα2 (le_max_right 1 θ), by linarith⟩
private lemma gt_max_conds (hθ : 0 < θ) (hα : max 1 θ < α) :
    (0 < θ ∧ 0 < α) ∧ ¬ (α ≤ min 1 θ) ∧ ¬ (α ≤ max 1 θ) :=
  ⟨⟨hθ, lt_of_le_of_lt (le_trans zero_le_one (le_max_left 1 θ)) hα⟩,
    not_le.mpr (lt_of_le_of_lt (min_le_max : min (1 : ℝ) θ ≤ max 1 θ) hα), not_le.mpr hα⟩
/-- Regime (i) characterization of $u \in C^\alpha$ for $0 < \alpha \le \min(1, \vartheta)$. -/
theorem inIntrinsicHolder_iff_le_min (hθ : 0 < θ) (hα : 0 < α) (h1 : α ≤ min 1 θ)
    (u : PhaseSpace d → ℝ) :
    InIntrinsicHolder θ α u ↔ InYHolder θ α u ∧ ∀ i : Fin d, InZHolder i α u := by
  rw [InIntrinsicHolder]; simp [hθ, hα, h1]
theorem intrinsicHolderSeminorm_eq_le_min (hθ : 0 < θ) (hα : 0 < α) (h1 : α ≤ min 1 θ)
    (u : PhaseSpace d → ℝ) : intrinsicHolderSeminorm θ α u =
      yHolderSeminorm θ α u + ∑ i : Fin d, zHolderSeminorm i α u := by
  rw [intrinsicHolderSeminorm]; simp [hθ, hα, h1]
/-- Regime (ii) characterization for $\vartheta < 1$ and $\vartheta < \alpha \le 1$. -/
theorem inIntrinsicHolder_iff_mid_lt (hθ0 : 0 < θ) (hθ : θ < 1) (hα1 : θ < α) (hα2 : α ≤ 1)
    (u : PhaseSpace d → ℝ) : InIntrinsicHolder θ α u ↔
      (∀ z, DifferentiableAt ℝ (fun τ ↦ u (expY τ z)) 0) ∧
        InIntrinsicHolder θ (α - θ) (YDeriv u) ∧ ∀ i : Fin d, InZHolder i α u := by
  rw [InIntrinsicHolder]; simp [mid_lt_conds hθ0 hθ hα1 hα2]
theorem intrinsicHolderSeminorm_eq_mid_lt (hθ0 : 0 < θ) (hθ : θ < 1) (hα1 : θ < α) (hα2 : α ≤ 1)
    (u : PhaseSpace d → ℝ) : intrinsicHolderSeminorm θ α u =
      intrinsicHolderSeminorm θ (α - θ) (YDeriv u) + ∑ i : Fin d, zHolderSeminorm i α u := by
  rw [intrinsicHolderSeminorm]; simp [mid_lt_conds hθ0 hθ hα1 hα2]
/-- Regime (ii) characterization for $\vartheta > 1$ and $1 < \alpha \le \vartheta$. -/
theorem inIntrinsicHolder_iff_mid_gt (hθ : 1 < θ) (hα1 : 1 < α) (hα2 : α ≤ θ)
    (u : PhaseSpace d → ℝ) : InIntrinsicHolder θ α u ↔ InYHolder θ α u ∧
      (∀ (i : Fin d) z,
        DifferentiableAt ℝ (fun τ ↦ u (expZ (EuclideanSpace.single i (1 : ℝ)) τ z)) 0) ∧
      ∀ i : Fin d, InIntrinsicHolder θ (α - 1) (ZiDeriv i u) := by
  rw [InIntrinsicHolder]; simp [mid_gt_conds hθ hα1 hα2]
theorem intrinsicHolderSeminorm_eq_mid_gt (hθ : 1 < θ) (hα1 : 1 < α) (hα2 : α ≤ θ)
    (u : PhaseSpace d → ℝ) : intrinsicHolderSeminorm θ α u =
      yHolderSeminorm θ α u + ∑ i : Fin d, intrinsicHolderSeminorm θ (α - 1) (ZiDeriv i u) := by
  rw [intrinsicHolderSeminorm]; simp [mid_gt_conds hθ hα1 hα2]
/-- Regime (iii) characterization of $u \in C^\alpha$ when $\alpha > \max(1, \vartheta)$. -/
theorem inIntrinsicHolder_iff_gt_max (hθ : 0 < θ) (hα : max 1 θ < α) (u : PhaseSpace d → ℝ) :
    InIntrinsicHolder θ α u ↔ (∀ z, DifferentiableAt ℝ (fun τ ↦ u (expY τ z)) 0) ∧
      InIntrinsicHolder θ (α - θ) (YDeriv u) ∧
      (∀ (i : Fin d) z,
        DifferentiableAt ℝ (fun τ ↦ u (expZ (EuclideanSpace.single i (1 : ℝ)) τ z)) 0) ∧
      ∀ i : Fin d, InIntrinsicHolder θ (α - 1) (ZiDeriv i u) := by
  rw [InIntrinsicHolder]; simp [gt_max_conds hθ hα]
theorem intrinsicHolderSeminorm_eq_gt_max (hθ : 0 < θ) (hα : max 1 θ < α) (u : PhaseSpace d → ℝ) :
    intrinsicHolderSeminorm θ α u = intrinsicHolderSeminorm θ (α - θ) (YDeriv u) +
      ∑ i : Fin d, intrinsicHolderSeminorm θ (α - 1) (ZiDeriv i u) := by
  rw [intrinsicHolderSeminorm]; simp [gt_max_conds hθ hα]
private lemma inIntrinsicHolder_pos {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) :
    0 < θ ∧ 0 < α := by
  by_contra h
  rw [InIntrinsicHolder, dite_eq_right_iff.mpr fun hh ↦ False.elim (h hh)] at hu; exact hu
private lemma intrinsic_regime_cases :
    (α ≤ min 1 θ) ∨ (θ < 1 ∧ θ < α ∧ α ≤ 1) ∨ (1 < θ ∧ 1 < α ∧ α ≤ θ) ∨ (max 1 θ < α) := by
  by_cases h1 : α ≤ min 1 θ; · exact Or.inl h1
  by_cases h2 : α ≤ max 1 θ
  · by_cases hθ : θ < 1
    · exact Or.inr (Or.inl ⟨hθ, lt_of_not_ge (min_eq_right hθ.le ▸ h1), max_eq_left hθ.le ▸ h2⟩)
    · have hθgt : 1 < θ := lt_of_le_of_ne (le_of_not_gt hθ) (by rintro rfl; simp at h1 h2; linarith)
      exact Or.inr (Or.inr (Or.inl ⟨hθgt, lt_of_not_ge (min_eq_left hθgt.le ▸ h1),
        max_eq_right hθgt.le ▸ h2⟩))
  · exact Or.inr (Or.inr (Or.inr (lt_of_not_ge h2)))
private lemma intrinsic_induction (θ : ℝ) (hθ0 : 0 < θ) (P : ℝ → (PhaseSpace d → ℝ) → Prop)
    (h_min : ∀ α u, 0 < α → α ≤ min 1 θ → P α u)
    (h_lt : ∀ α u, θ < 1 → θ < α → α ≤ 1 → P (α - θ) (YDeriv u) → P α u)
    (h_gt : ∀ α u, 1 < θ → 1 < α → α ≤ θ → (∀ i, P (α - 1) (ZiDeriv i u)) → P α u)
    (h_max : ∀ α u, max 1 θ < α → P (α - θ) (YDeriv u) →
      (∀ i, P (α - 1) (ZiDeriv i u)) → P α u) : ∀ α u, 0 < α → P α u := by
  suffices h : ∀ n α u, Nat.ceil (α / min 1 θ) ≤ n → 0 < α → P α u from fun α u ↦ h _ α u le_rfl
  intro n; induction n with
  | zero =>
    intro α u hn hα
    exact absurd (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos hα (lt_min zero_lt_one hθ0))) hn)
      (Nat.lt_irrefl 0)
  | succ n ih =>
    intro α u hn hα
    have hstep : ∀ {c : ℝ}, Nat.ceil ((α - c) / min 1 θ) < Nat.ceil (α / min 1 θ) →
        Nat.ceil ((α - c) / min 1 θ) ≤ n := fun hc ↦ Nat.le_of_lt_succ (lt_of_lt_of_le hc hn)
    rcases intrinsic_regime_cases (θ := θ) (α := α) with h1 | ⟨hθ, hα1, hα2⟩ | ⟨hθ, hα1, hα2⟩ | hmax
    · exact h_min α u hα h1
    · exact h_lt α u hθ hα1 hα2 (ih _ _ (hstep (dec_Y hθ0 hα1)) (sub_pos.mpr hα1))
    · exact h_gt α u hθ hα1 hα2 fun i ↦ ih _ _ (hstep (dec_Z hθ0 hα1)) (sub_pos.mpr hα1)
    · have hY := lt_of_le_of_lt (le_max_right 1 θ) hmax
      have hZ := lt_of_le_of_lt (le_max_left 1 θ) hmax
      exact h_max α u hmax (ih _ _ (hstep (dec_Y hθ0 hY)) (sub_pos.mpr hY))
        fun i ↦ ih _ _ (hstep (dec_Z hθ0 hZ)) (sub_pos.mpr hZ)
theorem intrinsicHolderSeminorm_nonneg (θ α : ℝ) (u : PhaseSpace d → ℝ) :
    0 ≤ intrinsicHolderSeminorm θ α u := by
  by_cases h : 0 < θ ∧ 0 < α
  · refine intrinsic_induction θ h.1 (fun a f ↦ 0 ≤ intrinsicHolderSeminorm θ a f)
      (fun a f ha h1 ↦ (intrinsicHolderSeminorm_eq_le_min h.1 ha h1 f).symm ▸ add_nonneg
        (yHolderSeminorm_nonneg _ _ _) (sum_nonneg fun i _ ↦ zHolderSeminorm_nonneg _ _ _))
      (fun a f hθ ha1 ha2 ih ↦ (intrinsicHolderSeminorm_eq_mid_lt h.1 hθ ha1 ha2 f).symm ▸
        add_nonneg ih (sum_nonneg fun i _ ↦ zHolderSeminorm_nonneg _ _ _))
      (fun a f hθ ha1 ha2 ih ↦ (intrinsicHolderSeminorm_eq_mid_gt hθ ha1 ha2 f).symm ▸
        add_nonneg (yHolderSeminorm_nonneg _ _ _) (sum_nonneg fun i _ ↦ ih i))
      (fun a f hmax ihY ihZ ↦ (intrinsicHolderSeminorm_eq_gt_max h.1 hmax f).symm ▸
        add_nonneg ihY (sum_nonneg fun i _ ↦ ihZ i)) α u h.2
  · rw [intrinsicHolderSeminorm, dite_eq_right_iff.mpr fun hh ↦ False.elim (h hh)]
private lemma diff0_lincomb (flow : ℝ → PhaseSpace d → PhaseSpace d) (c₁ c₂ : ℝ)
    {f g : PhaseSpace d → ℝ} (hf : ∀ z, DifferentiableAt ℝ (fun τ ↦ f (flow τ z)) 0)
    (hg : ∀ z, DifferentiableAt ℝ (fun τ ↦ g (flow τ z)) 0) (z : PhaseSpace d) :
    DifferentiableAt ℝ (fun τ ↦ (c₁ • f + c₂ • g) (flow τ z)) 0 :=
  ((hf z).const_mul c₁).add ((hg z).const_mul c₂)
private lemma sum_lincomb_le {ι : Type*} (s : Finset ι) (c₁ c₂ : ℝ) (h1 h2 h12 : ι → ℝ)
    (h : ∀ i ∈ s, h12 i ≤ |c₁| * h1 i + |c₂| * h2 i) :
    ∑ i ∈ s, h12 i ≤ |c₁| * ∑ i ∈ s, h1 i + |c₂| * ∑ i ∈ s, h2 i := by
  simp only [mul_sum, ← sum_add_distrib]; exact sum_le_sum h
private lemma yHolder_lincomb_le (c₁ c₂ θ a : ℝ) {f g : PhaseSpace d → ℝ}
    (hf : InYHolder θ a f) (hg : InYHolder θ a g) :
    yHolderSeminorm θ a (c₁ • f + c₂ • g) ≤
      |c₁| * yHolderSeminorm θ a f + |c₂| * yHolderSeminorm θ a g := by
  have h := yHolderSeminorm_add_le (inYHolder_smul c₁ hf) (inYHolder_smul c₂ hg)
  rwa [yHolderSeminorm_smul c₁ hf, yHolderSeminorm_smul c₂ hg] at h
private lemma sum_zHolder_lincomb_le (c₁ c₂ a : ℝ) {f g : PhaseSpace d → ℝ}
    (hf : ∀ i : Fin d, InZHolder i a f) (hg : ∀ i : Fin d, InZHolder i a g) :
    ∑ i, zHolderSeminorm i a (c₁ • f + c₂ • g) ≤
      |c₁| * ∑ i, zHolderSeminorm i a f + |c₂| * ∑ i, zHolderSeminorm i a g :=
  sum_lincomb_le univ c₁ c₂ _ _ _ fun i _ ↦ by
    have h := zHolderSeminorm_add_le (inZHolder_smul c₁ (hf i)) (inZHolder_smul c₂ (hg i))
    rwa [zHolderSeminorm_smul c₁ (hf i), zHolderSeminorm_smul c₂ (hg i)] at h
private lemma sum_zi_lincomb_le (c₁ c₂ a : ℝ) {f g : PhaseSpace d → ℝ}
    (hzd : ∀ i, ZiDeriv i (c₁ • f + c₂ • g) = c₁ • ZiDeriv i f + c₂ • ZiDeriv i g)
    (ih : ∀ i, intrinsicHolderSeminorm θ a (c₁ • ZiDeriv i f + c₂ • ZiDeriv i g) ≤
      |c₁| * intrinsicHolderSeminorm θ a (ZiDeriv i f) +
        |c₂| * intrinsicHolderSeminorm θ a (ZiDeriv i g)) :
    ∑ i, intrinsicHolderSeminorm θ a (ZiDeriv i (c₁ • f + c₂ • g)) ≤
      |c₁| * ∑ i, intrinsicHolderSeminorm θ a (ZiDeriv i f) +
        |c₂| * ∑ i, intrinsicHolderSeminorm θ a (ZiDeriv i g) :=
  sum_lincomb_le univ c₁ c₂ _ _ _ fun i _ ↦ by rw [hzd]; exact ih i
private lemma inIntrinsicHolder_lincomb (c₁ c₂ : ℝ) {u v : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ α u) (hv : InIntrinsicHolder θ α v) :
    InIntrinsicHolder θ α (c₁ • u + c₂ • v) ∧
      intrinsicHolderSeminorm θ α (c₁ • u + c₂ • v) ≤
        |c₁| * intrinsicHolderSeminorm θ α u + |c₂| * intrinsicHolderSeminorm θ α v := by
  rcases inIntrinsicHolder_pos hu with ⟨hθ0, hα0⟩
  refine intrinsic_induction θ hθ0 (fun a f ↦ ∀ g, InIntrinsicHolder θ a f →
    InIntrinsicHolder θ a g → InIntrinsicHolder θ a (c₁ • f + c₂ • g) ∧
      intrinsicHolderSeminorm θ a (c₁ • f + c₂ • g) ≤
        |c₁| * intrinsicHolderSeminorm θ a f + |c₂| * intrinsicHolderSeminorm θ a g)
    (fun a f ha h1 g hf hg ↦ by
      rw [inIntrinsicHolder_iff_le_min hθ0 ha h1] at hf hg ⊢
      simp only [intrinsicHolderSeminorm_eq_le_min hθ0 ha h1]
      exact ⟨⟨inYHolder_add (inYHolder_smul c₁ hf.1) (inYHolder_smul c₂ hg.1),
        fun i ↦ inZHolder_add (inZHolder_smul c₁ (hf.2 i)) (inZHolder_smul c₂ (hg.2 i))⟩,
        by linarith [yHolder_lincomb_le c₁ c₂ θ a hf.1 hg.1,
          sum_zHolder_lincomb_le c₁ c₂ a hf.2 hg.2]⟩)
    (fun a f hθ ha1 ha2 ih g hf hg ↦ by
      rw [inIntrinsicHolder_iff_mid_lt hθ0 hθ ha1 ha2] at hf hg ⊢
      simp only [intrinsicHolderSeminorm_eq_mid_lt hθ0 hθ ha1 ha2]
      have hrec := ih _ hf.2.1 hg.2.1
      have hyd : YDeriv (c₁ • f + c₂ • g) = c₁ • YDeriv f + c₂ • YDeriv g :=
        deriv0_lincomb expY c₁ c₂ hf.1 hg.1
      exact ⟨⟨diff0_lincomb expY c₁ c₂ hf.1 hg.1, hyd ▸ hrec.1,
        fun i ↦ inZHolder_add (inZHolder_smul c₁ (hf.2.2 i)) (inZHolder_smul c₂ (hg.2.2 i))⟩,
        by rw [hyd]; linarith [hrec.2, sum_zHolder_lincomb_le c₁ c₂ a hf.2.2 hg.2.2]⟩)
    (fun a f hθ ha1 ha2 ih g hf hg ↦ by
      rw [inIntrinsicHolder_iff_mid_gt hθ ha1 ha2] at hf hg ⊢
      simp only [intrinsicHolderSeminorm_eq_mid_gt hθ ha1 ha2]
      have hzd : ∀ i, ZiDeriv i (c₁ • f + c₂ • g) = c₁ • ZiDeriv i f + c₂ • ZiDeriv i g :=
        fun i ↦ deriv0_lincomb _ c₁ c₂ (hf.2.1 i) (hg.2.1 i)
      have hsum := sum_zi_lincomb_le (θ := θ) c₁ c₂ (a - 1) hzd
        fun i ↦ (ih i _ (hf.2.2 i) (hg.2.2 i)).2
      exact ⟨⟨inYHolder_add (inYHolder_smul c₁ hf.1) (inYHolder_smul c₂ hg.1),
        fun i ↦ diff0_lincomb _ c₁ c₂ (hf.2.1 i) (hg.2.1 i),
        fun i ↦ hzd i ▸ (ih i _ (hf.2.2 i) (hg.2.2 i)).1⟩,
        by linarith [yHolder_lincomb_le c₁ c₂ θ a hf.1 hg.1, hsum]⟩)
    (fun a f hmax ihY ihZ g hf hg ↦ by
      rw [inIntrinsicHolder_iff_gt_max hθ0 hmax] at hf hg ⊢
      simp only [intrinsicHolderSeminorm_eq_gt_max hθ0 hmax]
      have hrecY := ihY _ hf.2.1 hg.2.1
      have hyd : YDeriv (c₁ • f + c₂ • g) = c₁ • YDeriv f + c₂ • YDeriv g :=
        deriv0_lincomb expY c₁ c₂ hf.1 hg.1
      have hzd : ∀ i, ZiDeriv i (c₁ • f + c₂ • g) = c₁ • ZiDeriv i f + c₂ • ZiDeriv i g :=
        fun i ↦ deriv0_lincomb _ c₁ c₂ (hf.2.2.1 i) (hg.2.2.1 i)
      have hsum := sum_zi_lincomb_le (θ := θ) c₁ c₂ (a - 1) hzd
        fun i ↦ (ihZ i _ (hf.2.2.2 i) (hg.2.2.2 i)).2
      exact ⟨⟨diff0_lincomb expY c₁ c₂ hf.1 hg.1, hyd ▸ hrecY.1,
        fun i ↦ diff0_lincomb _ c₁ c₂ (hf.2.2.1 i) (hg.2.2.1 i),
        fun i ↦ hzd i ▸ (ihZ i _ (hf.2.2.2 i) (hg.2.2.2 i)).1⟩,
        by rw [hyd]; linarith [hrecY.2, hsum]⟩)
    α u hα0 v hu hv
theorem inIntrinsicHolder_add {u v : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    (hv : InIntrinsicHolder θ α v) : InIntrinsicHolder θ α (u + v) := by
  simpa using (inIntrinsicHolder_lincomb 1 1 hu hv).1
theorem intrinsicHolderSeminorm_add_le {u v : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    (hv : InIntrinsicHolder θ α v) : intrinsicHolderSeminorm θ α (u + v) ≤
      intrinsicHolderSeminorm θ α u + intrinsicHolderSeminorm θ α v := by
  simpa using (inIntrinsicHolder_lincomb 1 1 hu hv).2
theorem inIntrinsicHolder_smul (c : ℝ) {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) :
    InIntrinsicHolder θ α (c • u) := by simpa using (inIntrinsicHolder_lincomb c 0 hu hu).1
theorem intrinsicHolderSeminorm_smul (c : ℝ) {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    : intrinsicHolderSeminorm θ α (c • u) = |c| * intrinsicHolderSeminorm θ α u := by
  have h1 : intrinsicHolderSeminorm θ α (c • u) ≤ |c| * intrinsicHolderSeminorm θ α u := by
    simpa using (inIntrinsicHolder_lincomb c 0 hu hu).2
  by_cases hc : c = 0
  · subst hc; simp only [zero_smul, abs_zero, zero_mul] at h1 ⊢
    exact le_antisymm h1 (intrinsicHolderSeminorm_nonneg _ _ _)
  · have h2 : intrinsicHolderSeminorm θ α (c⁻¹ • (c • u)) ≤
        |c⁻¹| * intrinsicHolderSeminorm θ α (c • u) := by
      simpa using (inIntrinsicHolder_lincomb c⁻¹ 0 (inIntrinsicHolder_smul c hu) hu).2
    rw [inv_smul_smul₀ hc, abs_inv] at h2
    exact le_antisymm h1 ((le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h2)
theorem inIntrinsicHolder_sub {u v : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    (hv : InIntrinsicHolder θ α v) : InIntrinsicHolder θ α (u - v) :=
  sub_eq_add_neg u v ▸ neg_one_smul ℝ v ▸ inIntrinsicHolder_add hu (inIntrinsicHolder_smul (-1) hv)
/-! ### 4. Multi-Indices, Iterated Mixed Derivatives & Intrinsic Taylor Polynomial -/
/-- Length $|\beta| = \sum_{i=1}^d \beta_i$ of a multi-index $\beta \in \mathbb{N}_0^d$. -/
def multiNorm (β : Fin d → ℕ) : ℕ := ∑ i : Fin d, β i
@[simp] theorem multiNorm_apply (β : Fin d → ℕ) : multiNorm β = ∑ i, β i := by rw [multiNorm]
/-- Multi-index factorial $\beta! = \prod_{i=1}^d (\beta_i!)$. -/
def multiFactorial (β : Fin d → ℕ) : ℕ := ∏ i : Fin d, (β i).factorial
@[simp] theorem multiFactorial_apply (β : Fin d → ℕ) :
    multiFactorial β = ∏ i, (β i).factorial := by rw [multiFactorial]
/-- Multi-index monomial $x^\beta = \prod_{i=1}^d x_i^{\beta_i}$ on $\mathbb{R}^d$. -/
def multiPow (x : VecSpace d) (β : Fin d → ℕ) : ℝ := ∏ i : Fin d, (x.ofLp i) ^ β i
@[simp] theorem multiPow_apply (x : VecSpace d) (β : Fin d → ℕ) :
    multiPow x β = ∏ i : Fin d, (x.ofLp i) ^ β i := by rw [multiPow]
/-- Homogeneous degree $\vartheta k + (1 + \vartheta)|\gamma| + |\beta|$. -/
def homDeg (θ : ℝ) (k : ℕ) (γ β : Fin d → ℕ) : ℝ :=
  θ * (k : ℝ) + (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ)
@[simp] theorem homDeg_apply (θ : ℝ) (k : ℕ) (γ β : Fin d → ℕ) :
    homDeg θ k γ β = θ * (k : ℝ) + (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) := by
  rw [homDeg]
/-- Iterated transport Lie derivative $Y^k u$. -/
def iterYDeriv (k : ℕ) (u : PhaseSpace d → ℝ) : PhaseSpace d → ℝ := (YDeriv)^[k] u
@[simp] theorem iterYDeriv_apply (k : ℕ) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    iterYDeriv k u z = (YDeriv)^[k] u z := by rw [iterYDeriv]
/-- Iterated velocity derivative $\partial_v^\beta u = Z_1^{\beta_1}\cdots Z_d^{\beta_d} u$. -/
def partialV (β : Fin d → ℕ) (u : PhaseSpace d → ℝ) : PhaseSpace d → ℝ :=
  (List.finRange d).foldr (fun i f ↦ (ZiDeriv i)^[β i] f) u
@[simp] theorem partialV_apply (β : Fin d → ℕ) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    partialV β u z = (List.finRange d).foldr (fun i f ↦ (ZiDeriv i)^[β i] f) u z := by
  rw [partialV]
/-- Iterated spatial derivative $\partial_x^\gamma u$. -/
def partialX (γ : Fin d → ℕ) (u : PhaseSpace d → ℝ) : PhaseSpace d → ℝ :=
  (List.finRange d).foldr (fun i f ↦ (XiDeriv i)^[γ i] f) u
@[simp] theorem partialX_apply (γ : Fin d → ℕ) (u : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    partialX γ u z = (List.finRange d).foldr (fun i f ↦ (XiDeriv i)^[γ i] f) u z := by
  rw [partialX]
/-- Mixed intrinsic derivative $Y^k \partial_v^\beta \partial_x^\gamma u$. -/
def mixedDeriv (k : ℕ) (γ β : Fin d → ℕ) (u : PhaseSpace d → ℝ) : PhaseSpace d → ℝ :=
  iterYDeriv k (partialV β (partialX γ u))
@[simp] theorem mixedDeriv_apply (k : ℕ) (γ β : Fin d → ℕ) (u : PhaseSpace d → ℝ)
    (z : PhaseSpace d) : mixedDeriv k γ β u z = iterYDeriv k (partialV β (partialX γ u)) z := by
  rw [mixedDeriv]
/-- Intrinsic Taylor polynomial $T_\alpha u(z_0; z)$ of order $\alpha$ around $z_0$. -/
def intrinsicTaylorPoly (θ α : ℝ) (u : PhaseSpace d → ℝ) (z₀ z : PhaseSpace d) : ℝ :=
  if 0 < θ ∧ 0 < α then ∑ k ∈ range (Nat.floor (α / θ) + 1),
    ∑ γ ∈ Fintype.piFinset (fun _ : Fin d ↦ range (Nat.floor (α / (1 + θ)) + 1)),
      ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ range (Nat.floor α + 1)),
        if homDeg θ k γ β < α then
          (mixedDeriv k γ β u z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
            (multiFactorial β : ℝ))) * (z.t - z₀.t) ^ k *
            multiPow (z.x - z₀.x - (z.t - z₀.t) • z₀.v) γ * multiPow (z.v - z₀.v) β else 0 else 0
theorem intrinsicTaylorPoly_def (θ α : ℝ) (u : PhaseSpace d → ℝ) (z₀ z : PhaseSpace d) :
    intrinsicTaylorPoly θ α u z₀ z = if 0 < θ ∧ 0 < α then ∑ k ∈ range (Nat.floor (α / θ) + 1),
      ∑ γ ∈ Fintype.piFinset (fun _ : Fin d ↦ range (Nat.floor (α / (1 + θ)) + 1)),
        ∑ β ∈ Fintype.piFinset (fun _ : Fin d ↦ range (Nat.floor α + 1)),
          if homDeg θ k γ β < α then
            (mixedDeriv k γ β u z₀ / ((k.factorial : ℝ) * (multiFactorial γ : ℝ) *
              (multiFactorial β : ℝ))) * (z.t - z₀.t) ^ k *
              multiPow (z.x - z₀.x - (z.t - z₀.t) • z₀.v) γ * multiPow (z.v - z₀.v) β
          else 0 else 0 := by rw [intrinsicTaylorPoly]
/-! ### 5. Structural Jump-Index and Taylor Examples ($\vartheta = 1/3$ and $\vartheta = 4/3$) -/
private lemma rw_ih {θ : ℝ} (a : ℝ) {b : ℝ} {u : PhaseSpace d → ℝ} (hab : a = b)
    (h : InIntrinsicHolder θ b u) : InIntrinsicHolder θ a u := hab ▸ h
/-- Jump thresholds $0, 1/3, 2/3, 1, 4/3, 5/3$ in $\mathcal{I}(1/3)$. -/
theorem jumpIndexSet_one_third_mem : (0 : ℝ) ∈ jumpIndexSet (1 / 3) ∧
    (1 / 3 : ℝ) ∈ jumpIndexSet (1 / 3) ∧ (2 / 3 : ℝ) ∈ jumpIndexSet (1 / 3) ∧
    (1 : ℝ) ∈ jumpIndexSet (1 / 3) ∧ (4 / 3 : ℝ) ∈ jumpIndexSet (1 / 3) ∧
    (5 / 3 : ℝ) ∈ jumpIndexSet (1 / 3) :=
  ⟨⟨0, 0, by norm_num⟩, ⟨0, 1, by norm_num⟩, ⟨0, 2, by norm_num⟩, ⟨1, 0, by norm_num⟩,
    ⟨1, 1, by norm_num⟩, ⟨1, 2, by norm_num⟩⟩
theorem inIntrinsicHolder_one_third_Ioc_one_third (hα0 : 0 < α) (hα1 : α ≤ 1 / 3)
    (u : PhaseSpace d → ℝ) :
    InIntrinsicHolder (1 / 3) α u ↔ InYHolder (1 / 3) α u ∧ ∀ i : Fin d, InZHolder i α u :=
  inIntrinsicHolder_iff_le_min (by norm_num) hα0 (by norm_num; linarith) u
theorem inIntrinsicHolder_one_third_Ioc_two_thirds (hα1 : 1 / 3 < α) (hα2 : α ≤ 2 / 3)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder (1 / 3) α u) :
    InIntrinsicHolder (1 / 3) (α - 1 / 3) (YDeriv u) ∧ ∀ i : Fin d, InZHolder i α u :=
  ((inIntrinsicHolder_iff_mid_lt (by norm_num) (by norm_num) hα1 (by linarith) u).mp hu).2
theorem inIntrinsicHolder_one_third_Ioc_one (hα1 : 2 / 3 < α) (hα2 : α ≤ 1)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder (1 / 3) α u) :
    InIntrinsicHolder (1 / 3) (α - 1 / 3) (YDeriv u) ∧
      InIntrinsicHolder (1 / 3) (α - 2 / 3) (iterYDeriv 2 u) :=
  let h1 := ((inIntrinsicHolder_iff_mid_lt (by norm_num) (by norm_num)
    (by linarith) hα2 u).mp hu).2.1
  ⟨h1, rw_ih (α - 2 / 3) (by ring) ((inIntrinsicHolder_iff_mid_lt (by norm_num) (by norm_num)
    (by linarith) (by linarith) (YDeriv u)).mp h1).2.1⟩
theorem inIntrinsicHolder_one_third_Ioc_four_thirds (hα1 : 1 < α) (hα2 : α ≤ 4 / 3)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder (1 / 3) α u) :
    (∀ i : Fin d, InIntrinsicHolder (1 / 3) (α - 1) (ZiDeriv i u)) ∧
      InIntrinsicHolder (1 / 3) (α - 1 / 3) (YDeriv u) ∧
      InIntrinsicHolder (1 / 3) (α - 2 / 3) (iterYDeriv 2 u) ∧
      InIntrinsicHolder (1 / 3) (α - 1) (iterYDeriv 3 u) :=
  let h1 := ((inIntrinsicHolder_iff_gt_max (by norm_num) (by norm_num; linarith) u).mp hu).2
  let h2 := inIntrinsicHolder_one_third_Ioc_one (by linarith) (by linarith) h1.1
  ⟨h1.2.2, h1.1, rw_ih (α - 2 / 3) (by ring) h2.1,
    by simpa only [iterYDeriv, Function.iterate_succ_apply] using rw_ih (α - 1) (by ring) h2.2⟩
theorem inIntrinsicHolder_one_third_Ioc_five_thirds (hα1 : 4 / 3 < α) (hα2 : α ≤ 5 / 3)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder (1 / 3) α u) :
    InIntrinsicHolder (1 / 3) (α - 4 / 3) (iterYDeriv 4 u) ∧
      (∀ i : Fin d, InIntrinsicHolder (1 / 3) (α - 1) (ZiDeriv i u)) ∧
      (∀ i : Fin d, InIntrinsicHolder (1 / 3) (α - 4 / 3) (ZiDeriv i (YDeriv u))) ∧
      (∀ i : Fin d, InIntrinsicHolder (1 / 3) (α - 4 / 3) (YDeriv (ZiDeriv i u))) :=
  let h1 := ((inIntrinsicHolder_iff_gt_max (by norm_num) (by norm_num; linarith) u).mp hu).2
  let hy := inIntrinsicHolder_one_third_Ioc_four_thirds (by linarith) (by linarith) h1.1
  ⟨by rw [iterYDeriv, Function.iterate_succ_apply']; exact rw_ih (α - 4 / 3) (by ring) hy.2.2.2,
    h1.2.2, fun i ↦ rw_ih (α - 4 / 3) (by ring) (hy.1 i), fun i ↦ rw_ih (α - 4 / 3) (by ring)
      ((inIntrinsicHolder_iff_mid_lt (by norm_num) (by norm_num)
        (by linarith) (by linarith) (ZiDeriv i u)).mp (h1.2.2 i)).2.1⟩
/-- Jump thresholds $0, 1, 4/3, 2, 7/3, 8/3$ in $\mathcal{I}(4/3)$. -/
theorem jumpIndexSet_four_thirds_mem : (0 : ℝ) ∈ jumpIndexSet (4 / 3) ∧
    (1 : ℝ) ∈ jumpIndexSet (4 / 3) ∧ (4 / 3 : ℝ) ∈ jumpIndexSet (4 / 3) ∧
    (2 : ℝ) ∈ jumpIndexSet (4 / 3) ∧ (7 / 3 : ℝ) ∈ jumpIndexSet (4 / 3) ∧
    (8 / 3 : ℝ) ∈ jumpIndexSet (4 / 3) :=
  ⟨⟨0, 0, by norm_num⟩, ⟨1, 0, by norm_num⟩, ⟨0, 1, by norm_num⟩, ⟨2, 0, by norm_num⟩,
    ⟨1, 1, by norm_num⟩, ⟨0, 2, by norm_num⟩⟩
theorem inIntrinsicHolder_four_thirds_Ioc_one (hα0 : 0 < α) (hα1 : α ≤ 1) (u : PhaseSpace d → ℝ) :
    InIntrinsicHolder (4 / 3) α u ↔ InYHolder (4 / 3) α u ∧ ∀ i : Fin d, InZHolder i α u :=
  inIntrinsicHolder_iff_le_min (by norm_num) hα0 (by norm_num; exact hα1) u
theorem inIntrinsicHolder_four_thirds_Ioc_four_thirds (hα1 : 1 < α) (hα2 : α ≤ 4 / 3)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder (4 / 3) α u) :
    (∀ i : Fin d, InIntrinsicHolder (4 / 3) (α - 1) (ZiDeriv i u)) ∧ InYHolder (4 / 3) α u :=
  let h := (inIntrinsicHolder_iff_mid_gt (by norm_num) hα1 hα2 u).mp hu; ⟨h.2.2, h.1⟩
private lemma four_thirds_gt (hα1 : 4 / 3 < α) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder (4 / 3) α u) :
    InIntrinsicHolder (4 / 3) (α - 4 / 3) (YDeriv u) ∧
      ∀ i : Fin d, InIntrinsicHolder (4 / 3) (α - 1) (ZiDeriv i u) :=
  let h := ((inIntrinsicHolder_iff_gt_max (by norm_num) (by norm_num; linarith) u).mp hu).2
  ⟨h.1, h.2.2⟩
theorem inIntrinsicHolder_four_thirds_Ioc_two (hα1 : 4 / 3 < α) (_hα2 : α ≤ 2)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder (4 / 3) α u) :
    InIntrinsicHolder (4 / 3) (α - 4 / 3) (YDeriv u) ∧
      ∀ i : Fin d, InIntrinsicHolder (4 / 3) (α - 1) (ZiDeriv i u) := four_thirds_gt hα1 hu
theorem inIntrinsicHolder_four_thirds_Ioc_seven_thirds (hα1 : 2 < α) (hα2 : α ≤ 7 / 3)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder (4 / 3) α u) :
    (∀ i j : Fin d, InIntrinsicHolder (4 / 3) (α - 2) (ZiDeriv i (ZiDeriv j u))) ∧
      (∀ i : Fin d, InYHolder (4 / 3) (α - 1) (ZiDeriv i u)) ∧
      InIntrinsicHolder (4 / 3) (α - 4 / 3) (YDeriv u) :=
  let h1 := four_thirds_gt (by norm_num at *; linarith) hu
  let h2 i := inIntrinsicHolder_four_thirds_Ioc_four_thirds (by linarith) (by linarith) (h1.2 i)
  ⟨fun i j ↦ rw_ih (α - 2) (by ring) ((h2 j).1 i), fun i ↦ (h2 i).2, h1.1⟩
theorem inIntrinsicHolder_four_thirds_Ioc_eight_thirds (hα1 : 7 / 3 < α) (hα2 : α ≤ 8 / 3)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder (4 / 3) α u) :
    (∀ i : Fin d, InIntrinsicHolder (4 / 3) (α - 7 / 3) (ZiDeriv i (YDeriv u))) ∧
      (∀ i : Fin d, InIntrinsicHolder (4 / 3) (α - 7 / 3) (YDeriv (ZiDeriv i u))) ∧
      InIntrinsicHolder (4 / 3) (α - 4 / 3) (YDeriv u) ∧
      ∀ i j : Fin d, InIntrinsicHolder (4 / 3) (α - 2) (ZiDeriv i (ZiDeriv j u)) :=
  let h1 := four_thirds_gt (by linarith) hu; let h2 i := four_thirds_gt (by linarith) (h1.2 i)
  ⟨fun i ↦ rw_ih (α - 7 / 3) (by ring)
      ((inIntrinsicHolder_four_thirds_Ioc_four_thirds (by linarith) (by linarith) h1.1).1 i),
    fun i ↦ rw_ih (α - 7 / 3) (by ring) (h2 i).1, h1.1,
    fun i j ↦ rw_ih (α - 2) (by ring) ((h2 j).2 i)⟩
private lemma sum_piFinset_finOne {M : ℕ} (g : (Fin 1 → ℕ) → ℝ) :
    (∑ f ∈ Fintype.piFinset (fun _ : Fin 1 ↦ range M), g f) = ∑ n ∈ range M, g (fun _ ↦ n) :=
  sum_bij (fun f _ ↦ f 0) (fun _ hf ↦ (Fintype.mem_piFinset.mp hf) 0)
    (fun _ _ _ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
    (fun n hn ↦ ⟨fun _ ↦ n, Fintype.mem_piFinset.mpr fun i ↦ by fin_cases i; exact hn, rfl⟩)
    (fun _ _ ↦ congrArg g (funext fun i ↦ by fin_cases i; rfl))
private lemma taylor43_expand (α : ℝ) (hα0 : 0 < α) (hα8 : α ≤ 8 / 3)
    (u : PhaseSpace 1 → ℝ) (z₀ z : PhaseSpace 1) :
    intrinsicTaylorPoly (4 / 3) α u z₀ z =
      u z₀ + (if (1 : ℝ) < α then ZiDeriv 0 u z₀ * (z.v.ofLp 0 - z₀.v.ofLp 0) else 0) +
      (if (4 / 3 : ℝ) < α then YDeriv u z₀ * (z.t - z₀.t) else 0) +
      (if (2 : ℝ) < α then
        (1 / 2 : ℝ) * ((ZiDeriv 0)^[2] u z₀) * (z.v.ofLp 0 - z₀.v.ofLp 0) ^ 2 else 0) +
      (if (7 / 3 : ℝ) < α then
        XiDeriv 0 u z₀ * (z.x.ofLp 0 - z₀.x.ofLp 0 - (z.t - z₀.t) * z₀.v.ofLp 0) +
          YDeriv (ZiDeriv 0 u) z₀ * (z.t - z₀.t) * (z.v.ofLp 0 - z₀.v.ofLp 0) else 0) := by
  have hext : ∀ {M N : ℕ} (hMN : M ≤ N) (g : ℕ → ℝ),
      (∀ n, M ≤ n → g n = 0) → (∑ n ∈ range M, g n) = ∑ n ∈ range N, g n :=
    fun hMN g hg ↦ sum_subset (range_mono hMN) fun n _ hn ↦ hg n (not_lt.mp (mem_range.not.mp hn))
  have hcut : ∀ (c : ℝ) (n k g b : ℕ), 0 < c → Nat.floor (α / c) + 1 ≤ n →
      (c * n : ℝ) ≤ (4 / 3) * k + (1 + 4 / 3) * g + b → ∀ {x : ℝ},
      (if homDeg (4 / 3) k (fun _ : Fin 1 ↦ g) (fun _ : Fin 1 ↦ b) < α then x else 0) = 0 := by
    intro c n k g b hc hn hcn x; rw [ite_eq_right_iff]; intro hlt
    have hn' : (Nat.floor (α / c) : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have := (div_lt_iff₀' hc).mp (lt_of_lt_of_le (Nat.lt_floor_add_one _) hn')
    simp only [homDeg, multiNorm, Finset.univ_unique, Fin.default_eq_zero, sum_singleton] at hlt
    linarith
  have hfl : ∀ {x : ℝ} {n : ℕ}, 0 ≤ x → x < n → Nat.floor x + 1 ≤ n :=
    fun hx0 hxn ↦ Nat.succ_le_of_lt ((Nat.floor_lt hx0).mpr hxn)
  have h2 : Nat.floor (α / (1 + 4 / 3)) + 1 ≤ 2 :=
    hfl (by positivity) (by rw [div_lt_iff₀ (by norm_num)]; linarith)
  rw [intrinsicTaylorPoly, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by norm_num, hα0⟩)]
  simp only [sum_piFinset_finOne]
  rw [hext (hfl (by positivity) (by rw [div_lt_iff₀ (by norm_num)]; linarith : α / (4 / 3) < 3)) _
      (fun k hk ↦ sum_eq_zero fun g _ ↦ sum_eq_zero fun b _ ↦
        hcut (4 / 3) k k g b (by norm_num) hk
          (by have := Nat.cast_nonneg (α := ℝ) g; have := Nat.cast_nonneg (α := ℝ) b; linarith))]
  conv_lhs =>
    arg 2; ext k
    rw [hext h2 _ fun g hg ↦ sum_eq_zero fun b _ ↦ hcut (1 + 4 / 3) g k g b (by norm_num) hg
      (by have := Nat.cast_nonneg (α := ℝ) g; have := Nat.cast_nonneg (α := ℝ) b; linarith)]
    arg 2; ext g
    rw [hext (hfl hα0.le (by linarith : α < 3)) _ fun b hb ↦ hcut 1 b k g b zero_lt_one
      (by simpa using hb) (by have := Nat.cast_nonneg (α := ℝ) b; linarith)]
  simp only [sum_range_succ, sum_range_zero, zero_add, homDeg, multiNorm, multiFactorial, multiPow,
    mixedDeriv, iterYDeriv, partialV, partialX, List.finRange_succ, List.finRange_zero,
    List.foldr_cons, Finset.univ_unique, Fin.default_eq_zero, sum_singleton, Finset.prod_singleton,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Function.iterate_zero, Function.iterate_one, id_eq, pow_zero, pow_one]
  norm_num
  have hge (c : ℝ) (hc : 8 / 3 ≤ c := by norm_num) : ¬ c < α := not_lt.mpr (le_trans hα8 hc)
  simp only [hα0, hge (8 / 3), hge (10 / 3), hge (11 / 3), hge (13 / 3), hge (14 / 3),
    hge 5, hge (17 / 3), hge 6, hge 7, ↓reduceIte]
  by_cases h1 : (1 : ℝ) < α <;> by_cases h4 : (4 / 3 : ℝ) < α <;>
    by_cases h2 : (2 : ℝ) < α <;> by_cases h7 : (7 / 3 : ℝ) < α <;>
    simp only [h1, h4, h2, h7, ↓reduceIte] <;> ring
theorem intrinsicTaylorPoly_four_thirds_one_Ioc_one (hα0 : 0 < α) (hα1 : α ≤ 1)
    (u : PhaseSpace 1 → ℝ) (z₀ z : PhaseSpace 1) :
    intrinsicTaylorPoly (4 / 3) α u z₀ z = intrinsicTaylorPoly (4 / 3) 1 u z₀ z ∧
      intrinsicTaylorPoly (4 / 3) 1 u z₀ z = u z₀ := by
  rw [taylor43_expand α hα0 (by linarith), taylor43_expand 1 zero_lt_one (by norm_num)]
  simp only [not_lt.mpr hα1, not_lt.mpr (by linarith : α ≤ 4 / 3),
    not_lt.mpr (by linarith : α ≤ 2), not_lt.mpr (by linarith : α ≤ 7 / 3), ↓reduceIte]; norm_num
theorem intrinsicTaylorPoly_four_thirds_one_Ioc_four_thirds (hα1 : 1 < α) (hα2 : α ≤ 4 / 3)
    (u : PhaseSpace 1 → ℝ) (z₀ z : PhaseSpace 1) :
    intrinsicTaylorPoly (4 / 3) α u z₀ z = intrinsicTaylorPoly (4 / 3) (4 / 3) u z₀ z ∧
      intrinsicTaylorPoly (4 / 3) (4 / 3) u z₀ z =
        intrinsicTaylorPoly (4 / 3) 1 u z₀ z + ZiDeriv 0 u z₀ * (z.v.ofLp 0 - z₀.v.ofLp 0) := by
  rw [taylor43_expand α (by linarith) (by linarith), taylor43_expand 1 zero_lt_one (by norm_num),
    taylor43_expand (4 / 3) (by norm_num) (by norm_num)]
  simp only [hα1, not_lt.mpr hα2, not_lt.mpr (by linarith : α ≤ 2),
    not_lt.mpr (by linarith : α ≤ 7 / 3), ↓reduceIte]; norm_num
theorem intrinsicTaylorPoly_four_thirds_one_Ioc_two (hα1 : 4 / 3 < α) (hα2 : α ≤ 2)
    (u : PhaseSpace 1 → ℝ) (z₀ z : PhaseSpace 1) :
    intrinsicTaylorPoly (4 / 3) α u z₀ z = intrinsicTaylorPoly (4 / 3) 2 u z₀ z ∧
      intrinsicTaylorPoly (4 / 3) 2 u z₀ z =
        intrinsicTaylorPoly (4 / 3) (4 / 3) u z₀ z + YDeriv u z₀ * (z.t - z₀.t) := by
  rw [taylor43_expand α (by linarith) (by linarith), taylor43_expand 2 (by norm_num) (by norm_num),
    taylor43_expand (4 / 3) (by norm_num) (by norm_num)]
  simp only [(by linarith : (1 : ℝ) < α), hα1, not_lt.mpr hα2,
    not_lt.mpr (by linarith : α ≤ 7 / 3), ↓reduceIte]; norm_num
theorem intrinsicTaylorPoly_four_thirds_one_Ioc_seven_thirds (hα1 : 2 < α) (hα2 : α ≤ 7 / 3)
    (u : PhaseSpace 1 → ℝ) (z₀ z : PhaseSpace 1) :
    intrinsicTaylorPoly (4 / 3) α u z₀ z = intrinsicTaylorPoly (4 / 3) (7 / 3) u z₀ z ∧
      intrinsicTaylorPoly (4 / 3) (7 / 3) u z₀ z =
        intrinsicTaylorPoly (4 / 3) 2 u z₀ z +
          (1 / 2 : ℝ) * ((ZiDeriv 0)^[2] u z₀) * (z.v.ofLp 0 - z₀.v.ofLp 0) ^ 2 := by
  rw [taylor43_expand α (by linarith) (by linarith), taylor43_expand 2 (by norm_num) (by norm_num),
    taylor43_expand (7 / 3) (by norm_num) (by norm_num)]
  simp only [(by linarith : (1 : ℝ) < α), (by linarith : (4 / 3 : ℝ) < α), hα1,
    not_lt.mpr hα2, ↓reduceIte]; norm_num
theorem intrinsicTaylorPoly_four_thirds_one_Ioc_eight_thirds (hα1 : 7 / 3 < α) (hα2 : α ≤ 8 / 3)
    (u : PhaseSpace 1 → ℝ) (z₀ z : PhaseSpace 1) :
    intrinsicTaylorPoly (4 / 3) α u z₀ z =
      intrinsicTaylorPoly (4 / 3) (7 / 3) u z₀ z +
        XiDeriv 0 u z₀ * (z.x.ofLp 0 - z₀.x.ofLp 0 - (z.t - z₀.t) * z₀.v.ofLp 0) +
        YDeriv (ZiDeriv 0 u) z₀ * (z.t - z₀.t) * (z.v.ofLp 0 - z₀.v.ofLp 0) := by
  rw [taylor43_expand α (by linarith) hα2, taylor43_expand (7 / 3) (by norm_num) (by norm_num)]
  simp only [(by linarith : (1 : ℝ) < α), (by linarith : (4 / 3 : ℝ) < α),
    (by linarith : (2 : ℝ) < α), hα1, ↓reduceIte]; norm_num; ring
end Papers.arxiv_2309_16350
