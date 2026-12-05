module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Jenei, "Densification in classes of
   involutive commutative residuated lattices", arXiv:2312.05845,
   https://arxiv.org/abs/2312.05845. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2312.05845/README.md.
-/

public import Papers.arxiv_2312_05845.BunchChainCarrier

import Mathlib.Algebra.Order.Group.Defs

/-!
# Involutive $\mathrm{FL}_e$-Chain Operations and Equivalences `(II)–(III)`

This module completes Section 3, Theorem 3.1(B) (`BUNCH_X` item `(B)`, lines 783–868) and the
operation equivalence proofs `(II)–(III)` (lines 1121–1299) of Sándor Jenei, *"Densification in
classes of involutive commutative residuated lattices"* (`arXiv:2312.05845`), building on the
layered chain carrier and linear order from `BunchChainCarrier`.

## Main declarations

- `instMulChainCarrier`, `instOneChainCarrier`, `chainResCompl`, `instHImpChainCarrier`:
  monoidal multiplication, identity, residual complement, and residuation on `ChainCarrier ℬ`.
- `layerMul`, `jenReprMul`, `jenReprResCompl`, `mul_eq_jenReprMul`, `chainResCompl_eq_jenRepr`:
  direct-system layer multiplication $\cdot_u$, complementation, and equivalences `(II)–(III)`.
- `instCommMonoidChainCarrier`, `instCommResiduatedLatticeChainCarrier`,
  `instFLeAlgebraChainCarrier`, `instIsLinearFLeChainCarrier`, `instIsInvolutiveFLeChainCarrier`:
  involutive $\mathrm{FL}_e$-chain structure on `ChainCarrier ℬ`.
- `isOddFLe_chainCarrier_iff`, `isEvenFLe_chainCarrier_iff`, `falsum_mul_falsum_eq_iff`,
  `isOddOrEvenFLe_chainCarrier`: type classification via `ℬ.part ⊥`.

## Source correspondence

- `IULfp_SSC.tex` (Section 3, lines 783–868 and 1121–1299):
  - `instMulChainCarrier`, `instHImpChainCarrier`, `chainResCompl`, `instOneChainCarrier`,
    `falsum` (`szorzatJOL`–`tLESZaz`, lines 783–849).
  - Type classification (lines 863–866).
  - Equivalence proofs `(II)–(III)` (`regiKOMP`, lines 1121–1299).
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

universe u v

section OperationsAndEquivalencesIIAndIII

variable {ℬ : BunchOfLayerGroups.{u, v}}

theorem mul_mem_H_of_diff {x y : ChainCarrier ℬ}
    (hne : x.1 ≠ y.1) (hu : ℬ.part (max x.1 y.1) = .I)
    (hdot : (x.1 = max x.1 y.1 ∧ x.2.IsDot) ∨ (y.1 = max x.1 y.1 ∧ y.2.IsDot)) :
    zeta (le_max_left x.1 y.1) x.2 * zeta (le_max_right x.1 y.1) y.2 ∈
      ℬ.H (max x.1 y.1) hu := by
  rcases hdot with ⟨hxw, hxdot⟩ | ⟨hyw, hydot⟩
  · have hlt : y.1 < max x.1 y.1 :=
      lt_of_le_of_ne (le_max_right x.1 y.1) (fun h ↦ hne (hxw.trans h.symm))
    exact Subgroup.mul_mem _ (zeta_mem_H_of_le_of_isDot _ hu hxdot)
      (zeta_mem_H_of_lt hlt hu y.2)
  · have hlt : x.1 < max x.1 y.1 :=
      lt_of_le_of_ne (le_max_left x.1 y.1) (fun h ↦ hne (h.trans hyw.symm))
    exact Subgroup.mul_mem _ (zeta_mem_H_of_lt hlt hu x.2)
      (zeta_mem_H_of_le_of_isDot _ hu hydot)

/-- Chain multiplication on `ChainCarrier ℬ` defined directly from layer transitions and
subgroup-doubling conditions. -/
noncomputable instance instMulChainCarrier (ℬ : BunchOfLayerGroups.{u, v}) :
    Mul (ChainCarrier ℬ) where
  mul x y := by
    classical
    let uv := max x.1 y.1
    let z := zeta (le_max_left x.1 y.1) x.2 * zeta (le_max_right x.1 y.1) y.2
    exact if h1 : x.1 ≠ y.1 ∧ ∃ hu : ℬ.part uv = .I,
        (x.1 = uv ∧ x.2.IsDot) ∨ (y.1 = uv ∧ y.2.IsDot) then
      ⟨uv, .dot h1.2.choose ⟨z, mul_mem_H_of_diff h1.1 h1.2.choose h1.2.choose_spec⟩⟩
    else if h2 : x.1 = y.1 ∧ ∃ hu : ℬ.part uv = .I, (z ∈ ℬ.H uv hu) ∧
        ¬ ((x.2.IsGrp ∧ zeta (le_max_left x.1 y.1) x.2 ∈ ℬ.H uv hu) ∧
           (y.2.IsGrp ∧ zeta (le_max_right x.1 y.1) y.2 ∈ ℬ.H uv hu)) then
      ⟨uv, .dot h2.2.choose ⟨z, h2.2.choose_spec.1⟩⟩
    else
      ⟨uv, .grp z⟩

/-- The monoidal identity $1 = \langle \bot, 1_{\bot} \rangle$ of `ChainCarrier ℬ`. -/
instance instOneChainCarrier (ℬ : BunchOfLayerGroups.{u, v}) : One (ChainCarrier ℬ) :=
  ⟨⟨⊥, .grp 1⟩⟩

/-- Residual complement on `ChainCarrier ℬ`. -/
noncomputable def chainResCompl (x : ChainCarrier ℬ) : ChainCarrier ℬ := by
  classical
  let z := zeta (le_refl x.1) x.2
  exact if hI : ∃ hu : ℬ.part x.1 = .I, x.2.IsGrp ∧ z ∈ ℬ.H x.1 hu then
    ⟨x.1, .dot hI.choose ⟨z⁻¹, Subgroup.inv_mem _ hI.choose_spec.2⟩⟩
  else if _ : ℬ.part x.1 = .J ∧ x.2.IsGrp then
    ⟨x.1, .grp (lowerNeighbor (z⁻¹))⟩
  else
    ⟨x.1, .grp (z⁻¹)⟩

/-- Residual implication $x \to y := (x \cdot y')'$ on `ChainCarrier ℬ`. -/
noncomputable instance instHImpChainCarrier (ℬ : BunchOfLayerGroups.{u, v}) :
    HImp (ChainCarrier ℬ) where
  himp x y := chainResCompl (x * chainResCompl y)

namespace ChainCarrier

@[simp] theorem one_eq : (1 : ChainCarrier ℬ) = ⟨⊥, .grp 1⟩ := rfl
@[simp] theorem one_fst : (1 : ChainCarrier ℬ).1 = ⊥ := rfl
@[simp] theorem one_snd : (1 : ChainCarrier ℬ).2 = .grp 1 := rfl

@[simp] theorem mul_fst (x y : ChainCarrier ℬ) : (x * y).1 = max x.1 y.1 := by
  classical dsimp only [HMul.hMul, Mul.mul]; split_ifs <;> rfl

private lemma mul_eq_sigma (x y : ChainCarrier ℬ) :
    ∃ e : LayerElem ℬ (max x.1 y.1), x * y = ⟨max x.1 y.1, e⟩ ∧
      e.gamma = zeta (le_max_left x.1 y.1) x.2 * zeta (le_max_right x.1 y.1) y.2 := by
  classical
  dsimp only [HMul.hMul, Mul.mul]; split_ifs <;> exact ⟨_, rfl, rfl⟩

@[simp] theorem zeta_mul (x y : ChainCarrier ℬ) {w : ℬ.κ} (hw : max x.1 y.1 ≤ w) :
    zeta (show (x * y).1 ≤ w from (mul_fst x y).le.trans hw) (x * y).2 =
      zeta ((le_max_left x.1 y.1).trans hw) x.2 *
        zeta ((le_max_right x.1 y.1).trans hw) y.2 := by
  rcases mul_eq_sigma x y with ⟨e, he, hγ⟩
  have hsub : ∀ (p : ChainCarrier ℬ) (hp : p = ⟨max x.1 y.1, e⟩) (hle : p.1 ≤ w),
      zeta hle p.2 = zeta ((le_max_left x.1 y.1).trans hw) x.2 *
        zeta ((le_max_right x.1 y.1).trans hw) y.2 := by
    rintro p rfl hle; change ℬ.tr hle e.gamma = _; rw [hγ, map_mul, tr_zeta, tr_zeta]
  exact hsub _ he _

@[simp] theorem chainResCompl_fst (x : ChainCarrier ℬ) : (chainResCompl x).1 = x.1 := by
  classical dsimp only [chainResCompl]; split_ifs <;> rfl

@[simp] theorem himp_fst (x y : ChainCarrier ℬ) : (x ⇨ y).1 = max x.1 y.1 := by
  change (chainResCompl (x * chainResCompl y)).1 = max x.1 y.1
  rw [chainResCompl_fst, mul_fst, chainResCompl_fst]

end ChainCarrier

/-- Layer multiplication $\bigcdot_w$ on $L_w$ from the earlier direct-system representation. -/
noncomputable def layerMul {w : ℬ.κ} (x y : LayerElem ℬ w) : LayerElem ℬ w := by
  classical
  exact if h : ∃ hw : ℬ.part w = .I,
      (x.gamma * y.gamma ∈ ℬ.H w hw) ∧
      ¬ ((x.IsGrp ∧ x.gamma ∈ ℬ.H w hw) ∧ (y.IsGrp ∧ y.gamma ∈ ℬ.H w hw)) then
    .dot h.choose ⟨x.gamma * y.gamma, h.choose_spec.1⟩
  else
    .grp (x.gamma * y.gamma)

@[simp] theorem gamma_layerMul {w : ℬ.κ} (x y : LayerElem ℬ w) :
    (layerMul x y).gamma = x.gamma * y.gamma := by
  classical dsimp only [layerMul]; split_ifs <;> rfl

theorem isDot_layerMul_iff {w : ℬ.κ} (x y : LayerElem ℬ w) :
    (layerMul x y).IsDot ↔ ∃ hw : ℬ.part w = .I, (x.gamma * y.gamma ∈ ℬ.H w hw) ∧
      ¬ ((x.IsGrp ∧ x.gamma ∈ ℬ.H w hw) ∧ (y.IsGrp ∧ y.gamma ∈ ℬ.H w hw)) := by
  classical
  simp only [layerMul]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ trivial⟩
  · exact ⟨fun hf ↦ absurd hf (LayerElem.not_isDot_grp _), fun ht ↦ absurd ht h⟩

/-- Same-layer multiplication lifted to `ChainCarrier ℬ`. -/
noncomputable def sameLayerMul (x y : ChainCarrier ℬ) (h : x.1 = y.1) : ChainCarrier ℬ :=
  ⟨y.1, layerMul (h ▸ x.2) y.2⟩

/-- Multiplication on `ChainCarrier ℬ` defined via $\rho_{uv}(x) \bigcdot_{uv} \rho_{uv}(y)$. -/
noncomputable def jenReprMul (x y : ChainCarrier ℬ) : ChainCarrier ℬ :=
  let w := max x.1 y.1
  sameLayerMul (rho w x) (rho w y)
    ((rho_fst_of_le (le_max_left x.1 y.1)).trans (rho_fst_of_le (le_max_right x.1 y.1)).symm)

theorem jenReprMul_eq_layerMul (x y : ChainCarrier ℬ) :
    jenReprMul x y =
      ⟨max x.1 y.1, layerMul (rhoLayer x (le_max_left x.1 y.1))
        (rhoLayer y (le_max_right x.1 y.1))⟩ := by
  simp only [jenReprMul, sameLayerMul]
  have hx := rho_eq_mk_rhoLayer x (le_max_left x.1 y.1)
  have hy := rho_eq_mk_rhoLayer y (le_max_right x.1 y.1)
  have h1 : ∀ {a b : ChainCarrier ℬ}
      (_ : a = ⟨max x.1 y.1, rhoLayer x (le_max_left x.1 y.1)⟩)
      (_ : b = ⟨max x.1 y.1, rhoLayer y (le_max_right x.1 y.1)⟩)
      (hab : a.1 = b.1),
      (⟨b.1, layerMul (hab ▸ a.2) b.2⟩ : ChainCarrier ℬ) =
        ⟨max x.1 y.1, layerMul (rhoLayer x (le_max_left x.1 y.1))
          (rhoLayer y (le_max_right x.1 y.1))⟩ := by
    intro a b ha' hb' hab; subst ha' hb'; rfl
  exact h1 hx hy _

private lemma isDot_mul_iff_of_lt {a b : ChainCarrier ℬ} {w : ℬ.κ}
    (hlt : a.1 < b.1) (haw : a.1 ≤ w) (hbw : b.1 = w) :
    (∃ _ : ℬ.part w = .I, b.2.IsDot) ↔
      ∃ hu : ℬ.part w = .I,
        (zeta haw a.2 * zeta hbw.le b.2 ∈ ℬ.H w hu) ∧
        ¬ (((rhoLayer a haw).IsGrp ∧ zeta haw a.2 ∈ ℬ.H w hu) ∧
           ((rhoLayer b hbw.le).IsGrp ∧ zeta hbw.le b.2 ∈ ℬ.H w hu)) := by
  have halt : a.1 < w := hbw ▸ hlt
  have hnotlt : ¬ b.1 < w := not_lt_of_ge hbw.ge
  constructor
  · rintro ⟨hu, hbdot⟩
    refine ⟨hu, Subgroup.mul_mem _ (zeta_mem_H_of_lt halt hu a.2)
      (zeta_mem_H_of_le_of_isDot hbw.le hu hbdot), ?_⟩
    rintro ⟨_, ⟨hbg, _⟩⟩
    rw [isGrp_rhoLayer_iff, or_iff_right hnotlt] at hbg
    exact (LayerElem.not_isDot_iff_isGrp.mpr hbg) hbdot
  · rintro ⟨hu, hmem, hnot⟩
    refine ⟨hu, ?_⟩
    have haH := zeta_mem_H_of_lt halt hu a.2
    have hbH := (Subgroup.mul_mem_cancel_left _ haH).mp hmem
    by_contra hbdot
    exact hnot ⟨⟨(isGrp_rhoLayer_iff _ _).mpr (Or.inl halt), haH⟩,
      ⟨(isGrp_rhoLayer_iff _ _).mpr (Or.inr (LayerElem.not_isDot_iff_isGrp.mp hbdot)), hbH⟩⟩

private lemma mul_isDot_of_ne (x y : ChainCarrier ℬ) (hne : x.1 ≠ y.1) :
    (x * y).2.IsDot ↔ ∃ _ : ℬ.part (max x.1 y.1) = .I,
      (x.1 = max x.1 y.1 ∧ x.2.IsDot) ∨ (y.1 = max x.1 y.1 ∧ y.2.IsDot) := by
  classical
  suffices h : ∃ e : LayerElem ℬ (max x.1 y.1), x * y = ⟨max x.1 y.1, e⟩ ∧
      (e.IsDot ↔ ∃ _ : ℬ.part (max x.1 y.1) = .I,
        (x.1 = max x.1 y.1 ∧ x.2.IsDot) ∨ (y.1 = max x.1 y.1 ∧ y.2.IsDot)) by
    rcases h with ⟨e, he, heiff⟩; rw [he]; exact heiff
  dsimp only [HMul.hMul, Mul.mul]; split_ifs with h1 h2
  · exact ⟨_, rfl, ⟨fun _ ↦ h1.2, fun _ ↦ trivial⟩⟩
  · exact absurd h2.1 hne
  · exact ⟨_, rfl, ⟨fun hd ↦ absurd hd (LayerElem.not_isDot_grp _), fun h ↦ absurd ⟨hne, h⟩ h1⟩⟩

private lemma mul_isDot_of_eq (x y : ChainCarrier ℬ) (heq : x.1 = y.1) :
    (x * y).2.IsDot ↔ ∃ hu : ℬ.part (max x.1 y.1) = .I,
      (zeta (le_max_left x.1 y.1) x.2 * zeta (le_max_right x.1 y.1) y.2 ∈
        ℬ.H (max x.1 y.1) hu) ∧
      ¬ ((x.2.IsGrp ∧ zeta (le_max_left x.1 y.1) x.2 ∈ ℬ.H (max x.1 y.1) hu) ∧
         (y.2.IsGrp ∧ zeta (le_max_right x.1 y.1) y.2 ∈ ℬ.H (max x.1 y.1) hu)) := by
  classical
  suffices h : ∃ e : LayerElem ℬ (max x.1 y.1), x * y = ⟨max x.1 y.1, e⟩ ∧
      (e.IsDot ↔ ∃ hu : ℬ.part (max x.1 y.1) = .I,
        (zeta (le_max_left x.1 y.1) x.2 * zeta (le_max_right x.1 y.1) y.2 ∈
          ℬ.H (max x.1 y.1) hu) ∧
        ¬ ((x.2.IsGrp ∧ zeta (le_max_left x.1 y.1) x.2 ∈ ℬ.H (max x.1 y.1) hu) ∧
           (y.2.IsGrp ∧ zeta (le_max_right x.1 y.1) y.2 ∈ ℬ.H (max x.1 y.1) hu))) by
    rcases h with ⟨e, he, heiff⟩; rw [he]; exact heiff
  dsimp only [HMul.hMul, Mul.mul]; split_ifs with h1 h2
  · exact absurd heq h1.1
  · exact ⟨_, rfl, ⟨fun _ ↦ h2.2, fun _ ↦ trivial⟩⟩
  · exact ⟨_, rfl, ⟨fun hd ↦ absurd hd (LayerElem.not_isDot_grp _), fun h ↦ absurd ⟨heq, h⟩ h2⟩⟩

/-- Equivalence `(II)`: `x * y` coincides with `jenReprMul x y`. -/
theorem mul_eq_jenReprMul (x y : ChainCarrier ℬ) : x * y = jenReprMul x y := by
  rcases ChainCarrier.mul_eq_sigma x y with ⟨e, hxy, hγ⟩
  rw [jenReprMul_eq_layerMul, hxy]
  refine congrArg (Sigma.mk _) (LayerElem.ext_iff.mpr ⟨by simp [hγ], ?_⟩)
  have hdot : (x * y).2.IsDot ↔ e.IsDot := by rw [hxy]
  rw [← hdot, isDot_layerMul_iff]; simp only [gamma_rhoLayer]
  rcases eq_or_ne x.1 y.1 with heq | hne
  · have hxw : ¬ x.1 < max x.1 y.1 := not_lt_of_ge (max_eq_left heq.ge).le
    have hyw : ¬ y.1 < max x.1 y.1 := not_lt_of_ge (max_eq_right heq.le).le
    rw [mul_isDot_of_eq x y heq, isGrp_rhoLayer_iff, isGrp_rhoLayer_iff,
      or_iff_right hxw, or_iff_right hyw]
  · rw [mul_isDot_of_ne x y hne]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hyw : max x.1 y.1 = y.1 := max_eq_right hlt.le
      simp only [iff_false_intro (ne_of_lt (lt_of_lt_of_le hlt (le_max_right x.1 y.1))),
        false_and, false_or, iff_true_intro hyw.symm, true_and]
      exact isDot_mul_iff_of_lt hlt (le_max_left x.1 y.1) hyw.symm
    · have hxw : max x.1 y.1 = x.1 := max_eq_left hlt.le
      simp only [iff_true_intro hxw.symm, true_and,
        iff_false_intro (ne_of_lt (lt_of_lt_of_le hlt (le_max_left x.1 y.1))),
        false_and, or_false]
      simpa only [mul_comm, and_comm] using
        isDot_mul_iff_of_lt hlt (le_max_right x.1 y.1) hxw.symm

@[simp] theorem chainResCompl_dot {w : ℬ.κ} (hw : ℬ.part w = .I) (a : ℬ.H w hw) :
    chainResCompl (⟨w, .dot hw a⟩ : ChainCarrier ℬ) = ⟨w, .grp (a.1⁻¹)⟩ := by
  classical dsimp only [chainResCompl]; split_ifs with h1 h2
  · exact False.elim h1.choose_spec.1
  · exact False.elim h2.2
  · simp

@[simp] theorem chainResCompl_grp_mem_H {w : ℬ.κ} (hw : ℬ.part w = .I) {g : ℬ.G w}
    (hg : g ∈ ℬ.H w hw) :
    chainResCompl (⟨w, .grp g⟩ : ChainCarrier ℬ) =
      ⟨w, .dot hw ⟨g⁻¹, Subgroup.inv_mem _ hg⟩⟩ := by
  classical dsimp only [chainResCompl]; split_ifs with h1
  · simp
  all_goals exact False.elim (h1 ⟨hw, trivial, by simpa using hg⟩)

@[simp] theorem chainResCompl_grp_not_mem_H {w : ℬ.κ} (hw : ℬ.part w = .I) {g : ℬ.G w}
    (hg : g ∉ ℬ.H w hw) :
    chainResCompl (⟨w, .grp g⟩ : ChainCarrier ℬ) = ⟨w, .grp (g⁻¹)⟩ := by
  classical dsimp only [chainResCompl]; split_ifs with h1 h2
  · rcases h1 with ⟨_, _, hm⟩; simp only [zeta_self, LayerElem.gamma_grp] at hm; exact absurd hm hg
  · rw [hw] at h2; cases h2.1
  · simp

@[simp] theorem chainResCompl_grp_kappaJ {w : ℬ.κ} (hw : ℬ.part w = .J) (g : ℬ.G w) :
    chainResCompl (⟨w, .grp g⟩ : ChainCarrier ℬ) = ⟨w, .grp (lowerNeighbor (g⁻¹))⟩ := by
  classical dsimp only [chainResCompl]; split_ifs with h1 h2
  · rcases h1 with ⟨hu, _⟩; rw [hw] at hu; cases hu
  · simp
  · exact False.elim (h2 ⟨hw, trivial⟩)

@[simp] theorem chainResCompl_grp_kappaO {w : ℬ.κ} (hw : ℬ.part w = .o) (g : ℬ.G w) :
    chainResCompl (⟨w, .grp g⟩ : ChainCarrier ℬ) = ⟨w, .grp (g⁻¹)⟩ := by
  classical dsimp only [chainResCompl]; split_ifs with h1 h2
  · rcases h1 with ⟨hu, _⟩; rw [hw] at hu; cases hu
  · rw [hw] at h2; cases h2.1
  · simp

/-- The five-branch residual complement from the earlier direct-system representation. -/
noncomputable def jenReprResCompl (x : ChainCarrier ℬ) : ChainCarrier ℬ := by
  classical
  exact if hp : ℬ.part x.1 = .I then
    match x.2 with
    | .dot _ a => ⟨x.1, .grp (a.1⁻¹)⟩
    | .grp g =>
      if hg : g ∈ ℬ.H x.1 hp then ⟨x.1, .dot hp ⟨g⁻¹, Subgroup.inv_mem _ hg⟩⟩
      else ⟨x.1, .grp (g⁻¹)⟩
  else if ℬ.part x.1 = .J then ⟨x.1, .grp (lowerNeighbor (x.2.gamma⁻¹))⟩
  else ⟨x.1, .grp (x.2.gamma⁻¹)⟩

/-- Equivalence `(III)`: `chainResCompl` coincides with `jenReprResCompl`. -/
theorem chainResCompl_eq_jenRepr (x : ChainCarrier ℬ) :
    chainResCompl x = jenReprResCompl x := by
  classical
  cases x with | mk w e => cases e with
  | grp g =>
    rcases hpw : ℬ.part w with _ | _ | _
    · simp [hpw, jenReprResCompl]
    · simp [hpw, jenReprResCompl]
    · simp only [jenReprResCompl, hpw, ↓reduceDIte]
      by_cases hg : g ∈ ℬ.H w hpw
      · simp [chainResCompl_grp_mem_H hpw hg, hg]
      · simp [chainResCompl_grp_not_mem_H hpw hg, hg]
  | dot hu a =>
    rcases hpw : ℬ.part w with _ | _ | _
    · rw [hpw] at hu; cases hu
    · rw [hpw] at hu; cases hu
    · simp [hpw, jenReprResCompl]

end OperationsAndEquivalencesIIAndIII

section FLeStructureAndType

variable {ℬ : BunchOfLayerGroups.{u, v}}

private lemma layerMul_comm {w : ℬ.κ} (x y : LayerElem ℬ w) :
    layerMul x y = layerMul y x := by
  apply LayerElem.ext_iff.mpr
  refine ⟨by simp only [gamma_layerMul, mul_comm], ?_⟩
  simp only [isDot_layerMul_iff, mul_comm x.gamma y.gamma]
  constructor <;> rintro ⟨hw, hm, hn⟩ <;> exact ⟨hw, hm, fun ⟨h1, h2⟩ ↦ hn ⟨h2, h1⟩⟩

private lemma isInH_layerMul_iff {w : ℬ.κ} (hw : ℬ.part w = .I) (x y : LayerElem ℬ w) :
    ((layerMul x y).IsGrp ∧ (layerMul x y).gamma ∈ ℬ.H w hw) ↔
      (x.IsGrp ∧ x.gamma ∈ ℬ.H w hw) ∧ (y.IsGrp ∧ y.gamma ∈ ℬ.H w hw) := by
  rw [← LayerElem.not_isDot_iff_isGrp, gamma_layerMul, isDot_layerMul_iff]
  constructor
  · rintro ⟨hndot, hmem⟩; by_contra hnot; exact hndot ⟨hw, hmem, hnot⟩
  · rintro ⟨⟨hxG, hxH⟩, ⟨hyG, hyH⟩⟩
    exact ⟨fun ⟨_, _, hnot⟩ ↦ hnot ⟨⟨hxG, hxH⟩, ⟨hyG, hyH⟩⟩, Subgroup.mul_mem _ hxH hyH⟩

private lemma layerMul_assoc {w : ℬ.κ} (x y z : LayerElem ℬ w) :
    layerMul (layerMul x y) z = layerMul x (layerMul y z) := by
  apply LayerElem.ext_iff.mpr
  refine ⟨by simp only [gamma_layerMul, mul_assoc], ?_⟩
  simp only [isDot_layerMul_iff, gamma_layerMul, mul_assoc]
  constructor <;> rintro ⟨hw, hmem, hnot⟩
  · refine ⟨hw, hmem, fun ⟨hx, hyz⟩ ↦ hnot ⟨?_, ?_⟩⟩
    · have hyz' := (isInH_layerMul_iff hw y z).mp (by simpa only [gamma_layerMul] using hyz)
      simpa only [gamma_layerMul] using (isInH_layerMul_iff hw x y).mpr ⟨hx, hyz'.1⟩
    · exact ((isInH_layerMul_iff hw y z).mp (by simpa only [gamma_layerMul] using hyz)).2
  · refine ⟨hw, hmem, fun ⟨hxy, hz⟩ ↦ hnot ⟨?_, ?_⟩⟩
    · exact ((isInH_layerMul_iff hw x y).mp (by simpa only [gamma_layerMul] using hxy)).1
    · have hxy' := (isInH_layerMul_iff hw x y).mp (by simpa only [gamma_layerMul] using hxy)
      simpa only [gamma_layerMul] using (isInH_layerMul_iff hw y z).mpr ⟨hxy'.2, hz⟩

private lemma layerMul_one_left {w : ℬ.κ} (x : LayerElem ℬ w) :
    layerMul (.grp (1 : ℬ.G w)) x = x := by
  apply LayerElem.ext_iff.mpr
  refine ⟨by simp only [gamma_layerMul, LayerElem.gamma_grp, one_mul], ?_⟩
  rw [isDot_layerMul_iff]
  simp only [LayerElem.gamma_grp, one_mul, LayerElem.isGrp_grp, true_and]
  constructor
  · rintro ⟨hw, hxH, hnot⟩; by_contra hxdot
    exact hnot ⟨Subgroup.one_mem _, ⟨LayerElem.not_isDot_iff_isGrp.mp hxdot, hxH⟩⟩
  · intro hxdot; have hw := LayerElem.part_eq_I_of_isDot hxdot
    exact ⟨hw, LayerElem.gamma_mem_H_of_isDot hw hxdot,
      fun ⟨_, ⟨hxg, _⟩⟩ ↦ (LayerElem.not_isDot_iff_isGrp.mpr hxg) hxdot⟩

private lemma rhoLayer_mul {w : ℬ.κ} (x y : ChainCarrier ℬ) (hxy : max x.1 y.1 ≤ w) :
    rhoLayer (x * y) ((ChainCarrier.mul_fst x y).le.trans hxy) =
      layerMul (rhoLayer x (le_trans (le_max_left x.1 y.1) hxy))
        (rhoLayer y (le_trans (le_max_right x.1 y.1) hxy)) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · have h1 := (mul_eq_jenReprMul x y).trans (jenReprMul_eq_layerMul x y)
    have hsub : ∀ (z : ChainCarrier ℬ) (hz : z = ⟨max x.1 y.1,
        layerMul (rhoLayer x (le_max_left x.1 y.1)) (rhoLayer y (le_max_right x.1 y.1))⟩)
        (hzw : z.1 ≤ max x.1 y.1), rhoLayer z hzw =
          layerMul (rhoLayer x (le_max_left x.1 y.1)) (rhoLayer y (le_max_right x.1 y.1)) := by
      rintro z rfl _; exact rhoLayer_self _ _
    exact hsub _ h1 _
  · have hmul_lt : (x * y).1 < w := by rw [ChainCarrier.mul_fst]; exact hlt
    have hx_lt : x.1 < w := lt_of_le_of_lt (le_max_left x.1 y.1) hlt
    have hy_lt : y.1 < w := lt_of_le_of_lt (le_max_right x.1 y.1) hlt
    rw [rhoLayer_of_lt hmul_lt, rhoLayer_of_lt hx_lt, rhoLayer_of_lt hy_lt,
      ChainCarrier.zeta_mul x y hlt.le]
    apply LayerElem.ext_iff.mpr
    refine ⟨by simp, ?_⟩
    simp only [LayerElem.not_isDot_grp, false_iff, isDot_layerMul_iff, LayerElem.gamma_grp,
      LayerElem.isGrp_grp, true_and, not_exists]
    intro hw ⟨_, hnot⟩
    exact hnot ⟨zeta_mem_H_of_lt hx_lt hw x.2, zeta_mem_H_of_lt hy_lt hw y.2⟩

theorem chain_mul_assoc (x y z : ChainCarrier ℬ) : (x * y) * z = x * (y * z) := by
  let m := max (max x.1 y.1) z.1
  have h1 : ((x * y) * z).1 = m := by simp only [ChainCarrier.mul_fst]; rfl
  have h2 : (x * (y * z)).1 = m := by simp only [ChainCarrier.mul_fst, ← max_assoc]; rfl
  have hl : (x * y) * z = ⟨m, rhoLayer ((x * y) * z) h1.le⟩ := by
    have := rho_eq_mk_rhoLayer ((x * y) * z) h1.le; rwa [rho_of_le h1.ge] at this
  have hr : x * (y * z) = ⟨m, rhoLayer (x * (y * z)) h2.le⟩ := by
    have := rho_eq_mk_rhoLayer (x * (y * z)) h2.le; rwa [rho_of_le h2.ge] at this
  rw [hl, hr]; refine congrArg (Sigma.mk m) ?_
  have hrhs_le : max x.1 (max y.1 z.1) ≤ m := by rw [← max_assoc]
  rw [rhoLayer_mul (x * y) z (by rw [ChainCarrier.mul_fst]),
    rhoLayer_mul x y (le_max_left (max x.1 y.1) z.1),
    rhoLayer_mul x (y * z) (by rw [ChainCarrier.mul_fst]; exact hrhs_le),
    rhoLayer_mul y z (le_trans (le_max_right x.1 (max y.1 z.1)) hrhs_le)]
  exact layerMul_assoc _ _ _

theorem chain_one_mul (x : ChainCarrier ℬ) : (1 : ChainCarrier ℬ) * x = x := by
  rw [mul_eq_jenReprMul, jenReprMul_eq_layerMul]
  cases x with | mk x₁ x₂ =>
  have hrho1 : rhoLayer (1 : ChainCarrier ℬ) (le_max_left (1 : ChainCarrier ℬ).1 x₁) =
      .grp 1 := by
    rcases eq_or_lt_of_le (bot_le : (⊥ : ℬ.κ) ≤ max ⊥ x₁) with h | h
    · have hsub : ∀ {w : ℬ.κ} (_ : w = ⊥) (h1 : (1 : ChainCarrier ℬ).1 ≤ w),
          rhoLayer (1 : ChainCarrier ℬ) h1 = .grp 1 := fun hw _ ↦ by
        subst hw; exact rhoLayer_self ⊥ (.grp 1)
      exact hsub h.symm _
    · rw [rhoLayer_of_lt h, ChainCarrier.one_snd, zeta_grp, map_one]
  have hsub : ∀ {w : ℬ.κ} (hw : w = x₁) (e : LayerElem ℬ w) (_ : e = .grp 1)
      (h2 : x₁ ≤ w), (⟨w, layerMul e (rhoLayer ⟨x₁, x₂⟩ h2)⟩ : ChainCarrier ℬ) =
        ⟨x₁, layerMul (.grp 1) (rhoLayer ⟨x₁, x₂⟩ (le_refl x₁))⟩ := by
    intro w hw e he _; subst hw he; rfl
  refine (hsub (max_eq_right bot_le) _ hrho1 _).trans ?_
  rw [rhoLayer_self, layerMul_one_left]

theorem chain_mul_comm (x y : ChainCarrier ℬ) : x * y = y * x := by
  rw [mul_eq_jenReprMul, mul_eq_jenReprMul, jenReprMul_eq_layerMul, jenReprMul_eq_layerMul]
  have hsub : ∀ {w₁ w₂ : ℬ.κ} (hw : w₁ = w₂) (hx₁ : x.1 ≤ w₁) (hy₁ : y.1 ≤ w₁)
      (hy₂ : y.1 ≤ w₂) (hx₂ : x.1 ≤ w₂),
      (⟨w₁, layerMul (rhoLayer x hx₁) (rhoLayer y hy₁)⟩ : ChainCarrier ℬ) =
        ⟨w₂, layerMul (rhoLayer y hy₂) (rhoLayer x hx₂)⟩ := by
    intro w₁ w₂ hw _ _ _ _; subst hw; exact congrArg (Sigma.mk w₁) (layerMul_comm _ _)
  exact hsub (max_comm x.1 y.1)
    (le_max_left x.1 y.1) (le_max_right x.1 y.1)
    (le_max_left y.1 x.1) (le_max_right y.1 x.1)

/-- Commutative monoid structure on `ChainCarrier ℬ`. -/
noncomputable instance instCommMonoidChainCarrier (ℬ : BunchOfLayerGroups.{u, v}) :
    CommMonoid (ChainCarrier ℬ) where
  mul_assoc := chain_mul_assoc
  one_mul := chain_one_mul
  mul_comm := chain_mul_comm
  mul_one x := (chain_mul_comm x 1).trans (chain_one_mul x)

/-- Double residual complementation $(x')' = x$ on `ChainCarrier ℬ`. -/
@[simp] theorem chainResCompl_chainResCompl (x : ChainCarrier ℬ) :
    chainResCompl (chainResCompl x) = x := by
  cases x with | mk w e => cases e with
  | grp g =>
    rcases hpw : ℬ.part w with _ | _ | _
    · simp [hpw]
    · simp only [chainResCompl_grp_kappaJ hpw, lowerNeighbor_inv, inv_inv]
      congr 2; exact lowerNeighbor_eq_of_covBy
        (covBy_upperNeighbor_of_lt (ℬ.discrete_of_kappaJ hpw g).2)
    · by_cases hg : g ∈ ℬ.H w hpw <;> simp [hpw, hg]
  | dot hu a =>
    rcases hpw : ℬ.part w with _ | _ | _
    · rw [hpw] at hu; cases hu
    · rw [hpw] at hu; cases hu
    · simp [hpw, a.2]

private lemma zeta_eq_of_eq {a b : ChainCarrier ℬ} (hab : a = b) {w : ℬ.κ}
    (ha : a.1 ≤ w) (hb : b.1 ≤ w) : zeta ha a.2 = zeta hb b.2 := by
  subst hab; rfl

private lemma zeta_chainResCompl_self_of_part_ne_J (x : ChainCarrier ℬ)
    (hxJ : ℬ.part x.1 ≠ .J) :
    zeta (ChainCarrier.chainResCompl_fst x).le (chainResCompl x).2 = (x.2.gamma)⁻¹ := by
  classical
  suffices ∃ e : LayerElem ℬ x.1, chainResCompl x = ⟨x.1, e⟩ ∧ e.gamma = (x.2.gamma)⁻¹ by
    rcases this with ⟨e, he, hγ⟩
    exact (zeta_eq_of_eq he _ (le_refl x.1)).trans (by simp [hγ])
  dsimp only [chainResCompl]; split_ifs with hI hJ
  · exact ⟨_, rfl, by simp⟩
  · exact absurd hJ.1 hxJ
  · exact ⟨_, rfl, by simp⟩

private lemma zeta_chainResCompl_of_lt (x : ChainCarrier ℬ) {w : ℬ.κ} (hxw : x.1 < w) :
    zeta (show (chainResCompl x).1 ≤ w from (ChainCarrier.chainResCompl_fst x).le.trans hxw.le)
      (chainResCompl x).2 = (zeta hxw.le x.2)⁻¹ := by
  classical
  suffices ∃ e : LayerElem ℬ x.1,
      chainResCompl x = ⟨x.1, e⟩ ∧ ℬ.tr hxw.le e.gamma = (zeta hxw.le x.2)⁻¹ by
    rcases this with ⟨e, he, htr⟩; exact (zeta_eq_of_eq he _ hxw.le).trans htr
  dsimp only [chainResCompl]; split_ifs with hI hJ
  · exact ⟨_, rfl, by simp [zeta_def]⟩
  · refine ⟨_, rfl, ?_⟩
    simp only [LayerElem.gamma_grp, zeta_self]
    rw [lowerNeighbor_eq_mul_lowerNeighbor_one (x.2.gamma⁻¹), map_mul,
      ℬ.tr_lowerNeighbor_one hJ.1 hxw, mul_one, map_inv]; rfl
  · exact ⟨_, rfl, by simp [zeta_def]⟩

private lemma zeta_chainResCompl_of_part_ne_J (x : ChainCarrier ℬ) {w : ℬ.κ} (hxw : x.1 ≤ w)
    (hnotJ : x.1 = w → ℬ.part w ≠ .J) :
    zeta (show (chainResCompl x).1 ≤ w from (ChainCarrier.chainResCompl_fst x).le.trans hxw)
      (chainResCompl x).2 = (zeta hxw x.2)⁻¹ := by
  rcases eq_or_lt_of_le hxw with rfl | hlt
  · simpa only [zeta_self] using zeta_chainResCompl_self_of_part_ne_J x (hnotJ rfl)
  · exact zeta_chainResCompl_of_lt x hlt

private lemma zeta_chainResCompl_le_inv (x : ChainCarrier ℬ) {w : ℬ.κ} (hxw : x.1 ≤ w) :
    zeta (show (chainResCompl x).1 ≤ w from (ChainCarrier.chainResCompl_fst x).le.trans hxw)
      (chainResCompl x).2 ≤ (zeta hxw x.2)⁻¹ := by
  by_cases hJ : x.1 = w ∧ ℬ.part w = .J
  · rcases hJ with ⟨rfl, hp⟩
    cases x with | mk u e => cases e with
    | dot hu _ => rw [hp] at hu; cases hu
    | grp g =>
      refine (zeta_eq_of_eq (chainResCompl_grp_kappaJ hp g) _ (le_refl u)).trans_le ?_
      simpa only [zeta_self, LayerElem.gamma_grp] using lowerNeighbor_le (g⁻¹)
  · exact (zeta_chainResCompl_of_part_ne_J x hxw (fun heq hhp ↦ hJ ⟨heq, heq ▸ hhp⟩)).le

private lemma zeta_chainResCompl_of_eq_kappaJ {c : ChainCarrier ℬ} {m : ℬ.κ}
    (hcm : c.1 = m) (hpm : ℬ.part m = .J) :
    zeta (show (chainResCompl c).1 ≤ m from
      (ChainCarrier.chainResCompl_fst c).le.trans hcm.le) (chainResCompl c).2 =
      lowerNeighbor ((zeta hcm.le c.2)⁻¹) := by
  cases c with | mk u ec =>
  dsimp at hcm; subst hcm; cases ec with
  | dot hu _ => rw [hpm] at hu; cases hu
  | grp gc =>
    exact (zeta_eq_of_eq (chainResCompl_grp_kappaJ hpm gc) _ (le_refl _)).trans (by simp)

private lemma mk_eq_of_gamma_eq_ne_I {a b : ChainCarrier ℬ} {m : ℬ.κ}
    (ha : a.1 = m) (hb : b.1 = m) (hmI : ℬ.part m ≠ .I)
    (hγ : zeta ha.le a.2 = zeta hb.le b.2) : a = b := by
  cases a with | mk a₁ a₂ => cases b with | mk b₁ b₂ =>
  dsimp at ha hb; subst ha hb; simp only [zeta_self] at hγ
  exact congrArg (Sigma.mk _) (LayerElem.eq_of_gamma_eq_of_isGrp hγ
    (LayerElem.isGrp_of_part_ne_I hmI) (LayerElem.isGrp_of_part_ne_I hmI))

private lemma chainCarrier_le_of_zeta_lt {a b : ChainCarrier ℬ} {m : ℬ.κ}
    (hm : max a.1 b.1 = m) (ha : a.1 ≤ m) (hb : b.1 ≤ m)
    (hlt : zeta ha a.2 < zeta hb b.2) : a ≤ b := by
  subst hm; exact le_of_lt (ChainCarrier.lt_iff_chainLt.mpr (Or.inl hlt))

private lemma chainCarrier_le_of_zeta_eq_lt {a b : ChainCarrier ℬ} {m : ℬ.κ}
    (hm : max a.1 b.1 = m) (ha : a.1 ≤ m) (hb : b.1 ≤ m)
    (heq : zeta ha a.2 = zeta hb b.2) (h1 : a.1 < b.1) (h2 : b.2.IsGrp) : a ≤ b := by
  subst hm; exact le_of_lt (ChainCarrier.lt_iff_chainLt.mpr (Or.inr ⟨heq, Or.inl ⟨h1, h2⟩⟩))

private lemma le_of_zeta_eq_at_kappaI {a b : ChainCarrier ℬ} {m : ℬ.κ}
    (hm_eq : max a.1 b.1 = m) (hmI : ℬ.part m = .I)
    (hzeta : zeta (le_trans (le_max_left a.1 b.1) hm_eq.le) a.2 =
      zeta (le_trans (le_max_right a.1 b.1) hm_eq.le) b.2) :
    a ≤ b ↔ (rhoLayer a (le_trans (le_max_left a.1 b.1) hm_eq.le)).IsDot ∨
      ¬ ((rhoLayer (chainResCompl b) ((ChainCarrier.chainResCompl_fst b).le.trans
          (le_trans (le_max_right a.1 b.1) hm_eq.le))).IsGrp ∧
        (rhoLayer (chainResCompl b) ((ChainCarrier.chainResCompl_fst b).le.trans
          (le_trans (le_max_right a.1 b.1) hm_eq.le))).gamma ∈ ℬ.H m hmI) := by
  have inH_compl (c : ChainCarrier ℬ) (hc : c.1 ≤ m) :
      ((rhoLayer (chainResCompl c) ((ChainCarrier.chainResCompl_fst c).le.trans hc)).IsGrp ∧
        (rhoLayer (chainResCompl c) ((ChainCarrier.chainResCompl_fst c).le.trans hc)).gamma ∈
          ℬ.H m hmI) ↔ ¬ (c.1 = m ∧ c.2.IsGrp) := by
    rcases eq_or_lt_of_le hc with hcm | hcm
    · cases c with | mk u ec => dsimp at hcm; subst hcm; cases ec with
      | grp gc =>
        by_cases hg : gc ∈ ℬ.H u hmI
        · simp [chainResCompl_grp_mem_H hmI hg]
        · simp [chainResCompl_grp_not_mem_H hmI hg, hg]
      | dot hu ac => simp [chainResCompl_dot hu ac]
    · have hlt : (chainResCompl c).1 < m := by rw [ChainCarrier.chainResCompl_fst]; exact hcm
      simp only [isGrp_rhoLayer_iff, hlt, true_or, gamma_rhoLayer, true_and, hcm.ne, false_and,
        not_false_eq_true, iff_true]
      exact zeta_mem_H_of_lt hlt hmI (chainResCompl c).2
  rw [inH_compl b (le_trans (le_max_right a.1 b.1) hm_eq.le), isDot_rhoLayer_iff, not_not]
  have hz : zeta (le_max_left a.1 b.1) a.2 = zeta (le_max_right a.1 b.1) b.2 := by
    subst hm_eq; exact hzeta
  have same_eq : a.1 = m → b.1 = m → (a.2.IsDot → b.2.IsDot → a = b) ∧
      (a.2.IsGrp → b.2.IsGrp → a = b) := by
    intro ham hbm
    cases a with | mk a₁ a₂ => cases b with | mk b₁ b₂ =>
    dsimp at ham hbm; subst ham hbm; rw [zeta_max_self_eq_iff] at hz
    exact ⟨fun ha hb ↦ congrArg (Sigma.mk _) (LayerElem.eq_of_gamma_eq_of_isDot hz ha hb),
      fun ha hb ↦ congrArg (Sigma.mk _) (LayerElem.eq_of_gamma_eq_of_isGrp hz ha hb)⟩
  rw [le_iff_lt_or_eq, ChainCarrier.lt_iff_chainLt]
  constructor
  · rintro ((hlt | ⟨_, htie⟩) | rfl)
    · exact absurd hz hlt.ne
    · rcases htie with ⟨hab, hbg⟩ | ⟨hab, had, _⟩ | ⟨hba, had⟩
      · exact Or.inr ⟨by rw [← hm_eq, max_eq_right hab.le], hbg⟩
      · exact Or.inl ⟨by rw [← hm_eq, hab, max_self], had⟩
      · exact Or.inl ⟨by rw [← hm_eq, max_eq_left hba.le], had⟩
    · cases a with | mk u ea =>
      have hu : u = m := by rw [← hm_eq, max_self]
      subst hu; cases ea <;> simp
  · rintro (⟨ham, had⟩ | ⟨hbm, hbg⟩)
    · rcases eq_or_lt_of_le (hm_eq ▸ le_max_right a.1 b.1) with hbm | hbm
      · by_cases hbg : b.2.IsGrp
        · exact Or.inl (Or.inr ⟨hz, Or.inr (Or.inl ⟨ham.trans hbm.symm, had, hbg⟩)⟩)
        · exact Or.inr ((same_eq ham hbm).1 had (LayerElem.not_isGrp_iff_isDot.mp hbg))
      · exact Or.inl (Or.inr ⟨hz, Or.inr (Or.inr ⟨ham ▸ hbm, had⟩)⟩)
    · rcases eq_or_lt_of_le (hm_eq ▸ le_max_left a.1 b.1) with ham | ham
      · by_cases had : a.2.IsDot
        · exact Or.inl (Or.inr ⟨hz, Or.inr (Or.inl ⟨ham.trans hbm.symm, had, hbg⟩)⟩)
        · exact Or.inr ((same_eq ham hbm).2 (LayerElem.not_isDot_iff_isGrp.mp had) hbg)
      · exact Or.inl (Or.inr ⟨hz, Or.inl ⟨hbm ▸ ham, hbg⟩⟩)

private lemma mul_le_imp_mul_chainResCompl_le {x y z : ChainCarrier ℬ} (h : x * y ≤ z) :
    x * chainResCompl z ≤ chainResCompl y := by
  let m := max (max x.1 y.1) z.1
  have hxm : x.1 ≤ m := le_max_of_le_left (le_max_left x.1 y.1)
  have hym : y.1 ≤ m := le_max_of_le_left (le_max_right x.1 y.1)
  have hzm : z.1 ≤ m := le_max_right _ _
  have hle_m : zeta hxm x.2 * zeta hym y.2 ≤ zeta hzm z.2 := by
    have h1 := ChainCarrier.zeta_le_of_le h
      ((ChainCarrier.mul_fst x y).le.trans (le_max_left (max x.1 y.1) z.1)) hzm
    rwa [ChainCarrier.zeta_mul x y (le_max_left (max x.1 y.1) z.1)] at h1
  let α := zeta hxm x.2; let β := zeta hym y.2; let δ := zeta hzm z.2
  have hm_xy_z : max (x * y).1 z.1 = m := by rw [ChainCarrier.mul_fst]
  have hm_xz_y : max (x * chainResCompl z).1 (chainResCompl y).1 = m := by
    rw [ChainCarrier.mul_fst, ChainCarrier.chainResCompl_fst, ChainCarrier.chainResCompl_fst]
    exact max_right_comm x.1 z.1 y.1
  have hle_xz_m : (x * chainResCompl z).1 ≤ m :=
    (ChainCarrier.mul_fst x (chainResCompl z)).le.trans
      (by rw [ChainCarrier.chainResCompl_fst]; exact max_le hxm hzm)
  have hle_y'_m : (chainResCompl y).1 ≤ m := (ChainCarrier.chainResCompl_fst y).le.trans hym
  rcases eq_or_lt_of_le hle_m with heq_m | hlt_m
  · have heq_m' : α * δ⁻¹ = β⁻¹ := calc
      α * δ⁻¹ = α * (α * β)⁻¹ := by rw [show α * β = δ from heq_m]
      _ = β⁻¹ := by rw [mul_inv_rev, mul_comm β⁻¹ α⁻¹, ← mul_assoc, mul_inv_cancel, one_mul]
    rcases hpm : ℬ.part m with _ | _ | _
    · have hmbot : m = ⊥ := ℬ.kappaO_sub_bot hpm
      have hbot : ∀ {a : ChainCarrier ℬ}, a.1 ≤ m → a.1 = m := fun ha ↦
        (eq_bot_iff.mpr (hmbot ▸ ha)).trans hmbot.symm
      have h1 : (x * chainResCompl z).1 = m := by
        rw [ChainCarrier.mul_fst, ChainCarrier.chainResCompl_fst, hbot hxm, hbot hzm, max_self]
      have h2 : (chainResCompl y).1 = m := by rw [ChainCarrier.chainResCompl_fst, hbot hym]
      refine le_of_eq (mk_eq_of_gamma_eq_ne_I h1 h2 (by simp [hpm]) ?_)
      rw [ChainCarrier.zeta_mul x (chainResCompl z)
          (by rw [ChainCarrier.chainResCompl_fst]; exact max_le hxm hzm),
        zeta_chainResCompl_of_part_ne_J z hzm (fun _ ↦ by simp [hpm]),
        zeta_chainResCompl_of_part_ne_J y hym (fun _ ↦ by simp [hpm]), heq_m']
    · rcases eq_or_lt_of_le hzm with hzm_eq | hzm_lt
      · have hzx' := zeta_chainResCompl_of_eq_kappaJ hzm_eq hpm
        have h_lhs : zeta hle_xz_m (x * chainResCompl z).2 = α * lowerNeighbor (δ⁻¹) := by
          rw [ChainCarrier.zeta_mul x (chainResCompl z)
            (by rw [ChainCarrier.chainResCompl_fst]; exact max_le hxm hzm), hzx']
        rcases eq_or_lt_of_le hym with hym_eq | hym_lt
        · have hy' := zeta_chainResCompl_of_eq_kappaJ hym_eq hpm
          have h1 : (x * chainResCompl z).1 = m := by
            rw [ChainCarrier.mul_fst, ChainCarrier.chainResCompl_fst, hzm_eq, max_eq_right hxm]
          have h2 : (chainResCompl y).1 = m := by rw [ChainCarrier.chainResCompl_fst, hym_eq]
          refine le_of_eq (mk_eq_of_gamma_eq_ne_I h1 h2 (by simp [hpm]) ?_)
          rw [show zeta h1.le (x * chainResCompl z).2 = α * lowerNeighbor (δ⁻¹) from h_lhs,
            show zeta h2.le (chainResCompl y).2 = lowerNeighbor (β⁻¹) from hy',
            lowerNeighbor_eq_mul_lowerNeighbor_one (δ⁻¹),
            lowerNeighbor_eq_mul_lowerNeighbor_one (β⁻¹), ← mul_assoc, heq_m']
        · exact chainCarrier_le_of_zeta_lt hm_xz_y hle_xz_m hle_y'_m (by
            rw [h_lhs, zeta_chainResCompl_of_lt y hym_lt]
            exact ((mul_lt_mul_iff_left α).mpr (ℬ.discrete_of_kappaJ hpm (δ⁻¹)).1).trans_eq
              heq_m')
      · exfalso
        have hxy_m : max x.1 y.1 = m :=
          ((max_choice (max x.1 y.1) z.1).resolve_right (fun h1 ↦ hzm_lt.ne h1.symm)).symm
        have hxy_fst : (x * y).1 = m := by rw [ChainCarrier.mul_fst, hxy_m]
        have hz_lt_xy : z.1 < (x * y).1 := hxy_fst.symm ▸ hzm_lt
        have hxy_ndot : ¬ (x * y).2.IsDot := LayerElem.not_isDot_iff_isGrp.mpr
          (LayerElem.isGrp_of_part_ne_I (by simp [hxy_fst, hpm]))
        have hz_eq : zeta (le_max_left (x * y).1 z.1) (x * y).2 =
            zeta (le_max_right (x * y).1 z.1) z.2 :=
          (zeta_eq_iff_of_max_eq hm_xy_z hxy_fst.le hzm).mpr
            (by rw [ChainCarrier.zeta_mul x y hxy_m.le]; exact heq_m)
        rcases lt_or_eq_of_le h with hlt | heq
        · rcases ChainCarrier.lt_iff_chainLt.mp hlt with
              h1 | ⟨_, ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2⟩⟩ <;>
            first | exact h1.ne hz_eq | exact absurd hz_lt_xy (not_lt_of_gt h1) | exact hxy_ndot h2
        · exact hz_lt_xy.ne (congrArg Sigma.fst heq).symm
    · have hzx' := zeta_chainResCompl_of_part_ne_J z hzm (fun _ ↦ by simp [hpm])
      have hyx' := zeta_chainResCompl_of_part_ne_J y hym (fun _ ↦ by simp [hpm])
      have hzeq1 : zeta (le_trans (le_max_left (x * y).1 z.1) hm_xy_z.le) (x * y).2 =
          zeta (le_trans (le_max_right (x * y).1 z.1) hm_xy_z.le) z.2 := by
        rw [ChainCarrier.zeta_mul x y (le_max_left (max x.1 y.1) z.1)]; exact heq_m
      have hzeq2 : zeta (le_trans (le_max_left (x * chainResCompl z).1 (chainResCompl y).1)
            hm_xz_y.le) (x * chainResCompl z).2 =
          zeta (le_trans (le_max_right (x * chainResCompl z).1 (chainResCompl y).1)
            hm_xz_y.le) (chainResCompl y).2 := by
        rw [ChainCarrier.zeta_mul x (chainResCompl z)
          (by rw [ChainCarrier.chainResCompl_fst]; exact max_le hxm hzm), hzx', hyx', heq_m']
      rw [le_of_zeta_eq_at_kappaI hm_xy_z hpm hzeq1,
        rhoLayer_mul x y (le_max_left (max x.1 y.1) z.1), isDot_layerMul_iff] at h
      rw [le_of_zeta_eq_at_kappaI hm_xz_y hpm hzeq2,
        rhoLayer_mul x (chainResCompl z)
          (by rw [ChainCarrier.chainResCompl_fst]; exact max_le hxm hzm), isDot_layerMul_iff]
      simp only [gamma_rhoLayer, chainResCompl_chainResCompl, hzx'] at h ⊢
      by_cases hB : (rhoLayer y hym).IsGrp ∧ β ∈ ℬ.H m hpm
      · refine Or.inl ⟨hpm, by rw [heq_m', Subgroup.inv_mem_iff]; exact hB.2, fun ⟨hA, hC⟩ ↦ ?_⟩
        exact h.elim (fun ⟨_, _, hn⟩ ↦ hn ⟨hA, hB⟩) (fun hc ↦ hc hC)
      · exact Or.inr hB
  · have hlt_m' : α * δ⁻¹ < β⁻¹ := by
      have h2 := (mul_lt_mul_iff_right (β⁻¹)).mpr (show α * β < δ from hlt_m)
      rw [mul_assoc, mul_inv_cancel, mul_one] at h2
      have h3 := (mul_lt_mul_iff_right (δ⁻¹)).mpr h2
      rwa [mul_right_comm, mul_inv_cancel, one_mul] at h3
    have hxz_lt_β : zeta hle_xz_m (x * chainResCompl z).2 < β⁻¹ := by
      refine lt_of_le_of_lt ?_ hlt_m'
      rw [ChainCarrier.zeta_mul x (chainResCompl z)
        (by rw [ChainCarrier.chainResCompl_fst]; exact max_le hxm hzm)]
      exact (mul_le_mul_iff_left α).mpr (zeta_chainResCompl_le_inv z hzm)
    by_cases hyJ : y.1 = m ∧ ℬ.part m = .J
    · rcases hyJ with ⟨hym_eq, hpmJ⟩
      have hy' := zeta_chainResCompl_of_eq_kappaJ hym_eq hpmJ
      have hln_le : zeta hle_xz_m (x * chainResCompl z).2 ≤ lowerNeighbor (β⁻¹) :=
        (lt_iff_le_lowerNeighbor (ℬ.discrete_of_kappaJ hpmJ (β⁻¹)).1).mp hxz_lt_β
      rcases eq_or_lt_of_le hln_le with heq_ln | hlt_ln
      · rcases eq_or_lt_of_le hle_xz_m with h1 | h1
        · have h2 : (chainResCompl y).1 = m := by rw [ChainCarrier.chainResCompl_fst, hym_eq]
          exact le_of_eq (mk_eq_of_gamma_eq_ne_I h1 h2 (by simp [hpmJ]) (by
            rw [show zeta h1.le (x * chainResCompl z).2 = lowerNeighbor (β⁻¹) from heq_ln,
              show zeta h2.le (chainResCompl y).2 = lowerNeighbor (β⁻¹) from hy']))
        · exact chainCarrier_le_of_zeta_eq_lt hm_xz_y hle_xz_m hle_y'_m
            (heq_ln.trans hy'.symm) (by rwa [ChainCarrier.chainResCompl_fst, hym_eq])
            (LayerElem.isGrp_of_part_ne_I (by simp [ChainCarrier.chainResCompl_fst, hym_eq, hpmJ]))
      · exact chainCarrier_le_of_zeta_lt hm_xz_y hle_xz_m hle_y'_m (hlt_ln.trans_eq hy'.symm)
    · exact chainCarrier_le_of_zeta_lt hm_xz_y hle_xz_m hle_y'_m (hxz_lt_β.trans_eq
        (zeta_chainResCompl_of_part_ne_J y hym (fun heq hJ ↦ hyJ ⟨heq, heq ▸ hJ⟩)).symm)

/-- Fundamental involutive residuation equivalence $x \cdot y \le z \iff x \cdot z' \le y'$
on `ChainCarrier ℬ`. -/
theorem mul_le_iff_mul_chainResCompl_le (x y z : ChainCarrier ℬ) :
    x * y ≤ z ↔ x * chainResCompl z ≤ chainResCompl y :=
  ⟨mul_le_imp_mul_chainResCompl_le, fun h ↦ by
    have h' := mul_le_imp_mul_chainResCompl_le h
    rwa [chainResCompl_chainResCompl, chainResCompl_chainResCompl] at h'⟩

private lemma chainResCompl_antitone_aux {x y : ChainCarrier ℬ} (hle : x ≤ y) :
    chainResCompl y ≤ chainResCompl x := by
  simpa only [one_mul] using
    (mul_le_iff_mul_chainResCompl_le (1 : ChainCarrier ℬ) x y).mp (by rwa [one_mul])

/-- Residual complement is strictly antitone on `ChainCarrier ℬ`. -/
theorem chainResCompl_strictAnti (x y : ChainCarrier ℬ) (hlt : x < y) :
    chainResCompl y < chainResCompl x := by
  by_contra hnot
  have hle := chainResCompl_antitone_aux (le_of_not_gt hnot)
  rw [chainResCompl_chainResCompl, chainResCompl_chainResCompl] at hle
  exact not_lt_of_ge hle hlt

/-- Order reversal $x' \le y' \iff y \le x$ on `ChainCarrier ℬ`. -/
@[simp] theorem chainResCompl_le_chainResCompl_iff {x y : ChainCarrier ℬ} :
    chainResCompl x ≤ chainResCompl y ↔ y ≤ x :=
  ⟨fun h ↦ by by_contra hlt; exact not_lt_of_ge h (chainResCompl_strictAnti x y (lt_of_not_ge hlt)),
   chainResCompl_antitone_aux⟩

/-- Commutative residuated lattice structure on `ChainCarrier ℬ`. -/
noncomputable instance instCommResiduatedLatticeChainCarrier (ℬ : BunchOfLayerGroups.{u, v}) :
    CommResiduatedLattice (ChainCarrier ℬ) where
  mul_le_iff_le_himp {x y z} := by
    rw [mul_le_iff_mul_chainResCompl_le]
    change x * chainResCompl z ≤ chainResCompl y ↔ y ≤ chainResCompl (x * chainResCompl z)
    rw [← chainResCompl_le_chainResCompl_iff, chainResCompl_chainResCompl]

/-- $\mathrm{FL}_e$-algebra structure on `ChainCarrier ℬ` with $f = 1'$. -/
noncomputable instance instFLeAlgebraChainCarrier (ℬ : BunchOfLayerGroups.{u, v}) :
    FLeAlgebra (ChainCarrier ℬ) where
  falsum := chainResCompl 1

/-- `ChainCarrier ℬ` is linearly ordered as an $\mathrm{FL}_e$-algebra. -/
instance instIsLinearFLeChainCarrier (ℬ : BunchOfLayerGroups.{u, v}) :
    IsLinearFLe (ChainCarrier ℬ) where
  le_total := le_total

namespace ChainCarrier

/-- Residual complement `resCompl` in `FLeAlgebra (ChainCarrier ℬ)` coincides with
`chainResCompl`. -/
@[simp] theorem resCompl_eq_chainResCompl (x : ChainCarrier ℬ) :
    resCompl x = chainResCompl x := by
  rw [resCompl_def]
  change chainResCompl (x * chainResCompl (chainResCompl 1)) = chainResCompl x
  rw [chainResCompl_chainResCompl, mul_one]

theorem resCompl_fst (x : ChainCarrier ℬ) : (resCompl x).1 = x.1 := by
  rw [resCompl_eq_chainResCompl, chainResCompl_fst]

@[simp] theorem falsum_fst : (FLeAlgebra.falsum : ChainCarrier ℬ).1 = ⊥ := by
  change (chainResCompl 1).1 = ⊥; rw [chainResCompl_fst, one_fst]

end ChainCarrier

/-- `ChainCarrier ℬ` is an involutive $\mathrm{FL}_e$-chain. -/
instance instIsInvolutiveFLeChainCarrier (ℬ : BunchOfLayerGroups.{u, v}) :
    IsInvolutiveFLe (ChainCarrier ℬ) where
  resCompl_resCompl x := by
    rw [ChainCarrier.resCompl_eq_chainResCompl, ChainCarrier.resCompl_eq_chainResCompl,
      chainResCompl_chainResCompl]

namespace ChainCarrier

private lemma mk_mul_mk_eq {u : ℬ.κ} (a b c : LayerElem ℬ u)
    (hγ : a.gamma * b.gamma = c.gamma) (hdot : (layerMul a b).IsDot ↔ c.IsDot) :
    (⟨u, a⟩ : ChainCarrier ℬ) * ⟨u, b⟩ = ⟨u, c⟩ := by
  rw [mul_eq_jenReprMul, jenReprMul_eq_layerMul]
  have hsub : ∀ {w : ℬ.κ} (hw : w = u) (ha : u ≤ w) (hb : u ≤ w),
      (⟨w, layerMul (rhoLayer ⟨u, a⟩ ha) (rhoLayer ⟨u, b⟩ hb)⟩ : ChainCarrier ℬ) = ⟨u, c⟩ := by
    intro w hw ha hb; subst hw; simp only [rhoLayer_self]
    exact congrArg (Sigma.mk _) (LayerElem.ext_iff.mpr ⟨by simp only [gamma_layerMul, hγ], hdot⟩)
  exact hsub (max_self u) (le_max_left u u) (le_max_right u u)

/-- Self-residuation $x \to x$ equals the layer identity $\langle x.1, 1_{x.1} \rangle$. -/
@[simp] theorem himp_self_eq (x : ChainCarrier ℬ) : x ⇨ x = ⟨x.1, .grp 1⟩ := by
  change chainResCompl (x * chainResCompl x) = ⟨x.1, .grp 1⟩
  cases x with | mk w e => cases e with
  | grp g =>
    rcases hpw : ℬ.part w with _ | _ | _
    · rw [chainResCompl_grp_kappaO hpw g,
        mk_mul_mk_eq (.grp g) (.grp (g⁻¹)) (.grp 1) (by simp) (by simp [isDot_layerMul_iff, hpw]),
        chainResCompl_grp_kappaO hpw, inv_one]
    · rw [chainResCompl_grp_kappaJ hpw g,
        mk_mul_mk_eq (.grp g) (.grp (lowerNeighbor (g⁻¹))) (.grp (lowerNeighbor 1))
          (by simp [lowerNeighbor_eq_mul_lowerNeighbor_one (g⁻¹), ← mul_assoc])
          (by simp [isDot_layerMul_iff, hpw]),
        chainResCompl_grp_kappaJ hpw, lowerNeighbor_inv, inv_one]
      congr 2; exact lowerNeighbor_eq_of_covBy
        (covBy_upperNeighbor_of_lt (ℬ.discrete_of_kappaJ hpw 1).2)
    · by_cases hg : g ∈ ℬ.H w hpw
      · rw [chainResCompl_grp_mem_H hpw hg,
          mk_mul_mk_eq (.grp g) (.dot hpw ⟨g⁻¹, Subgroup.inv_mem _ hg⟩) (.dot hpw 1)
            (by simp) (by simp [isDot_layerMul_iff, hpw]), chainResCompl_dot hpw]; simp
      · rw [chainResCompl_grp_not_mem_H hpw hg,
          mk_mul_mk_eq (.grp g) (.grp (g⁻¹)) (.dot hpw 1)
            (by simp) (by simp [isDot_layerMul_iff, hpw, hg]), chainResCompl_dot hpw]; simp
  | dot hu a =>
    rw [chainResCompl_dot hu a, mk_mul_mk_eq (.dot hu a) (.grp (a.1⁻¹)) (.dot hu 1)
      (by simp) (by simp [isDot_layerMul_iff, hu]), chainResCompl_dot hu]; simp

/-- Positive idempotents of `ChainCarrier ℬ` are the layer identities $\langle w, 1_w \rangle$. -/
@[simp] theorem layer_idemp_eq (w : ℬ.κ) :
    (⟨w, .grp 1⟩ : ChainCarrier ℬ) * ⟨w, .grp 1⟩ = ⟨w, .grp 1⟩ :=
  mk_mul_mk_eq (.grp 1) (.grp 1) (.grp 1) (mul_one 1) (by simp [isDot_layerMul_iff])

end ChainCarrier

private lemma chainResCompl_one_kappaO (hp : ℬ.part ⊥ = .o) :
    chainResCompl (1 : ChainCarrier ℬ) = 1 := by
  rw [ChainCarrier.one_eq, chainResCompl_grp_kappaO hp, inv_one]

private lemma chainResCompl_one_kappaJ (hp : ℬ.part ⊥ = .J) :
    chainResCompl (1 : ChainCarrier ℬ) = ⟨⊥, .grp (lowerNeighbor 1)⟩ := by
  rw [ChainCarrier.one_eq, chainResCompl_grp_kappaJ hp, inv_one]

private lemma chainResCompl_one_kappaI (hp : ℬ.part ⊥ = .I) :
    chainResCompl (1 : ChainCarrier ℬ) = ⟨⊥, .dot hp 1⟩ := by
  rw [ChainCarrier.one_eq, chainResCompl_grp_mem_H hp (Subgroup.one_mem _)]
  congr 2; exact Subtype.ext inv_one

private lemma no_strict_between_at_higher_layer {f c : ChainCarrier ℬ}
    (hbot : ⊥ < c.1) (hf1 : f.1 = ⊥) (hfζ : ∀ {w : ℬ.κ} (hw : ⊥ < w),
      zeta (hf1.le.trans hw.le) f.2 = 1)
    (hfc : f < c) (hc1 : c < 1) : False := by
  have hfc_ζ : (1 : ℬ.G c.1) ≤ c.2.gamma := by
    simpa only [hfζ hbot, zeta_self] using
      ChainCarrier.zeta_le_of_le hfc.le (hf1.le.trans hbot.le) (le_refl c.1)
  have hc1_ζ : c.2.gamma ≤ (1 : ℬ.G c.1) := by
    have hle := ChainCarrier.zeta_le_of_le hc1.le (le_refl c.1)
      (by rw [ChainCarrier.one_fst]; exact bot_le)
    have hr : zeta (show (1 : ChainCarrier ℬ).1 ≤ c.1 by rw [ChainCarrier.one_fst]; exact bot_le)
        (1 : ChainCarrier ℬ).2 = (1 : ℬ.G c.1) := by
      have h1 : ∀ (p : ChainCarrier ℬ) (hp : p = ⟨⊥, .grp 1⟩) (hle' : p.1 ≤ c.1),
          zeta hle' p.2 = 1 := by
        rintro p rfl hle'; simp only [zeta_grp, map_one]
      exact h1 _ ChainCarrier.one_eq _
    exact (zeta_self _).symm.trans_le (hle.trans_eq hr)
  have heq : c.2.gamma = 1 := le_antisymm hc1_ζ hfc_ζ
  rw [ChainCarrier.lt_iff_chainLt] at hfc hc1
  have hgrp : c.2.IsGrp := by
    rcases hfc with h1 | ⟨_, ⟨_, hg⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
    · rw [zeta_lt_iff_of_max_eq (by rw [hf1, max_eq_right hbot.le])
        (hf1.le.trans hbot.le) (le_refl c.1), hfζ hbot, zeta_self] at h1
      exact absurd heq h1.ne'
    · exact hg
    · exact absurd h (hf1 ▸ hbot).ne
    · exact absurd h (lt_asymm (hf1 ▸ hbot))
  have hdot : c.2.IsDot := by
    rcases hc1 with h1 | ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hd⟩⟩
    · rw [zeta_lt_iff_of_max_eq (by rw [ChainCarrier.one_fst, max_eq_left hbot.le])
        (le_refl c.1) (by rw [ChainCarrier.one_fst]; exact bot_le),
        zeta_self, ChainCarrier.one_snd, zeta_grp, map_one] at h1
      exact absurd heq h1.ne
    · exact absurd h (lt_asymm hbot)
    · rw [ChainCarrier.one_fst] at h; exact absurd h hbot.ne'
    · exact hd
  exact (LayerElem.not_isDot_iff_isGrp.mpr hgrp) hdot

/-- `ChainCarrier ℬ` is odd if and only if $\bot \in \kappa_o$. -/
theorem isOddFLe_chainCarrier_iff : IsOddFLe (ChainCarrier ℬ) ↔ ℬ.part ⊥ = .o := by
  rw [isOddFLe_iff_falsum_eq_one]
  change chainResCompl (1 : ChainCarrier ℬ) = 1 ↔ ℬ.part ⊥ = .o
  rcases hp : ℬ.part (⊥ : ℬ.κ) with _ | _ | _
  · rw [chainResCompl_one_kappaO hp]; simp
  · rw [chainResCompl_one_kappaJ hp, ChainCarrier.one_eq]
    exact ⟨fun h ↦ absurd (congrArg LayerElem.gamma (eq_of_heq (Sigma.mk.inj h).2))
      (ℬ.discrete_of_kappaJ hp 1).1.ne, fun h ↦ by cases h⟩
  · rw [chainResCompl_one_kappaI hp, ChainCarrier.one_eq]
    exact ⟨fun h ↦ by have hd := congrArg (fun p : ChainCarrier ℬ ↦ p.2.IsDot) h; simp at hd,
      fun h ↦ by cases h⟩

/-- `ChainCarrier ℬ` is even if and only if $\bot \in \kappa_J \cup \kappa_I$. -/
theorem isEvenFLe_chainCarrier_iff :
    IsEvenFLe (ChainCarrier ℬ) ↔ ℬ.part ⊥ = .J ∨ ℬ.part ⊥ = .I := by
  rw [isEvenFLe_iff_covBy_of_linear]
  change (chainResCompl (1 : ChainCarrier ℬ) ⋖ (1 : ChainCarrier ℬ)) ↔
    ℬ.part ⊥ = .J ∨ ℬ.part ⊥ = .I
  rcases hp : ℬ.part (⊥ : ℬ.κ) with _ | _ | _
  · exact ⟨fun hcov ↦ False.elim (hcov.1.ne (chainResCompl_one_kappaO hp)),
      by rintro (h | h) <;> cases h⟩
  · simp only [true_or, iff_true]; rw [chainResCompl_one_kappaJ hp, ChainCarrier.one_eq]
    refine ⟨ChainCarrier.lt_same_layer_iff.mpr (Or.inl (ℬ.discrete_of_kappaJ hp 1).1),
      fun {c} hfc hc1 ↦ ?_⟩
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ c.1) with hbot | hbot
    · cases c with | mk w ec => dsimp at hbot; subst hbot; cases ec with
      | dot hu _ => rw [hp] at hu; cases hu
      | grp g =>
        rw [ChainCarrier.lt_same_layer_iff] at hfc hc1
        simp only [LayerElem.gamma_grp, LayerElem.not_isDot_grp, false_and, and_false,
          or_false] at hfc hc1
        exact (lowerNeighbor_covBy_of_lt (ℬ.discrete_of_kappaJ hp 1).1).2 hfc hc1
    · exact no_strict_between_at_higher_layer (f := ⟨⊥, .grp (lowerNeighbor 1)⟩) hbot rfl
        (fun {w} hw ↦ ℬ.tr_lowerNeighbor_one hp hw) hfc hc1
  · simp only [or_true, iff_true]; rw [chainResCompl_one_kappaI hp, ChainCarrier.one_eq]
    refine ⟨ChainCarrier.lt_same_layer_iff.mpr (Or.inr ⟨rfl, trivial, trivial⟩),
      fun {c} hfc hc1 ↦ ?_⟩
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ c.1) with hbot | hbot
    · cases c with | mk w ec =>
      dsimp at hbot; subst hbot; rw [ChainCarrier.lt_same_layer_iff] at hfc hc1
      cases ec with
      | grp g =>
        simp only [LayerElem.gamma_dot, Subgroup.coe_one, LayerElem.gamma_grp,
          LayerElem.isDot_dot, LayerElem.isGrp_grp, and_self, and_true,
          LayerElem.not_isDot_grp, and_false, or_false] at hfc hc1
        rcases hfc with h1 | h1 <;> [exact lt_asymm h1 hc1; exact hc1.ne h1.symm]
      | dot hu a =>
        simp only [LayerElem.gamma_dot, Subgroup.coe_one, LayerElem.gamma_grp,
          LayerElem.isDot_dot, LayerElem.isGrp_grp, LayerElem.not_isGrp_dot,
          and_true, and_false, or_false] at hfc hc1
        rcases hc1 with h2 | h2 <;> [exact lt_asymm hfc h2; exact hfc.ne' h2]
    · exact no_strict_between_at_higher_layer (f := ⟨⊥, .dot hp 1⟩) hbot rfl
        (fun {w} _ ↦ by simp [zeta_def]) hfc hc1

/-- Falsum idempotency $f^2 = f$ characterizes $\bot \in \kappa_o \cup \kappa_I$. -/
theorem falsum_mul_falsum_eq_iff :
    (FLeAlgebra.falsum : ChainCarrier ℬ) * FLeAlgebra.falsum = FLeAlgebra.falsum ↔
      ℬ.part ⊥ = .o ∨ ℬ.part ⊥ = .I := by
  change chainResCompl (1 : ChainCarrier ℬ) * chainResCompl 1 = chainResCompl 1 ↔ _
  rcases hp : ℬ.part (⊥ : ℬ.κ) with _ | _ | _
  · rw [chainResCompl_one_kappaO hp, one_mul]; simp
  · rw [chainResCompl_one_kappaJ hp]
    refine ⟨fun h ↦ False.elim ?_, by rintro (h | h) <;> cases h⟩
    have hle := ChainCarrier.zeta_le_of_le h.ge (le_refl ⊥)
      (by rw [ChainCarrier.mul_fst, max_self (⊥ : ℬ.κ)])
    rw [ChainCarrier.zeta_mul _ _ (max_self (⊥ : ℬ.κ)).le] at hle
    simp only [zeta_eq_gamma, LayerElem.gamma_grp] at hle
    have hlt2 := (mul_lt_mul_iff_right (lowerNeighbor (1 : ℬ.G ⊥))).mpr
      (ℬ.discrete_of_kappaJ hp 1).1
    rw [one_mul] at hlt2; exact not_le_of_gt hlt2 hle
  · rw [chainResCompl_one_kappaI hp]; simp only [or_true, iff_true]
    exact ChainCarrier.mk_mul_mk_eq (.dot hp 1) (.dot hp 1) (.dot hp 1)
      (by simp) (by simp [isDot_layerMul_iff, hp])

/-- Every bunch chain `ChainCarrier ℬ` is either odd or even. -/
theorem isOddOrEvenFLe_chainCarrier (ℬ : BunchOfLayerGroups.{u, v}) :
    IsOddOrEvenFLe (ChainCarrier ℬ) := by
  rcases hp : ℬ.part (⊥ : ℬ.κ) with _ | _ | _
  · exact Or.inl (isOddFLe_chainCarrier_iff.mpr hp)
  · exact Or.inr (isEvenFLe_chainCarrier_iff.mpr (Or.inl hp))
  · exact Or.inr (isEvenFLe_chainCarrier_iff.mpr (Or.inr hp))

end FLeStructureAndType

end Papers.arxiv_2312_05845
