/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2310_18673.FreeDoubleModel

/-!
# Counterexample to Canonical Decomposition and Crossed-Product Form (`FreeDouble`)

Completes Example `\label{ex:notcrossedprod}` of Section 5 in Orendain–Maldonado-Herrera,
*Internalizations of decorated bicategories via $\pi_2$-indexings*
(`main.tex`, lines 3612–3692, `arXiv:2310.18673`):

1. **Bit-pair invariant on total squares (`totalSqBitPair`)**: lifts `FreeDouble.sqBitPair` to
   `TotalSq FreeDouble` and proves additive formulas for `vComp` and `hComp` as well as corner
   constraints on 0-marked squares (`zeroMarked_bitPair_cases`).
2. **Globular generation and vertical length 1**: constructs `ZeroChain` and proves
   `FreeDouble.forall_inV_one`, `FreeDouble.isGlobularlyGenerated`, and
   `FreeDouble.verticalLength_eq_one` ($\ell Q_{(B^*, B)} = 1$).
3. **4-layer counterexample square (`counterexampleSq`)**: defines
   `(-1)₀ ⊟ U_α ⊟ (-1)₁ ⊟ U_β`, computes `totalSqBitPair counterexampleSq = (1, 1)`, proves
   `not_vZeroTree_lt_four` and `not_vComp_lt_four` (no decomposition into `< 4` zero-marked
   factors), and deduces `not_hasCanonicalDecomp` and `not_isGlobular_counterexampleSq`.
4. **Non-crossed-product theorem (`StrictDoubleIso`)**: proves
   `not_strictDoubleIso_of_forall_canonicalDecomp` and deduces
   `isEmpty_strictDoubleIso_crossedProduct` ($Q_{(B^*, B)}$ is not strictly isomorphic to any
   `CrossedProduct V B e Φ`).

## Source correspondence & errata

Formalizes Example `\label{ex:notcrossedprod}` of `arXiv:2310.18673`
(`main.tex`, lines 3631–3692), under standard Lean axioms.
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2310_18673

open CategoryTheory Bicategory StrictDoubleCategory

universe w₁ w₂ v₁ v₁' v₂ v₂' u₁ u₂

section TotalBitPairSection

/-- Bit-pair invariant `(bit₀, bit₁) ∈ ZMod 2 × ZMod 2` on total squares of `FreeDouble`. -/
@[expose] def totalSqBitPair (s : TotalSq FreeDouble) : ZMod 2 × ZMod 2 :=
  FreeDouble.sqBitPair s.sq

@[simp] lemma totalSqBitPair_mk {a b a' b' : FreeDouble} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'}
    {M' : Pro a' b'} (sq : Sq M u v M') :
    totalSqBitPair ⟨M, u, v, M', sq⟩ = FreeDouble.sqBitPair sq := rfl

@[simp] lemma totalSqBitPair_ofGlobular {a b : FreeDouble} {M M' : Pro a b}
    (α : GlobularHorSq (D := FreeDouble) M M') :
    totalSqBitPair (TotalSq.ofGlobular α) = FreeDouble.sqBitPair α := rfl

@[simp] lemma totalSqBitPair_ofHId {a a' : FreeDouble} (u : a ⟶ a') :
    totalSqBitPair (TotalSq.ofHId u) = (0, 0) := rfl

@[simp] lemma totalSqBitPair_vComp {s₁ s₂ : TotalSq FreeDouble} (h : VComposable s₁ s₂) :
    totalSqBitPair (TotalSq.vComp h) = totalSqBitPair s₁ + totalSqBitPair s₂ := by
  rcases s₁ with ⟨M₁, u₁, v₁, M₁', sq₁⟩; rcases s₂ with ⟨M₂, u₂, v₂, M₂', sq₂⟩
  have h₁ := h.1; have h₂ := h.2.1; have h₃ := h.2.2
  dsimp only at h₁ h₂ h₃; subst h₁ h₂; obtain rfl : M₁' = M₂ := eq_of_heq h₃
  rw [TotalSq.vComp_mk sq₁ sq₂ h, totalSqBitPair_mk, FreeDouble.sqBitPair_vCompSq]; rfl

@[simp] lemma totalSqBitPair_hComp {s₁ s₂ : TotalSq FreeDouble} (h : HComposable s₁ s₂) :
    totalSqBitPair (TotalSq.hComp h) = totalSqBitPair s₁ + totalSqBitPair s₂ := by
  rcases s₁ with ⟨M, u, v₁, M', sq₁⟩; rcases s₂ with ⟨N, v₂, w, N', sq₂⟩
  have h₁ := h.1; have h₂ := h.2.1; have h₃ := h.2.2
  dsimp only at h₁ h₂ h₃; subst h₁ h₂; obtain rfl : v₁ = v₂ := eq_of_heq h₃
  rw [TotalSq.hComp_mk sq₁ sq₂ h, totalSqBitPair_mk, FreeDouble.sqBitPair_hCompSq]; rfl

private lemma zeroMarked_bitPair_cases {s : TotalSq FreeDouble} (hz : IsZeroMarked s) :
    totalSqBitPair s = (0, 0) ∨
      (s.a = FreeDouble.mk 0 ∧ s.a' = FreeDouble.mk 0 ∧ (totalSqBitPair s).2 = 0) ∨
      (s.a = FreeDouble.mk 1 ∧ s.a' = FreeDouble.mk 1 ∧ (totalSqBitPair s).1 = 0) := by
  rcases hz with ⟨a, b, M, M', α, rfl⟩ | ⟨a, a', u, rfl⟩
  · obtain ⟨η, rfl⟩ := FreeDouble.eq_globSq_of_globular α
    simp only [totalSqBitPair_ofGlobular, FreeDouble.sqBitPair_globSq]
    rcases a with ⟨⟨_ | _ | _ | _, ha⟩⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact Or.inl rfl
    · omega
  · exact Or.inl (totalSqBitPair_ofHId u)

end TotalBitPairSection

section VerticalLengthOneSection

private inductive ZeroStep : FreeDouble → FreeDouble → Type where
  | glob {a : FreeDouble} (η : ThreeObjZMod2.TwoCellType (FreeDouble.toBicatObj a)) :
      ZeroStep a a
  | step {a b : FreeDouble} (u : a ⟶ b) (hlt : ThinFin3.val a.as < ThinFin3.val b.as) :
      ZeroStep a b

private def ZeroStep.hom {a b : FreeDouble} : ZeroStep a b → (a ⟶ b)
  | .glob _ => 𝟙 a
  | .step u _ => u

private def ZeroStep.sq {a b : FreeDouble} :
    (s : ZeroStep a b) → Sq (hId a) s.hom s.hom (hId b)
  | .glob η => FreeDouble.globSq η
  | .step u _ => hIdSq u

private def ZeroStep.toTotalSq {a b : FreeDouble} (s : ZeroStep a b) : TotalSq FreeDouble :=
  ⟨hId a, s.hom, s.hom, hId b, s.sq⟩

private lemma ZeroStep.isZeroMarked {a b : FreeDouble} (s : ZeroStep a b) :
    IsZeroMarked s.toTotalSq := by
  cases s with
  | glob η => exact isZeroMarked_ofGlobular (FreeDouble.globSq η)
  | step u _ => exact isZeroMarked_ofHId u

private inductive ZeroChain : FreeDouble → FreeDouble → Type where
  | nil (a : FreeDouble) : ZeroChain a a
  | cons {a b c : FreeDouble} : ZeroStep a b → ZeroChain b c → ZeroChain a c

private def ZeroChain.len {a b : FreeDouble} : ZeroChain a b → ℕ
  | .nil _ => 0
  | .cons _ r => r.len + 1

private def ZeroChain.hom {a b : FreeDouble} : ZeroChain a b → (a ⟶ b)
  | .nil a => 𝟙 a
  | .cons s r => s.hom ≫ r.hom

private lemma ZeroChain.le {a b : FreeDouble} (c : ZeroChain a b) :
    ThinFin3.val a.as ≤ ThinFin3.val b.as :=
  c.hom.down

private def ZeroChain.sq {a b : FreeDouble} :
    (c : ZeroChain a b) → Sq (hId a) c.hom c.hom (hId b)
  | .nil a => vIdSq (hId a)
  | .cons s r => vCompSq s.sq r.sq

private def ZeroChain.toTotalSq {a b : FreeDouble} (c : ZeroChain a b) : TotalSq FreeDouble :=
  ⟨hId a, c.hom, c.hom, hId b, c.sq⟩

private lemma ZeroChain.inV_one {a b : FreeDouble} (c : ZeroChain a b) :
    InV FreeDouble 1 c.toTotalSq := by
  induction c with
  | nil x => exact VClosure.of (isZeroMarked_ofGlobular (vIdSq (hId x)))
  | cons s r ih =>
    have hv : VComposable s.toTotalSq r.toTotalSq := ⟨rfl, rfl, HEq.rfl⟩
    have hcomp : TotalSq.vComp hv = (ZeroChain.cons s r).toTotalSq := by
      simp only [ZeroChain.toTotalSq, ZeroStep.toTotalSq, TotalSq.vComp_mk]; rfl
    rw [← hcomp]
    exact VClosure.vComp hv (VClosure.of s.isZeroMarked) ih

private def ZeroChain.append {a b c : FreeDouble} :
    ZeroChain a b → ZeroChain b c → ZeroChain a c
  | .nil _, c₂ => c₂
  | .cons s r, c₂ => .cons s (r.append c₂)

private lemma ZeroChain.append_sq {a b c : FreeDouble} (c₁ : ZeroChain a b) (c₂ : ZeroChain b c) :
    HEq (c₁.append c₂).sq (vCompSq c₁.sq c₂.sq) := by
  induction c₁ with
  | nil x => exact (vIdSq_vCompSq c₂.sq).symm
  | cons s r ih =>
    have h1 := vCompSq_heq rfl rfl rfl rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (HEq.refl s.sq) (ih c₂)
    exact h1.trans (vCompSq_assoc s.sq r.sq c₂.sq).symm

private abbrev castVer {a b : FreeDouble} {u₁ v₁ : a ⟶ b} (w : a ⟶ b)
    (α : Sq (hId a) u₁ v₁ (hId b)) : Sq (hId a) w w (hId b) :=
  castSq rfl (Subsingleton.elim u₁ w) (Subsingleton.elim v₁ w) rfl α

private lemma castVer_heq {a b : FreeDouble} {u₁ v₁ : a ⟶ b} (w : a ⟶ b)
    (α : Sq (hId a) u₁ v₁ (hId b)) : HEq (castVer w α) α :=
  castSq_heq _ _ _ _ _

private lemma vCompSq_zero_heq {a b c : FreeDouble} {u₁ v₁ u₁' v₁' : a ⟶ b}
    {u₂ v₂ u₂' v₂' : b ⟶ c}
    {α₁ : Sq (hId a) u₁ v₁ (hId b)} {α₂ : Sq (hId a) u₁' v₁' (hId b)}
    {β₁ : Sq (hId b) u₂ v₂ (hId c)} {β₂ : Sq (hId b) u₂' v₂' (hId c)}
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) : HEq (vCompSq α₁ β₁) (vCompSq α₂ β₂) :=
  vCompSq_heq rfl rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) hα hβ

private lemma hCompSq_zero_heq {a b : FreeDouble} {u₁ v₁ w₁ u₂ v₂ w₂ : a ⟶ b}
    {α₁ : Sq (hId a) u₁ v₁ (hId b)} {γ₁ : Sq (hId a) v₁ w₁ (hId b)}
    {α₂ : Sq (hId a) u₂ v₂ (hId b)} {γ₂ : Sq (hId a) v₂ w₂ (hId b)}
    (hα : HEq α₁ α₂) (hγ : HEq γ₁ γ₂) : HEq (hCompSq α₁ γ₁) (hCompSq α₂ γ₂) :=
  hCompSq_heq rfl rfl rfl rfl (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) hα hγ

private lemma exists_zeroChain_hComp :
    ∀ (n : ℕ) {a b : FreeDouble} (c₁ c₂ : ZeroChain a b), c₁.len + c₂.len ≤ n →
      ∃ c : ZeroChain a b, HEq c.sq (hCompSq c₁.sq (castVer c₁.hom c₂.sq))
  | 0, a, b, c₁, c₂, hlen => by
    cases c₁ with
    | nil =>
      cases c₂ with
      | nil =>
        refine ⟨.nil a, (vIdSq_hCompSq_globular (vIdSq (hId a))).symm.trans ?_⟩
        exact hCompSq_zero_heq HEq.rfl (castVer_heq _ _).symm
      | cons _ _ => simp [ZeroChain.len] at hlen
    | cons _ _ => simp [ZeroChain.len] at hlen
  | n + 1, a, b, c₁, c₂, hlen => by
    cases c₁ with
    | nil =>
      cases c₂ with
      | nil =>
        refine ⟨.nil a, (vIdSq_hCompSq_globular (vIdSq (hId a))).symm.trans ?_⟩
        exact hCompSq_zero_heq HEq.rfl (castVer_heq _ _).symm
      | cons t r₂ =>
        cases t with
        | glob θ =>
          obtain ⟨c, hc⟩ := exists_zeroChain_hComp n (.nil a) r₂
            (by simp [ZeroChain.len] at hlen ⊢; omega)
          refine ⟨.cons (.glob θ) c, ?_⟩
          let gθ : GlobularHorSq (hId a) (hId a) := FreeDouble.globSq θ
          have h1 := vCompSq_zero_heq (vIdSq_hCompSq_globular gθ).symm hc
          have h2 : HEq (vCompSq (hCompSq (vIdSq (hId a)) gθ)
              (hCompSq (vIdSq (hId a)) (castVer (𝟙 a) r₂.sq)))
              (hCompSq (vCompSq (vIdSq (hId a)) (vIdSq (hId a)))
                (vCompSq gθ (castVer (𝟙 a) r₂.sq))) :=
            heq_of_eq (interchange (vIdSq (hId a)) (vIdSq (hId a))
              gθ (castVer (𝟙 a) r₂.sq)).symm
          exact h1.trans (h2.trans (hCompSq_zero_heq (vIdSq_vCompSq (vIdSq (hId a)))
            ((vCompSq_zero_heq (HEq.refl gθ) (castVer_heq (𝟙 a) r₂.sq)).trans
              (castVer_heq (𝟙 a) (vCompSq gθ r₂.sq)).symm)))
        | step u hlt => exact False.elim (by have := r₂.le; omega)
    | cons s r₁ =>
      cases s with
      | glob η =>
        obtain ⟨c, hc⟩ := exists_zeroChain_hComp n r₁ c₂
          (by simp [ZeroChain.len] at hlen ⊢; omega)
        refine ⟨.cons (.glob η) c, ?_⟩
        let gη : GlobularHorSq (hId a) (hId a) := FreeDouble.globSq η
        have h1 := vCompSq_zero_heq (hCompSq_vIdSq_globular gη).symm hc
        have h2 : HEq (vCompSq (hCompSq gη (vIdSq (hId a)))
            (hCompSq r₁.sq (castVer r₁.hom c₂.sq)))
            (hCompSq (vCompSq gη r₁.sq)
              (vCompSq (vIdSq (hId a)) (castVer r₁.hom c₂.sq))) :=
          heq_of_eq (interchange gη r₁.sq
            (vIdSq (hId a)) (castVer r₁.hom c₂.sq)).symm
        exact h1.trans (h2.trans (hCompSq_zero_heq (HEq.refl (vCompSq gη r₁.sq))
          (((vIdSq_vCompSq (castVer r₁.hom c₂.sq)).trans
            (castVer_heq r₁.hom c₂.sq)).trans
            (castVer_heq (𝟙 a ≫ r₁.hom) c₂.sq).symm)))
      | step u₁ hlt₁ =>
        cases c₂ with
        | nil => exact False.elim (by have := r₁.le; omega)
        | cons t r₂ =>
          cases t with
          | glob θ =>
            obtain ⟨c, hc⟩ := exists_zeroChain_hComp n (.cons (.step u₁ hlt₁) r₁) r₂
              (by simp [ZeroChain.len] at hlen ⊢; omega)
            refine ⟨.cons (.glob θ) c, ?_⟩
            let gθ : GlobularHorSq (hId a) (hId a) := FreeDouble.globSq θ
            have h1 := vCompSq_zero_heq (vIdSq_hCompSq_globular gθ).symm hc
            have h2 : HEq (vCompSq (hCompSq (vIdSq (hId a)) gθ)
                (hCompSq (ZeroChain.cons (.step u₁ hlt₁) r₁).sq
                  (castVer (ZeroChain.cons (.step u₁ hlt₁) r₁).hom r₂.sq)))
                (hCompSq (vCompSq (vIdSq (hId a)) (ZeroChain.cons (.step u₁ hlt₁) r₁).sq)
                  (vCompSq gθ
                    (castVer (ZeroChain.cons (.step u₁ hlt₁) r₁).hom r₂.sq))) :=
              heq_of_eq (interchange (vIdSq (hId a)) (ZeroChain.cons (.step u₁ hlt₁) r₁).sq
                gθ (castVer (ZeroChain.cons (.step u₁ hlt₁) r₁).hom r₂.sq)).symm
            exact h1.trans (h2.trans (hCompSq_zero_heq
              (vIdSq_vCompSq (ZeroChain.cons (.step u₁ hlt₁) r₁).sq)
              ((vCompSq_zero_heq (HEq.refl gθ)
                (castVer_heq (ZeroChain.cons (.step u₁ hlt₁) r₁).hom r₂.sq)).trans
                (castVer_heq (ZeroChain.cons (.step u₁ hlt₁) r₁).hom
                  (vCompSq gθ r₂.sq)).symm)))
          | step u₂ hlt₂ =>
            rename_i x₁ y₁
            rcases lt_trichotomy (ThinFin3.val x₁.as) (ThinFin3.val y₁.as) with hlt | heq | hgt
            · let w : x₁ ⟶ y₁ := ⟨Nat.le_of_lt hlt⟩
              let c₂' : ZeroChain x₁ b := .cons (.step w hlt) r₂
              obtain ⟨c, hc⟩ := exists_zeroChain_hComp n r₁ c₂'
                (by simp [ZeroChain.len, c₂'] at hlen ⊢; omega)
              refine ⟨.cons (.step u₁ hlt₁) c, ?_⟩
              have h1 := vCompSq_zero_heq (hIdSq_hCompSq (hIdSq u₁)).symm hc
              have h2 : HEq (vCompSq (hCompSq (hIdSq u₁) (hIdSq u₁))
                  (hCompSq r₁.sq (castVer r₁.hom c₂'.sq)))
                  (hCompSq (vCompSq (hIdSq u₁) r₁.sq)
                    (vCompSq (hIdSq u₁) (castVer r₁.hom c₂'.sq))) :=
                heq_of_eq (interchange (hIdSq u₁) r₁.sq (hIdSq u₁) (castVer r₁.hom c₂'.sq)).symm
              have hw : HEq (vCompSq (hIdSq u₁) (castVer r₁.hom c₂'.sq))
                  (castVer (ZeroChain.cons (.step u₁ hlt₁) r₁).hom
                    (ZeroChain.cons (.step u₂ hlt₂) r₂).sq) :=
                (vCompSq_zero_heq HEq.rfl (castVer_heq _ _)).trans
                  (((vCompSq_assoc (hIdSq u₁) (hIdSq w) r₂.sq).symm.trans
                    (vCompSq_zero_heq (heq_of_eq (hIdSq_comp u₁ w).symm) HEq.rfl)).trans
                    (castVer_heq _ _).symm)
              exact h1.trans (h2.trans (hCompSq_zero_heq HEq.rfl hw))
            · obtain rfl : x₁ = y₁ := FreeDouble.ext (Fin.ext heq)
              obtain ⟨c, hc⟩ := exists_zeroChain_hComp n r₁ r₂
                (by simp [ZeroChain.len] at hlen ⊢; omega)
              refine ⟨.cons (.step u₁ hlt₁) c, ?_⟩
              have hu₂ : u₂ = u₁ := Subsingleton.elim _ _
              have h1 := vCompSq_zero_heq (hIdSq_hCompSq (hIdSq u₁)).symm hc
              have h2 : HEq (vCompSq (hCompSq (hIdSq u₁) (hIdSq u₁))
                  (hCompSq r₁.sq (castVer r₁.hom r₂.sq)))
                  (hCompSq (vCompSq (hIdSq u₁) r₁.sq)
                    (vCompSq (hIdSq u₁) (castVer r₁.hom r₂.sq))) :=
                heq_of_eq (interchange (hIdSq u₁) r₁.sq (hIdSq u₁) (castVer r₁.hom r₂.sq)).symm
              have h12 : HEq (hIdSq u₁) (hIdSq u₂) := by cases hu₂; exact HEq.rfl
              have hw : HEq (vCompSq (hIdSq u₁) (castVer r₁.hom r₂.sq))
                  (castVer (ZeroChain.cons (.step u₁ hlt₁) r₁).hom
                    (ZeroChain.cons (.step u₂ hlt₂) r₂).sq) :=
                (vCompSq_zero_heq h12 (castVer_heq r₁.hom r₂.sq)).trans
                  (castVer_heq (ZeroChain.cons (.step u₁ hlt₁) r₁).hom
                    (vCompSq (hIdSq u₂) r₂.sq)).symm
              exact h1.trans (h2.trans (hCompSq_zero_heq HEq.rfl hw))
            · let w : y₁ ⟶ x₁ := ⟨Nat.le_of_lt hgt⟩
              let c₁' : ZeroChain y₁ b := .cons (.step w hgt) r₁
              obtain ⟨c, hc⟩ := exists_zeroChain_hComp n c₁' r₂
                (by simp [ZeroChain.len, c₁'] at hlen ⊢; omega)
              refine ⟨.cons (.step u₂ hlt₂) c, ?_⟩
              have h1 := vCompSq_zero_heq (hIdSq_hCompSq (hIdSq u₂)).symm hc
              have h2 : HEq (vCompSq (hCompSq (hIdSq u₂) (hIdSq u₂))
                  (hCompSq c₁'.sq (castVer c₁'.hom r₂.sq)))
                  (hCompSq (vCompSq (hIdSq u₂) c₁'.sq)
                    (vCompSq (hIdSq u₂) (castVer c₁'.hom r₂.sq))) :=
                heq_of_eq (interchange (hIdSq u₂) c₁'.sq (hIdSq u₂) (castVer c₁'.hom r₂.sq)).symm
              have hw₁ : HEq (vCompSq (hIdSq u₂) c₁'.sq)
                  (ZeroChain.cons (.step u₁ hlt₁) r₁).sq :=
                (vCompSq_assoc (hIdSq u₂) (hIdSq w) r₁.sq).symm.trans
                  (vCompSq_zero_heq (heq_of_eq (hIdSq_comp u₂ w).symm) HEq.rfl)
              have hw₂ : HEq (vCompSq (hIdSq u₂) (castVer c₁'.hom r₂.sq))
                  (castVer (ZeroChain.cons (.step u₁ hlt₁) r₁).hom
                    (ZeroChain.cons (.step u₂ hlt₂) r₂).sq) :=
                (vCompSq_zero_heq HEq.rfl (castVer_heq _ _)).trans (castVer_heq _ _).symm
              exact h1.trans (h2.trans (hCompSq_zero_heq hw₁ hw₂))

private lemma exists_zeroChain {a b a' b' : FreeDouble} {M : Pro a b} {u : a ⟶ a'} {v : b ⟶ b'}
    {M' : Pro a' b'} (sq : Sq M u v M') :
    ∃ c : ZeroChain a a', HEq c.sq sq := by
  induction sq using FreeDouble.sq_ind with
  | hglob η =>
    rename_i x y Mx Mx'; have hxy : x = y := FreeDouble.eq_of_pro Mx; subst y
    exact ⟨.cons (.glob η) (.nil x),
      (vCompSq_vIdSq (FreeDouble.globSq η)).trans
        (heq_of_eq (by obtain rfl : Mx = hId x := Subsingleton.elim _ _
                       obtain rfl : Mx' = hId x := Subsingleton.elim _ _; rfl))⟩
  | hhid u₀ =>
    rename_i x x'
    rcases Nat.eq_or_lt_of_le u₀.down with heq | hlt
    · obtain rfl : x = x' := FreeDouble.ext (Fin.ext heq)
      obtain rfl : u₀ = 𝟙 x := Subsingleton.elim _ _
      exact ⟨.nil x, heq_of_eq (hIdSq_id x).symm⟩
    · exact ⟨.cons (.step u₀ hlt) (.nil x'), vCompSq_vIdSq (hIdSq u₀)⟩
  | hvComp ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hc₁⟩; rcases ih₂ with ⟨c₂, hc₂⟩
    refine ⟨c₁.append c₂, (c₁.append_sq c₂).trans ?_⟩
    rename_i x y x' y' x'' y'' M₀ M₁ M₂ u₀ v₀ u₁ v₁ _ _
    have hxy : x = y := FreeDouble.eq_of_pro M₀; subst y
    have hx'y' : x' = y' := FreeDouble.eq_of_pro M₁; subst y'
    have hx''y'' : x'' = y'' := FreeDouble.eq_of_pro M₂; subst y''
    exact vCompSq_heq (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) hc₁ hc₂
  | hhComp ih₁ ih₂ =>
    rename_i x y z x' y' z' M₀ N₀ M₀' N₀' u₀ v₀ w₀ α₀ γ₀
    have hxy : x = y := FreeDouble.eq_of_pro M₀; have hyz : y = z := FreeDouble.eq_of_pro N₀
    have hx'y' : x' = y' := FreeDouble.eq_of_pro M₀'
    have hy'z' : y' = z' := FreeDouble.eq_of_pro N₀'
    subst y z y' z'
    rcases ih₁ with ⟨c₁, hc₁⟩; rcases ih₂ with ⟨c₂, hc₂⟩
    obtain ⟨c, hc⟩ := exists_zeroChain_hComp (c₁.len + c₂.len) c₁ c₂ le_rfl
    refine ⟨c, hc.trans ?_⟩
    exact hCompSq_heq (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _) hc₁ ((castVer_heq c₁.hom c₂.sq).trans hc₂)

/-- Every total square of `FreeDouble` belongs to the first vertical stage `InV FreeDouble 1`. -/
theorem FreeDouble.forall_inV_one (s : TotalSq FreeDouble) : InV FreeDouble 1 s := by
  rcases s with ⟨M, u, v, M', sq⟩
  rename_i a b a' b'
  have hab : a = b := FreeDouble.eq_of_pro M; have ha'b' : a' = b' := FreeDouble.eq_of_pro M'
  subst b b'
  obtain ⟨c, hc⟩ := exists_zeroChain sq
  have hs : c.toTotalSq = ⟨M, u, v, M', sq⟩ :=
    TotalSq.ext rfl rfl rfl rfl (heq_of_eq (Subsingleton.elim _ _))
      (heq_of_eq (Subsingleton.elim _ _)) (heq_of_eq (Subsingleton.elim _ _))
      (heq_of_eq (Subsingleton.elim _ _)) hc
  rw [← hs]
  exact c.inV_one

/-- `FreeDouble` ($Q_{(B^*, B)}$) is globularly generated. -/
theorem FreeDouble.isGlobularlyGenerated : IsGlobularlyGenerated FreeDouble := fun s ↦
  inGlobGen_iff_exists_inV.mpr ⟨0, FreeDouble.forall_inV_one s⟩

/-- The vertical length of `FreeDouble` ($Q_{(B^*, B)}$) equals `1`. -/
theorem FreeDouble.verticalLength_eq_one : verticalLength FreeDouble = 1 :=
  verticalLength_eq_one_of_forall_inV_one fun s _ ↦ FreeDouble.forall_inV_one s

end VerticalLengthOneSection

section CounterexampleSection

/-- Tree of vertically composed `IsZeroMarked` squares with leaf count `n`. -/
inductive VZeroTree : TotalSq FreeDouble → ℕ → Prop where
  | of_zeroMarked {s : TotalSq FreeDouble} : IsZeroMarked s → VZeroTree s 1
  | vComp {s₁ s₂ : TotalSq FreeDouble} (h : VComposable s₁ s₂) {n₁ n₂ : ℕ} :
      VZeroTree s₁ n₁ → VZeroTree s₂ n₂ → VZeroTree (TotalSq.vComp h) (n₁ + n₂)

private def minLen (x y : ℕ) (b₁ b₂ : Bool) : ℕ :=
  if x = 0 ∧ y = 0 then if b₂ then 10 else if b₁ then 1 else 0
  else if x = 1 ∧ y = 1 then if b₁ then 10 else if b₂ then 1 else 0
  else if x = 2 ∧ y = 2 then if b₁ || b₂ then 10 else 0
  else if x = 0 ∧ y = 1 then 1 + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)
  else if x = 1 ∧ y = 2 then if b₁ then 10 else 1 + (if b₂ then 1 else 0)
  else if x = 0 ∧ y = 2 then
    if b₂ then 3 + (if b₁ then 1 else 0) else 1 + (if b₁ then 1 else 0)
  else 0

private lemma minLen_triangle (x y z : Fin 3) (hxy : Fin.val x ≤ Fin.val y)
    (hyz : Fin.val y ≤ Fin.val z) (b₁ b₂ c₁ c₂ : Bool) :
    minLen (Fin.val x) (Fin.val z) (xor b₁ c₁) (xor b₂ c₂) ≤
      minLen (Fin.val x) (Fin.val y) b₁ b₂ + minLen (Fin.val y) (Fin.val z) c₁ c₂ := by
  revert x y z hxy hyz b₁ b₂ c₁ c₂; decide

private lemma zmod2_add_ne_zero (a b : ZMod 2) :
    decide (a + b ≠ 0) = xor (decide (a ≠ 0)) (decide (b ≠ 0)) := by
  revert a b; decide

private lemma totalSq_vComp_a {s₁ s₂ : TotalSq FreeDouble} (h : VComposable s₁ s₂) :
    (TotalSq.vComp h).a = s₁.a := by
  rcases s₁ with ⟨M₁, u₁, v₁, M₁', sq₁⟩; rcases s₂ with ⟨M₂, u₂, v₂, M₂', sq₂⟩
  have h₁ := h.1; have h₂ := h.2.1; have h₃ := h.2.2
  dsimp only at h₁ h₂ h₃; subst h₁ h₂; obtain rfl : M₁' = M₂ := eq_of_heq h₃
  rw [TotalSq.vComp_mk sq₁ sq₂ h]

private lemma totalSq_vComp_a' {s₁ s₂ : TotalSq FreeDouble} (h : VComposable s₁ s₂) :
    (TotalSq.vComp h).a' = s₂.a' := by
  rcases s₁ with ⟨M₁, u₁, v₁, M₁', sq₁⟩; rcases s₂ with ⟨M₂, u₂, v₂, M₂', sq₂⟩
  have h₁ := h.1; have h₂ := h.2.1; have h₃ := h.2.2
  dsimp only at h₁ h₂ h₃; subst h₁ h₂; obtain rfl : M₁' = M₂ := eq_of_heq h₃
  rw [TotalSq.vComp_mk sq₁ sq₂ h]

private lemma minLen_le_one_of_isZeroMarked {s : TotalSq FreeDouble} (hz : IsZeroMarked s) :
    minLen (Fin.val s.a.as) (Fin.val s.a'.as)
      (decide ((totalSqBitPair s).1 ≠ 0)) (decide ((totalSqBitPair s).2 ≠ 0)) ≤ 1 := by
  rcases zeroMarked_bitPair_cases hz with h0 | ⟨ha, ha', hb₂⟩ | ⟨ha, ha', hb₁⟩
  · have h1 : decide ((totalSqBitPair s).1 ≠ 0) = false := by simp [h0]
    have h2 : decide ((totalSqBitPair s).2 ≠ 0) = false := by simp [h0]
    rw [h1, h2]
    have this : ∀ x y : Fin 3, Fin.val x ≤ Fin.val y →
        minLen (Fin.val x) (Fin.val y) false false ≤ 1 := by decide
    exact this s.a.as s.a'.as s.u.down
  · have h2 : decide ((totalSqBitPair s).2 ≠ 0) = false := by simp [hb₂]
    rw [ha, ha', h2]
    change minLen 0 0 _ false ≤ 1
    cases decide ((totalSqBitPair s).1 ≠ 0) <;> decide
  · have h1 : decide ((totalSqBitPair s).1 ≠ 0) = false := by simp [hb₁]
    rw [ha, ha', h1]
    change minLen 1 1 false _ ≤ 1
    cases decide ((totalSqBitPair s).2 ≠ 0) <;> decide

private lemma minLen_le_of_vZeroTree {s : TotalSq FreeDouble} {n : ℕ} (h : VZeroTree s n) :
    minLen (Fin.val s.a.as) (Fin.val s.a'.as)
      (decide ((totalSqBitPair s).1 ≠ 0)) (decide ((totalSqBitPair s).2 ≠ 0)) ≤ n := by
  induction h with
  | of_zeroMarked hz => exact minLen_le_one_of_isZeroMarked hz
  | @vComp s₁ s₂ hc n₁ n₂ _ _ ih₁ ih₂ =>
    have hxy : Fin.val s₁.a.as ≤ Fin.val s₁.a'.as := s₁.u.down
    have hyz : Fin.val s₂.a.as ≤ Fin.val s₂.a'.as := s₂.u.down
    have htri := minLen_triangle s₁.a.as s₁.a'.as s₂.a'.as hxy (hc.1 ▸ hyz)
      (decide ((totalSqBitPair s₁).1 ≠ 0)) (decide ((totalSqBitPair s₁).2 ≠ 0))
      (decide ((totalSqBitPair s₂).1 ≠ 0)) (decide ((totalSqBitPair s₂).2 ≠ 0))
    rw [totalSq_vComp_a hc, totalSq_vComp_a' hc, totalSqBitPair_vComp,
      Prod.fst_add, Prod.snd_add, zmod2_add_ne_zero, zmod2_add_ne_zero]
    have hc1 : s₁.a'.as = s₂.a.as := congrArg FreeDouble.as hc.1
    rw [← hc1] at ih₂
    exact htri.trans (Nat.add_le_add ih₁ ih₂)

/-- The 4-layer square `(-1)₀ ⊟ U_α ⊟ (-1)₁ ⊟ U_β` in `FreeDouble`. -/
@[expose] def counterexampleSq : TotalSq FreeDouble :=
  let g₀ := FreeDouble.globSq (a := FreeDouble.mk 0) (b := FreeDouble.mk 0)
    (M := hId _) (M' := hId _) ThreeObjZMod2.negOne0
  let g₁ := FreeDouble.globSq (a := FreeDouble.mk 1) (b := FreeDouble.mk 1)
    (M := hId _) (M' := hId _) ThreeObjZMod2.negOne1
  ⟨hId (FreeDouble.mk 0), FreeDouble.alpha01 ≫ FreeDouble.beta12,
    FreeDouble.alpha01 ≫ FreeDouble.beta12, hId (FreeDouble.mk 2),
    vCompSq (vCompSq (vCompSq g₀ (hIdSq FreeDouble.alpha01)) g₁) (hIdSq FreeDouble.beta12)⟩

/-- The bit-pair invariant of `counterexampleSq` equals `(1, 1)`. -/
@[simp] theorem totalSqBitPair_counterexampleSq : totalSqBitPair counterexampleSq = (1, 1) := rfl

/-- `counterexampleSq` cannot be written as any vertical tree of fewer than 4 `IsZeroMarked`
squares. -/
theorem not_vZeroTree_lt_four {n : ℕ} (hn : n < 4) : ¬ VZeroTree counterexampleSq n := by
  intro h
  have hmin := minLen_le_of_vZeroTree h
  have ha : counterexampleSq.a = FreeDouble.mk 0 := rfl
  have ha' : counterexampleSq.a' = FreeDouble.mk 2 := rfl
  rw [ha, ha', totalSqBitPair_counterexampleSq] at hmin
  have h4 : minLen 0 2 (decide ((1 : ZMod 2) ≠ 0)) (decide ((1 : ZMod 2) ≠ 0)) = 4 := by decide
  change minLen 0 2 (decide ((1 : ZMod 2) ≠ 0)) (decide ((1 : ZMod 2) ≠ 0)) ≤ n at hmin
  omega

/-- `counterexampleSq` cannot be written as a vertical composite of 1, 2, or 3 `IsZeroMarked`
squares in any parenthesization. -/
theorem not_vComp_lt_four :
    (∀ {g₁ : TotalSq FreeDouble}, IsZeroMarked g₁ → counterexampleSq ≠ g₁) ∧
    (∀ {g₁ g₂ : TotalSq FreeDouble} (h₁₂ : VComposable g₁ g₂),
      IsZeroMarked g₁ → IsZeroMarked g₂ → counterexampleSq ≠ TotalSq.vComp h₁₂) ∧
    (∀ {g₁ g₂ g₃ : TotalSq FreeDouble} (h₁₂ : VComposable g₁ g₂)
      (h₃ : VComposable (TotalSq.vComp h₁₂) g₃),
      IsZeroMarked g₁ → IsZeroMarked g₂ → IsZeroMarked g₃ →
      counterexampleSq ≠ TotalSq.vComp h₃) ∧
    (∀ {g₁ g₂ g₃ : TotalSq FreeDouble} (h₂₃ : VComposable g₂ g₃)
      (h₁ : VComposable g₁ (TotalSq.vComp h₂₃)),
      IsZeroMarked g₁ → IsZeroMarked g₂ → IsZeroMarked g₃ →
      counterexampleSq ≠ TotalSq.vComp h₁) :=
  ⟨fun h1 heq ↦ not_vZeroTree_lt_four (by decide : 1 < 4) (heq ▸ VZeroTree.of_zeroMarked h1),
   fun h₁₂ h1 h2 heq ↦ not_vZeroTree_lt_four (by decide : 2 < 4)
     (heq ▸ VZeroTree.vComp h₁₂ (VZeroTree.of_zeroMarked h1) (VZeroTree.of_zeroMarked h2)),
   fun h₁₂ h₃ h1 h2 h3 heq ↦ not_vZeroTree_lt_four (by decide : 3 < 4)
     (heq ▸ VZeroTree.vComp h₃ (VZeroTree.vComp h₁₂ (VZeroTree.of_zeroMarked h1)
       (VZeroTree.of_zeroMarked h2)) (VZeroTree.of_zeroMarked h3)),
   fun h₂₃ h₁ h1 h2 h3 heq ↦ not_vZeroTree_lt_four (by decide : 3 < 4)
     (heq ▸ VZeroTree.vComp h₁ (VZeroTree.of_zeroMarked h1)
       (VZeroTree.vComp h₂₃ (VZeroTree.of_zeroMarked h2) (VZeroTree.of_zeroMarked h3)))⟩

/-- `counterexampleSq` does not admit a canonical decomposition. -/
theorem not_hasCanonicalDecomp : ¬ HasCanonicalDecomp counterexampleSq := by
  rintro ⟨a, a', f, M, M', φ₁, φ₂, hcanon⟩
  refine not_vZeroTree_lt_four (by decide : 3 < 4) ?_
  rw [hcanon]
  exact VZeroTree.vComp _
    (VZeroTree.vComp _ (VZeroTree.of_zeroMarked (isZeroMarked_ofGlobular φ₁))
      (VZeroTree.of_zeroMarked (isZeroMarked_ofHId f)))
    (VZeroTree.of_zeroMarked (isZeroMarked_ofGlobular φ₂))

/-- `counterexampleSq` is not globular. -/
theorem not_isGlobular_counterexampleSq : ¬ IsGlobular counterexampleSq := fun hg ↦
  not_vZeroTree_lt_four (by decide : 1 < 4) (VZeroTree.of_zeroMarked (Or.inl hg))

end CounterexampleSection

section StrictDoubleIsoSection

/-- Strict isomorphism between two strict double categories, consisting of mutually inverse
`StrictDoubleFunctor`s preserving objects, vertical morphisms, proarrows, and squares strictly. -/
structure StrictDoubleIso (D₁ : Type u₁) [StrictDoubleCategory.{w₁, v₁, v₁'} D₁]
    (D₂ : Type u₂) [StrictDoubleCategory.{w₂, v₂, v₂'} D₂] where
  /-- Forward strict double functor `D₁ → D₂`. -/
  toFun : StrictDoubleFunctor D₁ D₂
  /-- Inverse strict double functor `D₂ → D₁`. -/
  invFun : StrictDoubleFunctor D₂ D₁
  /-- Left inverse identity `toFun.comp invFun = StrictDoubleFunctor.id D₁`. -/
  left_inv : toFun.comp invFun = StrictDoubleFunctor.id D₁
  /-- Right inverse identity `invFun.comp toFun = StrictDoubleFunctor.id D₂`. -/
  right_inv : invFun.comp toFun = StrictDoubleFunctor.id D₂

/-- Action of a strict double functor `F : StrictDoubleFunctor D₁ D₂` on `TotalSq D₁`. -/
def mapTotalSq {D₁ : Type u₁} [StrictDoubleCategory.{w₁, v₁, v₁'} D₁]
    {D₂ : Type u₂} [StrictDoubleCategory.{w₂, v₂, v₂'} D₂]
    (F : StrictDoubleFunctor D₁ D₂) (s : TotalSq D₁) : TotalSq D₂ :=
  ⟨F.mapPro s.M, F.map s.u, F.map s.v, F.mapPro s.M', F.mapSq s.sq⟩

private lemma mapTotalSq_id {D₁ : Type u₁} [StrictDoubleCategory.{w₁, v₁, v₁'} D₁]
    (s : TotalSq D₁) : mapTotalSq (StrictDoubleFunctor.id D₁) s = s := rfl

private lemma mapTotalSq_comp {D₁ : Type u₁} [StrictDoubleCategory.{w₁, v₁, v₁'} D₁]
    {D₂ : Type u₂} [StrictDoubleCategory.{w₂, v₂, v₂'} D₂]
    {D₃ : Type*} [StrictDoubleCategory D₃]
    (F : StrictDoubleFunctor D₁ D₂) (G : StrictDoubleFunctor D₂ D₃) (s : TotalSq D₁) :
    mapTotalSq (F.comp G) s = mapTotalSq G (mapTotalSq F s) := rfl

private lemma isGlobular_mapTotalSq {D₁ : Type u₁} [StrictDoubleCategory.{w₁, v₁, v₁'} D₁]
    {D₂ : Type u₂} [StrictDoubleCategory.{w₂, v₂, v₂'} D₂]
    (F : StrictDoubleFunctor D₁ D₂) {s : TotalSq D₁} (hs : IsGlobular s) :
    IsGlobular (mapTotalSq F s) := by
  rcases hs with ⟨a, b, M, M', α, rfl⟩
  refine ⟨F.obj a, F.obj b, F.mapPro M, F.mapPro M', F.mapGlobularHorSq α, ?_⟩
  exact TotalSq.ext rfl rfl rfl rfl HEq.rfl (heq_of_eq (F.map_id a)) (heq_of_eq (F.map_id b))
    HEq.rfl (F.mapGlobularHorSq_heq α).symm

private lemma totalSq_vComp_left_eq {D : Type*} [StrictDoubleCategory D]
    {s₁ s₁' s₂ : TotalSq D} (h : VComposable s₁ s₂) (h' : VComposable s₁' s₂)
    (heq : s₁ = s₁') : TotalSq.vComp h = TotalSq.vComp h' := by
  subst heq; rfl

private lemma hasCanonicalDecomp_mapTotalSq {D₁ : Type u₁} [StrictDoubleCategory.{w₁, v₁, v₁'} D₁]
    {D₂ : Type u₂} [StrictDoubleCategory.{w₂, v₂, v₂'} D₂]
    (F : StrictDoubleFunctor D₁ D₂) {s : TotalSq D₁} (hs : HasCanonicalDecomp s) :
    HasCanonicalDecomp (mapTotalSq F s) := by
  rcases hs with ⟨a, a', f, M, M', φ₁, φ₂, rfl⟩
  let ψ₁ : GlobularHorSq (F.mapPro M) (hId (F.obj a)) :=
    castSq rfl rfl rfl (F.mapPro_hId a) (F.mapGlobularHorSq φ₁)
  let ψ₂ : GlobularHorSq (hId (F.obj a')) (F.mapPro M') :=
    castSq (F.mapPro_hId a') rfl rfl rfl (F.mapGlobularHorSq φ₂)
  refine ⟨F.obj a, F.obj a', F.map f, F.mapPro M, F.mapPro M', ψ₁, ψ₂, ?_⟩
  have hs0 : TotalSq.vComp (s₁ := TotalSq.ofGlobular φ₁) (s₂ := TotalSq.ofHId f)
      ⟨rfl, rfl, HEq.rfl⟩ = ⟨M, 𝟙 a ≫ f, 𝟙 a ≫ f, hId a', vCompSq φ₁ (hIdSq f)⟩ :=
    TotalSq.vComp_mk φ₁ (hIdSq f) _
  have hs1 : TotalSq.vComp (s₁ := TotalSq.vComp (s₁ := TotalSq.ofGlobular φ₁)
      (s₂ := TotalSq.ofHId f) ⟨rfl, rfl, HEq.rfl⟩) (s₂ := TotalSq.ofGlobular φ₂)
      ⟨rfl, rfl, HEq.rfl⟩ =
      ⟨M, (𝟙 a ≫ f) ≫ 𝟙 a', (𝟙 a ≫ f) ≫ 𝟙 a', M', vCompSq (vCompSq φ₁ (hIdSq f)) φ₂⟩ :=
    (totalSq_vComp_left_eq _ ⟨rfl, rfl, HEq.rfl⟩ hs0).trans
      (TotalSq.vComp_mk (vCompSq φ₁ (hIdSq f)) φ₂ _)
  have ht0 : TotalSq.vComp (s₁ := TotalSq.ofGlobular ψ₁) (s₂ := TotalSq.ofHId (F.map f))
      ⟨rfl, rfl, HEq.rfl⟩ = ⟨F.mapPro M, 𝟙 (F.obj a) ≫ F.map f, 𝟙 (F.obj a) ≫ F.map f,
        hId (F.obj a'), vCompSq ψ₁ (hIdSq (F.map f))⟩ :=
    TotalSq.vComp_mk ψ₁ (hIdSq (F.map f)) _
  have ht1 : TotalSq.vComp (s₁ := TotalSq.vComp (s₁ := TotalSq.ofGlobular ψ₁)
      (s₂ := TotalSq.ofHId (F.map f)) ⟨rfl, rfl, HEq.rfl⟩) (s₂ := TotalSq.ofGlobular ψ₂)
      ⟨rfl, rfl, HEq.rfl⟩ =
      ⟨F.mapPro M, (𝟙 (F.obj a) ≫ F.map f) ≫ 𝟙 (F.obj a'),
        (𝟙 (F.obj a) ≫ F.map f) ≫ 𝟙 (F.obj a'), F.mapPro M',
        vCompSq (vCompSq ψ₁ (hIdSq (F.map f))) ψ₂⟩ :=
    (totalSq_vComp_left_eq _ ⟨rfl, rfl, HEq.rfl⟩ ht0).trans
      (TotalSq.vComp_mk (vCompSq ψ₁ (hIdSq (F.map f))) ψ₂ _)
  rw [hs1, ht1]
  simp only [mapTotalSq]
  refine TotalSq.ext rfl rfl rfl rfl HEq.rfl
    (heq_of_eq (by simp only [Category.id_comp, Category.comp_id]))
    (heq_of_eq (by simp only [Category.id_comp, Category.comp_id])) HEq.rfl ?_
  have h1 : HEq ψ₁ (F.mapSq φ₁) :=
    (castSq_heq rfl rfl rfl (F.mapPro_hId a) (F.mapGlobularHorSq φ₁)).trans
      (F.mapGlobularHorSq_heq φ₁)
  have h2 : HEq ψ₂ (F.mapSq φ₂) :=
    (castSq_heq (F.mapPro_hId a') rfl rfl rfl (F.mapGlobularHorSq φ₂)).trans
      (F.mapGlobularHorSq_heq φ₂)
  have hmid := vCompSq_heq rfl (F.mapPro_hId a).symm (F.mapPro_hId a').symm
    (F.map_id a).symm (F.map_id a).symm rfl rfl h1 (F.mapSq_hIdSq f).symm
  have hall := vCompSq_heq rfl (F.mapPro_hId a').symm rfl
    (by simp only [Category.id_comp])
    (by simp only [Category.id_comp]) (F.map_id a').symm (F.map_id a').symm
    (hmid.trans (F.mapSq_vCompSq φ₁ (hIdSq f)).symm) h2
  exact (F.mapSq_vCompSq (vCompSq φ₁ (hIdSq f)) φ₂).trans hall.symm

/-- No strict double category `D` in which every non-globular square admits a canonical
decomposition can be strictly isomorphic to `FreeDouble`. -/
theorem not_strictDoubleIso_of_forall_canonicalDecomp
    {D : Type u₁} [StrictDoubleCategory.{w₁, v₁, v₁'} D]
    (hD : ∀ t : TotalSq D, ¬ IsGlobular t → HasCanonicalDecomp t) :
    IsEmpty (StrictDoubleIso FreeDouble D) := by
  refine ⟨fun e ↦ ?_⟩
  let t : TotalSq D := mapTotalSq e.toFun counterexampleSq
  have hround : mapTotalSq e.invFun t = counterexampleSq := by
    rw [← mapTotalSq_comp, e.left_inv, mapTotalSq_id]
  have hng : ¬ IsGlobular t := fun hgt ↦
    not_isGlobular_counterexampleSq (hround ▸ isGlobular_mapTotalSq e.invFun hgt)
  exact not_hasCanonicalDecomp (hround ▸ hasCanonicalDecomp_mapTotalSq e.invFun (hD t hng))

/-- `FreeDouble` ($Q_{(B^*, B)}$) is not strictly isomorphic to `CrossedProduct V B e Φ` for any
decorated bicategory `(V, B)` and `π₂`-indexing `Φ`. -/
theorem isEmpty_strictDoubleIso_crossedProduct
    {V : Type u₁} [Category.{v₁} V]
    {B : Type u₂} [Bicategory.{w₁, v₂} B] [Bicategory.Strict B]
    {e : V ≃ B} {Φ : PiTwoIndexing V B e} :
    IsEmpty (StrictDoubleIso FreeDouble (CrossedProduct V B e Φ)) :=
  not_strictDoubleIso_of_forall_canonicalDecomp CrossedProduct.hasCanonicalDecomp_of_not_isGlobular

end StrictDoubleIsoSection

end Papers.arxiv_2310_18673
