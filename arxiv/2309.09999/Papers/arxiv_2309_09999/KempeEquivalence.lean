module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.BlockTreeAndSwitching
public import Papers.arxiv_2309_09999.EDiamond

import Papers.arxiv_2309_09999.CycleSeparation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Kempe Skeleton Equivalence and Lemma `thm:rCijrCLk` (`RGB2_nolineno.tex:257-305, 372-380`)

Formalizes skeleton equivalence, $\Sigma$-extension equivalence, major red blocks/canal lines,
and Lemma `thm:rCijrCLk` from Section 10 of `arXiv:2309.09999v1` (Examples 10.7 and 10.9, the
two-orbit classification, Subsection 10.4, and the L165 typo refutation continue in
`KempeOrbitsAndExtensions.lean`):

* **Skeleton equivalence & $\Sigma$-extension equivalence (`RGB2_nolineno.tex:264, 372-380`)**:
  `IsSkeletonEquivalent`, `Deg5IsSkeletonEquivalent`, `Deg5IsSkeletonEquivalentModSyn`, and
  `Deg5SigmaExtensionEquiv` (`re:EquivInSigma`).
* **Major red blocks, major canal lines, and `thm:rCijrCLk` (`RGB2_nolineno.tex:303-305`)**:
  `majorRedBlockV2`, `majorRedBlockV13`, `majorRedBlockV45`, `majorRedCanal12`, `majorRedCanal34`,
  `two_le_card_canalLine_deg5`, and `rCijrCLk_preserves_skeleton`.

## Formalization notes

None (see `KempeOrbitsAndExtensions.lean` for `RGB2_nolineno.tex:165`).
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Skeleton Equivalence and $\Sigma$-Extension Equivalence -/

section SkeletonEquivalence
variable {V : Type*}

private lemma klein_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
private lemma klein_sub_eq_add (x y : ZMod 2 × ZMod 2) : x - y = x + y :=
  (sub_eq_add_neg _ _).trans <| congrArg (x + ·) (Prod.ext (CharTwo.neg_eq _) (CharTwo.neg_eq _))
private lemma klein_ne_of_ne {c d : EdgeColor} (h : c ≠ d) : c.toKlein ≠ d.toKlein :=
  fun heq ↦ h (EdgeColor.toKlein_injective heq)
private lemma klein_add_eq {a b c : EdgeColor} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    a.toKlein + b.toKlein = c.toKlein := by
  have h := (EdgeColor.toKlein_add_three_eq_zero_iff a b c).mpr ⟨hab, hbc, hac⟩
  rw [← add_zero (a.toKlein + b.toKlein), ← klein_add_self c.toKlein, ← add_assoc, h, zero_add]
private lemma krg : EdgeColor.red.toKlein + EdgeColor.green.toKlein = EdgeColor.blue.toKlein :=
  klein_add_eq (by decide) (by decide) (by decide)
private lemma kgr : EdgeColor.green.toKlein + EdgeColor.red.toKlein = EdgeColor.blue.toKlein :=
  (add_comm _ _).trans krg
private lemma krb : EdgeColor.red.toKlein + EdgeColor.blue.toKlein = EdgeColor.green.toKlein :=
  klein_add_eq (by decide) (by decide) (by decide)
private lemma kbr : EdgeColor.blue.toKlein + EdgeColor.red.toKlein = EdgeColor.green.toKlein :=
  (add_comm _ _).trans krb
private lemma kgb : EdgeColor.green.toKlein + EdgeColor.blue.toKlein = EdgeColor.red.toKlein :=
  klein_add_eq (by decide) (by decide) (by decide)
private lemma kbg : EdgeColor.blue.toKlein + EdgeColor.green.toKlein = EdgeColor.red.toKlein :=
  (add_comm _ _).trans kgb
private lemma fk1 : fin4EquivKlein kleinColor1 = 0 := fin4EquivKlein_kleinColor1
private lemma fk2 :
    fin4EquivKlein kleinColor2 = EdgeColor.blue.toKlein := fin4EquivKlein_kleinColor2
private lemma fk3 :
    fin4EquivKlein kleinColor3 = EdgeColor.red.toKlein := fin4EquivKlein_kleinColor3
private lemma fk4 :
    fin4EquivKlein kleinColor4 = EdgeColor.green.toKlein := fin4EquivKlein_kleinColor4
lemma card4_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) : 4 ≤ Nat.card V :=
  let _ := Fintype.ofFinite V; le_trans (by decide : 4 ≤ 6) (six_le_card_of_ep hEP)

section Sec1PermHelpers
variable {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
private lemma permute_permute_eq (T : RGBTiling M d_out) (σ₁ σ₂ : Perm EdgeColor) :
    (T.permute σ₁).permute σ₂ = T.permute (σ₂ * σ₁) := by
  ext e he; simp only [RGBTiling.permute_color_of_mem _ _ he, Perm.mul_apply]
lemma permute_one_eq (T : RGBTiling M d_out) : T.permute 1 = T := by
  ext e he; rw [RGBTiling.permute_color_of_mem _ _ he, Perm.one_apply]
lemma colorGraph_permute_eq (T : RGBTiling M d_out) (σ : Perm EdgeColor) (c : EdgeColor) :
    (T.permute σ).colorGraph c = T.colorGraph (σ⁻¹ c) := by
  ext u v; simp only [RGBTiling.colorGraph_adj, and_congr_right_iff]; intro huv
  rw [RGBTiling.permute_color_of_mem σ T huv]
  exact ⟨fun h ↦ σ.eq_symm_apply.mpr h, fun h ↦ by simp [h]⟩
end Sec1PermHelpers

/-- General **skeleton equivalence** (`RGB2_nolineno.tex:264`) relative to a boundary edge set
`boundary` and a set of colored Kempe endpoint pairs `chains`. -/
def IsSkeletonEquivalent {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (boundary : Set (Sym2 V)) (chains : Set (EdgeColor × V × V))
    (T₁ T₂ : RGBTiling M d_out) : Prop :=
  (∀ e ∈ boundary, T₁.color e = T₂.color e) ∧
  ∀ p ∈ chains,
    ((T₁.colorGraph p.1).Reachable p.2.1 p.2.2 ↔ (T₂.colorGraph p.1).Reachable p.2.1 p.2.2)

@[simp]
theorem isSkeletonEquivalent_iff {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (boundary : Set (Sym2 V)) (chains : Set (EdgeColor × V × V)) (T₁ T₂ : RGBTiling M d_out) :
    IsSkeletonEquivalent boundary chains T₁ T₂ ↔ (∀ e ∈ boundary, T₁.color e = T₂.color e) ∧
      ∀ p ∈ chains, ((T₁.colorGraph p.1).Reachable p.2.1 p.2.2 ↔
        (T₂.colorGraph p.1).Reachable p.2.1 p.2.2) := Iff.rfl

/-- `IsSkeletonEquivalent boundary chains` is an equivalence relation. -/
theorem isSkeletonEquivalent_equivalence {G : SimpleGraph V} {M : PlanarMap G} {d_out : G.Dart}
    (boundary : Set (Sym2 V)) (chains : Set (EdgeColor × V × V)) :
    Equivalence (IsSkeletonEquivalent (M := M) (d_out := d_out) boundary chains) where
  refl _ := ⟨fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
  symm h := ⟨fun e he ↦ (h.1 e he).symm, fun p hp ↦ (h.2 p hp).symm⟩
  trans h₁ h₂ :=
    ⟨fun e he ↦ (h₁.1 e he).trans (h₂.1 e he), fun p hp ↦ (h₁.2 p hp).trans (h₂.2 p hp)⟩

/-- **Degree-`5` skeleton equivalence (`T₁ ≡ T₂`, `RGB2_nolineno.tex:264`)** on `EP - {v₀}` wrt
the pentagon boundary `Ω` (`s(w i, w (i+1))`) and dual chains
`(K_r|_{v₁}^{v₃}, K_g|_{v₁}^{v₄})`. -/
def Deg5IsSkeletonEquivalent [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart)
    (T₁ T₂ : RGBTiling (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁)) : Prop :=
  let w := deg5OuterVert hM d₁
  (∀ i : Fin 5, T₁.color s(w i, w (i + 1)) = T₂.color s(w i, w (i + 1))) ∧
  ((T₁.colorGraph .red).Reachable (w 0) (w 2) ↔ (T₂.colorGraph .red).Reachable (w 0) (w 2)) ∧
  ((T₁.colorGraph .green).Reachable (w 0) (w 3) ↔ (T₂.colorGraph .green).Reachable (w 0) (w 3))

@[simp]
theorem deg5IsSkeletonEquivalent_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart)
    (T₁ T₂ : RGBTiling (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁)) :
    Deg5IsSkeletonEquivalent hM d₁ T₁ T₂ ↔ let w := deg5OuterVert hM d₁
      (∀ i : Fin 5, T₁.color s(w i, w (i + 1)) = T₂.color s(w i, w (i + 1))) ∧
      ((T₁.colorGraph .red).Reachable (w 0) (w 2) ↔
        (T₂.colorGraph .red).Reachable (w 0) (w 2)) ∧
      ((T₁.colorGraph .green).Reachable (w 0) (w 3) ↔
        (T₂.colorGraph .green).Reachable (w 0) (w 3)) := Iff.rfl

/-- `Deg5IsSkeletonEquivalent hM d₁` is an equivalence relation. -/
theorem deg5IsSkeletonEquivalent_equivalence [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart) : Equivalence (Deg5IsSkeletonEquivalent hM d₁) where
  refl _ := ⟨fun _ ↦ rfl, Iff.rfl, Iff.rfl⟩
  symm h := ⟨fun i ↦ (h.1 i).symm, h.2.1.symm, h.2.2.symm⟩
  trans h₁ h₂ := ⟨fun i ↦ (h₁.1 i).trans (h₂.1 i), h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- `Deg5IsSkeletonEquivalent` is an instance of `IsSkeletonEquivalent` wrt `Ω` and
`{(.red, v₁, v₃), (.green, v₁, v₄)}`. -/
theorem deg5IsSkeletonEquivalent_iff_isSkeletonEquivalent [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) (d₁ : G.Dart)
    (T₁ T₂ : RGBTiling (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁)) :
    let w := deg5OuterVert hM d₁
    Deg5IsSkeletonEquivalent hM d₁ T₁ T₂ ↔
      IsSkeletonEquivalent (Set.range fun i : Fin 5 ↦ s(w i, w (i + 1)))
        {(.red, w 0, w 2), (.green, w 0, w 3)} T₁ T₂ := by
  intro w; simp only [Deg5IsSkeletonEquivalent, IsSkeletonEquivalent, Set.mem_range,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨he, hr, hg⟩ ↦ ⟨fun _ ⟨i, hi⟩ ↦ hi ▸ he i, fun _ hp ↦ hp.elim (· ▸ hr) (· ▸ hg)⟩,
    fun ⟨he, hc⟩ ↦ ⟨fun i ↦ he _ ⟨i, rfl⟩, hc _ (.inl rfl), hc _ (.inr rfl)⟩⟩

/-- **Degree-`5` skeleton equivalence modulo global synonym permutations
(`RGB2_nolineno.tex:264`)**. -/
def Deg5IsSkeletonEquivalentModSyn [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart)
    (T₁ T₂ : RGBTiling (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁)) : Prop :=
  ∃ σ : Perm EdgeColor,
    let w := deg5OuterVert hM d₁
    (∀ i : Fin 5, T₁.color s(w i, w (i + 1)) = (T₂.permute σ).color s(w i, w (i + 1))) ∧
    ∀ c : EdgeColor,
      ((T₁.colorGraph c).Reachable (w 0) (w 2) ↔
        ((T₂.permute σ).colorGraph c).Reachable (w 0) (w 2)) ∧
      ((T₁.colorGraph c).Reachable (w 0) (w 3) ↔
        ((T₂.permute σ).colorGraph c).Reachable (w 0) (w 3))

@[simp]
theorem deg5IsSkeletonEquivalentModSyn_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart)
    (T₁ T₂ : RGBTiling (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁)) :
    Deg5IsSkeletonEquivalentModSyn hM d₁ T₁ T₂ ↔
      ∃ σ : Perm EdgeColor, let w := deg5OuterVert hM d₁
        (∀ i : Fin 5, T₁.color s(w i, w (i + 1)) = (T₂.permute σ).color s(w i, w (i + 1))) ∧
        ∀ c : EdgeColor, ((T₁.colorGraph c).Reachable (w 0) (w 2) ↔
            ((T₂.permute σ).colorGraph c).Reachable (w 0) (w 2)) ∧
          ((T₁.colorGraph c).Reachable (w 0) (w 3) ↔
            ((T₂.permute σ).colorGraph c).Reachable (w 0) (w 3)) := Iff.rfl

/-- `Deg5IsSkeletonEquivalentModSyn hM d₁` is an equivalence relation when `deg(d₁.fst) = 5`
and `4 ≤ Nat.card V`. -/
theorem deg5IsSkeletonEquivalentModSyn_equivalence [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (d₁ : G.Dart) (hdeg5 : G.degree d₁.fst = 5) :
    Equivalence (Deg5IsSkeletonEquivalentModSyn hM d₁) where
  refl _ :=
    ⟨1, fun _ ↦ by rw [permute_one_eq], fun _ ↦ by rw [permute_one_eq]; exact ⟨.rfl, .rfl⟩⟩
  symm := by
    rintro T₁ T₂ ⟨σ, hedge, hchain⟩; refine ⟨σ⁻¹, fun i ↦ ?_, fun c ↦ ?_⟩
    · have hadj := adj_deg5OuterVert_succ hM hcard4 d₁ hdeg5 i
      have hi := congrArg (σ⁻¹ ·) (hedge i)
      rw [RGBTiling.permute_color_of_mem σ T₂ hadj, Perm.inv_def, symm_apply_apply] at hi
      rw [RGBTiling.permute_color_of_mem σ⁻¹ T₁ hadj]; exact hi.symm
    · have hσ := hchain (σ c); rw [colorGraph_permute_eq, Perm.inv_def, symm_apply_apply] at hσ
      rw [colorGraph_permute_eq, inv_inv]; exact ⟨hσ.1.symm, hσ.2.symm⟩
  trans := by
    rintro T₁ T₂ T₃ ⟨σ₁, hedge₁, hchain₁⟩ ⟨σ₂, hedge₂, hchain₂⟩
    refine ⟨σ₁ * σ₂, fun i ↦ ?_, fun c ↦ ?_⟩
    · have hadj := adj_deg5OuterVert_succ hM hcard4 d₁ hdeg5 i
      rw [← permute_permute_eq, RGBTiling.permute_color_of_mem σ₁ _ hadj, ← hedge₂ i,
        ← RGBTiling.permute_color_of_mem σ₁ T₂ hadj, hedge₁ i]
    · have h1 := hchain₁ c; have h2 := hchain₂ (σ₁⁻¹ c); rw [colorGraph_permute_eq] at h1 h2
      rw [← permute_permute_eq, colorGraph_permute_eq, colorGraph_permute_eq]
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem deg5IsSkeletonEquivalent_of_modSyn_one [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d₁ : G.Dart} (hM : IsMPG M)
    {T₁ T₂ : RGBTiling (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁)}
    (h : Deg5IsSkeletonEquivalentModSyn hM d₁ T₁ T₂) :
    ∃ σ : Perm EdgeColor, Deg5IsSkeletonEquivalent hM d₁ T₁ (T₂.permute σ) :=
  let ⟨σ, hedge, hchain⟩ := h; ⟨σ, hedge, (hchain .red).1, (hchain .green).2⟩

/-- **$\Sigma$-Extension Equivalence (`re:EquivInSigma`, `RGB2_nolineno.tex:372-380`)**: relates
an `RGBTiling` `T_deg5` on `EP - {v₀}` (`Σ'`) and `T_edge` on `EP - {e}` (`e` inside `Σ`
incident to `v₀ = d₁.fst`), agreeing outside `Σ` and preserving Kempe chains in `Σ'`. -/
def Deg5SigmaExtensionEquiv [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₁ d₀ : G.Dart)
    (T_deg5 : RGBTiling (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁))
    (T_edge : RGBTiling (mpgDeleteEdge hM hcard4 d₀) (deleteEdgeOuterDart hM d₀)) : Prop :=
  (d₁.fst = d₀.fst ∨ d₁.fst = d₀.snd) ∧
  (∀ u v : ({d₁.fst}ᶜ : Set V),
    (G.induce ({d₁.fst}ᶜ : Set V)).Adj u v → T_edge.color s(u.1, v.1) = T_deg5.color s(u, v)) ∧
  (∀ (c : EdgeColor) (u v : ({d₁.fst}ᶜ : Set V)),
    (((T_edge.colorGraph c).induce ({d₁.fst}ᶜ : Set V)).Reachable u v ↔
      (T_deg5.colorGraph c).Reachable u v))

@[simp]
theorem deg5SigmaExtensionEquiv_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₁ d₀ : G.Dart)
    (T_deg5 : RGBTiling (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁))
    (T_edge : RGBTiling (mpgDeleteEdge hM hcard4 d₀) (deleteEdgeOuterDart hM d₀)) :
    Deg5SigmaExtensionEquiv hM hcard4 d₁ d₀ T_deg5 T_edge ↔ (d₁.fst = d₀.fst ∨ d₁.fst = d₀.snd) ∧
      (∀ u v : ({d₁.fst}ᶜ : Set V), (G.induce ({d₁.fst}ᶜ : Set V)).Adj u v →
        T_edge.color s(u.1, v.1) = T_deg5.color s(u, v)) ∧
      (∀ (c : EdgeColor) (u v : ({d₁.fst}ᶜ : Set V)),
        (((T_edge.colorGraph c).induce ({d₁.fst}ᶜ : Set V)).Reachable u v ↔
          (T_deg5.colorGraph c).Reachable u v)) := Iff.rfl

/-- Extending a `4`-coloring `C` of `EP - {v₀}` to `EP - {e}` (`e` incident to `v₀ = d₁.fst`)
induces `Deg5SigmaExtensionEquiv`. -/
theorem deg5SigmaExtensionEquiv_of_extends [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₁ d₀ : G.Dart)
    (hd₀ : d₁.fst = d₀.fst ∨ d₁.fst = d₀.snd)
    {n : ℕ} (hSemi : IsSemiMPG (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁) n)
    (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4))
    (C_ext : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Coloring (Fin 4))
    (hext : ∀ u : ({d₁.fst}ᶜ : Set V), C_ext u.1 = C u) :
    Deg5SigmaExtensionEquiv hM hcard4 d₁ d₀ (hSemi.rgbTilingOfColoringFour C)
      ((isSemiMPG_mpgDeleteEdge hM hcard4 d₀).rgbTilingOfColoringFour C_ext) := by
  have hnot (u v : ({d₁.fst}ᶜ : Set V)) : s(u.1, v.1) ≠ s(d₀.fst, d₀.snd) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hd₀ with hd | hd <;>
      first | exact u.2 (h1.trans hd.symm) | exact v.2 (h2.trans hd.symm)
  have hadj {u v : ({d₁.fst}ᶜ : Set V)} (huv : (G.induce ({d₁.fst}ᶜ : Set V)).Adj u v) :
      (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u.1 v.1 :=
    deleteEdges_adj.mpr ⟨show G.Adj u.1 v.1 from huv, Set.notMem_singleton_iff.mpr (hnot u v)⟩
  have hedge u v (huv : (G.induce ({d₁.fst}ᶜ : Set V)).Adj u v) :
      ((isSemiMPG_mpgDeleteEdge hM hcard4 d₀).rgbTilingOfColoringFour C_ext).color s(u.1, v.1) =
        (hSemi.rgbTilingOfColoringFour C).color s(u, v) :=
    EdgeColor.toKlein_injective <| by
      rw [(isSemiMPG_mpgDeleteEdge hM hcard4 d₀).rgbTilingOfColoringFour_toKlein C_ext (hadj huv),
        hSemi.rgbTilingOfColoringFour_toKlein C huv, hext u, hext v]
  refine ⟨hd₀, hedge, fun c u v ↦ ⟨fun ⟨p⟩ ↦ ⟨p.map ⟨id, fun hab ↦ ?_⟩⟩,
      fun ⟨p⟩ ↦ ⟨p.map ⟨id, fun hab ↦ ?_⟩⟩⟩⟩
  · obtain ⟨h, hc⟩ := (RGBTiling.colorGraph_adj _ c _ _).mp hab; exact (RGBTiling.colorGraph_adj _
      c _ _).mpr ⟨(deleteEdges_adj.mp h).1, (hedge _ _ (deleteEdges_adj.mp h).1).symm.trans hc⟩
  · obtain ⟨h, hc⟩ := (RGBTiling.colorGraph_adj _ c _ _).mp hab
    exact (RGBTiling.colorGraph_adj _ c _ _).mpr ⟨hadj h, (hedge _ _ h).trans hc⟩

end SkeletonEquivalence

/-! ### 2. Major Red Blocks, Major Canal Lines, and Lemma `thm:rCijrCLk` -/

section MajorBlocksAndRCijRCLk

variable {V : Type*}

lemma zmod2_or : ∀ z : ZMod 2, z = 0 ∨ z = 1 | 0 => .inl rfl | 1 => .inr rfl
private lemma zmod2_ne_add_one : ∀ a : ZMod 2, a ≠ a + 1 | 0 | 1 => by decide
private lemma zmod2_ne_iff_eq_add_one : ∀ a b : ZMod 2, a ≠ b ↔ a = b + 1
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => by decide
lemma zmod2_eq_of_iff {a b : ZMod 2} (h : a = 0 ↔ b = 0) : a = b := by
  rcases zmod2_or a with rfl | rfl <;> rcases zmod2_or b with rfl | rfl <;> simp_all
private lemma zmod2_ite_add (a b s : ZMod 2) :
    (if a = s then (1 : ZMod 2) else 0) + (if b = s then 1 else 0) = if a = b then 0 else 1 := by
  rcases zmod2_or a with rfl | rfl <;> rcases zmod2_or b with rfl | rfl <;>
    rcases zmod2_or s with rfl | rfl <;> decide

section Sec2Helpers1
variable {G : SimpleGraph V} {M₀ : PlanarMap G} {d₀ : G.Dart}
private lemma rgbTilingOfColoringFour_congr_n {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (h₁ : IsSemiMPG M₀ d₀ n₁) (h₂ : IsSemiMPG M₀ d₀ n₂) (C : G.Coloring (Fin 4)) :
    h₁.rgbTilingOfColoringFour C = h₂.rgbTilingOfColoringFour C := by subst hn; rfl
lemma edgeSubgraph_connectedComponentMk_eq_iff (T : RGBTiling M₀ d₀) (c : EdgeColor)
    {u v : V} :
    (edgeSubgraph G (T.colorSet c)).connectedComponentMk u =
      (edgeSubgraph G (T.colorSet c)).connectedComponentMk v ↔ (T.colorGraph c).Reachable u v := by
  rw [ConnectedComponent.eq]
  exact ⟨fun ⟨p⟩ ↦ ⟨p.map ⟨id, fun h ↦ have h' := edgeSubgraph_adj.mp h
      (T.colorGraph_adj c _ _).mpr ⟨h'.1, ((T.mem_colorSet c _).mp h'.2).2⟩⟩⟩,
    fun ⟨p⟩ ↦ ⟨p.map ⟨id, fun h ↦ have h' := (T.colorGraph_adj c _ _).mp h
      edgeSubgraph_adj.mpr ⟨h'.1, (T.mem_colorSet c _).mpr h'⟩⟩⟩⟩
lemma klein_eq_or_add_of_colorGraph_walk {n : ℕ} (hM₀ : IsSemiMPG M₀ d₀ n)
    (C : G.Coloring (Fin 4)) (c : EdgeColor) {u v : V}
    (p : ((hM₀.rgbTilingOfColoringFour C).colorGraph c).Walk u v) {x : V} (hx : x ∈ p.support) :
    fin4EquivKlein (C x) = fin4EquivKlein (C u) ∨
      fin4EquivKlein (C x) = fin4EquivKlein (C u) + c.toKlein := by
  induction p with
  | nil => rw [Walk.support_nil, List.mem_singleton] at hx; exact .inl (hx ▸ rfl)
  | @cons a b _ hab _ ih =>
    rcases List.mem_cons.mp (by simpa using hx) with rfl | hxq
    · exact .inl rfl
    · obtain ⟨hadj, hcol⟩ := (RGBTiling.colorGraph_adj _ c a b).mp hab
      have hb : fin4EquivKlein (C b) = fin4EquivKlein (C a) + c.toKlein := by
        have h := hM₀.rgbTilingOfColoringFour_toKlein C hadj; rw [hcol, klein_sub_eq_add] at h
        rw [h, add_comm (fin4EquivKlein (C b)), ← add_assoc, klein_add_self, zero_add]
      exact (ih hxq).elim (fun h ↦ .inr (h.trans hb))
        fun h ↦ .inl (by rw [h, hb, add_assoc, klein_add_self, add_zero])
lemma not_reachable_of_color_diff {n : ℕ} (hM₀ : IsSemiMPG M₀ d₀ n)
    (C : G.Coloring (Fin 4)) (c : EdgeColor) {u v : V}
    (h1 : fin4EquivKlein (C u) ≠ fin4EquivKlein (C v))
    (h2 : fin4EquivKlein (C u) + c.toKlein ≠ fin4EquivKlein (C v)) :
    ¬ ((hM₀.rgbTilingOfColoringFour C).colorGraph c).Reachable u v := fun ⟨p⟩ ↦
  (klein_eq_or_add_of_colorGraph_walk hM₀ C c p p.end_mem_support).elim (h1 ·.symm) (h2 ·.symm)
lemma not_mem_component_of_color_diff {n : ℕ} (hM₀ : IsSemiMPG M₀ d₀ n)
    (C : G.Coloring (Fin 4)) (c : EdgeColor) {u z : V}
    (h1 : fin4EquivKlein (C u) ≠ fin4EquivKlein (C z))
    (h2 : fin4EquivKlein (C u) + c.toKlein ≠ fin4EquivKlein (C z)) :
    (edgeSubgraph G ((hM₀.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk z ≠
      (edgeSubgraph G ((hM₀.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk u :=
  fun hm ↦ not_reachable_of_color_diff hM₀ C c h1 h2
    ((edgeSubgraph_connectedComponentMk_eq_iff (hM₀.rgbTilingOfColoringFour C) c).mp hm.symm)
lemma vcsSet_mem_color_eq {n : ℕ} (hM₀ : IsSemiMPG M₀ d₀ n) (C : G.Coloring (Fin 4))
    (c : EdgeColor)
    (B : Set (edgeSubgraph G ((hM₀.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent)
    {u : V} {k k' : Fin 4}
    (hm : (edgeSubgraph G
      ((hM₀.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk u ∈ B)
    (hCu : C u = k) (hadd : fin4EquivKlein k + c.toKlein = fin4EquivKlein k') :
    vcsSetColoring hM₀ C c B u = k' :=
  fin4EquivKlein.injective <| by rw [vcsSetColoring_toKlein_of_mem hM₀ C c B hm, hCu, hadd]
lemma deg5_outer_edges_eq (T₁ T₂ : RGBTiling M₀ d₀) (w : Fin 5 → V)
    {c0 c1 c2 c3 c4 : EdgeColor}
    (h1 : T₁.color s(w 0, w 1) = c0 ∧ T₁.color s(w 1, w 2) = c1 ∧
      T₁.color s(w 2, w 3) = c2 ∧ T₁.color s(w 3, w 4) = c3 ∧ T₁.color s(w 4, w 0) = c4)
    (h2 : T₂.color s(w 0, w 1) = c0 ∧ T₂.color s(w 1, w 2) = c1 ∧
      T₂.color s(w 2, w 3) = c2 ∧ T₂.color s(w 3, w 4) = c3 ∧ T₂.color s(w 4, w 0) = c4) :
    ∀ i : Fin 5, T₁.color s(w i, w (i + 1)) = T₂.color s(w i, w (i + 1)) := fun
  | 0 => h1.1.trans h2.1.symm | 1 => h1.2.1.trans h2.2.1.symm
  | 2 => h1.2.2.1.trans h2.2.2.1.symm | 3 => h1.2.2.2.1.trans h2.2.2.2.1.symm
  | 4 => h1.2.2.2.2.trans h2.2.2.2.2.symm
end Sec2Helpers1

/-- Major red-connected component `rC(v₂)` (`RGB2_nolineno.tex:208`). -/
noncomputable def majorRedBlockV2 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    (edgeSubgraph (G.induce ({d₁.fst}ᶜ : Set V))
      (((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorSet
        .red)).ConnectedComponent :=
  (edgeSubgraph _ _).connectedComponentMk (deg5OuterVert hEP.isMPG d₁ 1)

/-- Major red-connected component `rC(v₁; v₃)` (`RGB2_nolineno.tex:208`). -/
noncomputable def majorRedBlockV13 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    (edgeSubgraph (G.induce ({d₁.fst}ᶜ : Set V))
      (((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorSet
        .red)).ConnectedComponent :=
  (edgeSubgraph _ _).connectedComponentMk (deg5OuterVert hEP.isMPG d₁ 0)

/-- Major red-connected component `rC(v₄; v₅)` (`RGB2_nolineno.tex:208`). -/
noncomputable def majorRedBlockV45 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    (edgeSubgraph (G.induce ({d₁.fst}ᶜ : Set V))
      (((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorSet
        .red)).ConnectedComponent :=
  (edgeSubgraph _ _).connectedComponentMk (deg5OuterVert hEP.isMPG d₁ 3)

theorem majorRedBlockV2_def [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    majorRedBlockV2 hEP d₁ hdeg5 C =
      (edgeSubgraph _ _).connectedComponentMk (deg5OuterVert hEP.isMPG d₁ 1) := by rfl

theorem majorRedBlockV13_def [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    majorRedBlockV13 hEP d₁ hdeg5 C =
      (edgeSubgraph _ _).connectedComponentMk (deg5OuterVert hEP.isMPG d₁ 0) := by rfl

theorem majorRedBlockV45_def [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    majorRedBlockV45 hEP d₁ hdeg5 C =
      (edgeSubgraph _ _).connectedComponentMk (deg5OuterVert hEP.isMPG d₁ 3) := by rfl

lemma deg5_outer_edge_colors_ep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let T_rgb := (isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C
    let w := deg5OuterVert hEP.isMPG d₁
    T_rgb.color s(w 0, w 1) = .blue ∧ T_rgb.color s(w 1, w 2) = .green ∧
    T_rgb.color s(w 2, w 3) = .blue ∧ T_rgb.color s(w 3, w 4) = .red ∧
    T_rgb.color s(w 4, w 0) = .blue := by
  have h := deg5_outer_edge_colors hEP.isMPG (card4_of_ep hEP) d₁ hdeg5 hC; dsimp only at h ⊢
  rwa [rgbTilingOfColoringFour_congr_n ((minimalPeriod_rot_eq_degree M d₁).trans hdeg5)
    (isSemiMPG_deleteVertex hEP.isMPG (card4_of_ep hEP) d₁) _ C] at h

/-- `v₃` (`w 2`) belongs to the major red block `rC(v₁; v₃)` (`RGB2_nolineno.tex:208`). -/
theorem w2_mem_majorRedBlockV13 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let T_r := ((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorSet
      .red
    (edgeSubgraph _ T_r).connectedComponentMk (deg5OuterVert hEP.isMPG d₁ 2) =
      majorRedBlockV13 hEP d₁ hdeg5 C := by
  exact (edgeSubgraph_connectedComponentMk_eq_iff _ .red).mpr
    (reachable_red_v1_v3 hEP d₁ hdeg5 hC).symm

/-- `v₅` (`w 4`) belongs to the major red block `rC(v₄; v₅)` (`RGB2_nolineno.tex:208`). -/
theorem w4_mem_majorRedBlockV45 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let T_r := ((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorSet
      .red
    (edgeSubgraph _ T_r).connectedComponentMk (deg5OuterVert hEP.isMPG d₁ 4) =
      majorRedBlockV45 hEP d₁ hdeg5 C := by
  have hadj := adj_deg5OuterVert_succ hEP.isMPG (card4_of_ep hEP) d₁ hdeg5 3
  exact (ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr ⟨hadj,
    ((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).mem_colorSet
      .red _ |>.mpr ⟨hadj, (deg5_outer_edge_colors_ep hEP d₁ hdeg5 hC).2.2.2.1⟩⟩))).symm

/-- The three major red blocks `rC(v₂)`, `rC(v₁; v₃)`, `rC(v₄; v₅)` are pairwise distinct
(`RGB2_nolineno.tex:208`). -/
theorem majorRedBlocks_pairwise_ne [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    majorRedBlockV2 hEP d₁ hdeg5 C ≠ majorRedBlockV13 hEP d₁ hdeg5 C ∧
    majorRedBlockV13 hEP d₁ hdeg5 C ≠ majorRedBlockV45 hEP d₁ hdeg5 C ∧
    majorRedBlockV2 hEP d₁ hdeg5 C ≠ majorRedBlockV45 hEP d₁ hdeg5 C := by
  obtain ⟨hc0, hc1, _, hc3, _⟩ := (deg5StandardColoring_iff hEP.isMPG d₁ C).mp hC
  let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
  exact ⟨not_mem_component_of_color_diff hS C .red
      (by rw [hc0, hc1, fk1, fk2]; exact (EdgeColor.toKlein_ne_zero _).symm)
      (by rw [hc0, hc1, fk1, fk2, zero_add]; exact klein_ne_of_ne (by decide)),
    (not_mem_component_of_color_diff hS C .red
      (by rw [hc0, hc3, fk1, fk4]; exact (EdgeColor.toKlein_ne_zero _).symm)
      (by rw [hc0, hc3, fk1, fk4, zero_add]; exact klein_ne_of_ne (by decide))).symm,
    fun hm ↦ not_reachable_red_v2_v4 hEP d₁ hdeg5 hC
      ((edgeSubgraph_connectedComponentMk_eq_iff _ .red).mp hm)⟩

lemma vcsSet_deg5_outer_vals [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) (B : Set _)
    (hn13 : majorRedBlockV13 hEP d₁ hdeg5 C ∉ B) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let C' := vcsSetColoring hSemi C .red B; let w := deg5OuterVert hEP.isMPG d₁
    C' (w 0) = kleinColor1 ∧ C' (w 2) = kleinColor3 ∧
    (majorRedBlockV2 hEP d₁ hdeg5 C ∉ B → C' (w 1) = kleinColor2) ∧
    (majorRedBlockV2 hEP d₁ hdeg5 C ∈ B → C' (w 1) = kleinColor4) ∧
    (majorRedBlockV45 hEP d₁ hdeg5 C ∉ B → C' (w 3) = kleinColor4 ∧ C' (w 4) = kleinColor2) ∧
    (majorRedBlockV45 hEP d₁ hdeg5 C ∈ B → C' (w 3) = kleinColor2 ∧ C' (w 4) = kleinColor4) := by
  intro hSemi _ _; obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := (deg5StandardColoring_iff _ d₁ C).mp hC
  have hnot u (hu : (edgeSubgraph _ _).connectedComponentMk u ∉ B) {k} (h : C u = k) :=
    (vcsSetColoring_apply_of_notMem hSemi C .red B hu).trans h
  have hw2 := w2_mem_majorRedBlockV13 hEP d₁ hdeg5 hC
  have hw4 := w4_mem_majorRedBlockV45 hEP d₁ hdeg5 hC
  exact ⟨hnot _ hn13 hc0, hnot _ (hw2.symm ▸ hn13) hc2, fun hn ↦ hnot _ hn hc1,
    fun hm ↦ vcsSet_mem_color_eq hSemi C .red B hm hc1 (by rw [fk2, fk4]; exact kbr),
    fun hn ↦ ⟨hnot _ hn hc3, hnot _ (hw4.symm ▸ hn) hc4⟩,
    fun hm ↦ ⟨vcsSet_mem_color_eq hSemi C .red B hm hc3 (by rw [fk4, fk2]; exact kgr),
      vcsSet_mem_color_eq hSemi C .red B (hw4.symm ▸ hm) hc4 (by rw [fk2, fk4]; exact kbr)⟩⟩

/-- First major red canal line `rCL(v₁v₂)` (`RGB2_nolineno.tex:208`). -/
noncomputable def majorRedCanal12 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    CanalLine (M.deleteVertex hEP.isMPG.2.1 d₁.fst) (deleteVertexOuterDart hEP.isMPG d₁)
      (((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorSet .red) :=
  (canalEdgeGraph _ _ _).connectedComponentMk
    ⟨s(deg5OuterVert hEP.isMPG d₁ 0, deg5OuterVert hEP.isMPG d₁ 1),
      adj_deg5OuterVert_succ hEP.isMPG (card4_of_ep hEP) d₁ hdeg5 0, fun hm ↦ absurd
        (((RGBTiling.mem_colorSet _ _ _).mp hm).2.symm.trans
          (deg5_outer_edge_colors_ep hEP d₁ hdeg5 hC).1) (by decide)⟩

/-- Second major red canal line `rCL(v₃v₄)` (`RGB2_nolineno.tex:208`). -/
noncomputable def majorRedCanal34 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    CanalLine (M.deleteVertex hEP.isMPG.2.1 d₁.fst) (deleteVertexOuterDart hEP.isMPG d₁)
      (((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorSet .red) :=
  (canalEdgeGraph _ _ _).connectedComponentMk
    ⟨s(deg5OuterVert hEP.isMPG d₁ 2, deg5OuterVert hEP.isMPG d₁ 3),
      adj_deg5OuterVert_succ hEP.isMPG (card4_of_ep hEP) d₁ hdeg5 2, fun hm ↦ absurd
        (((RGBTiling.mem_colorSet _ _ _).mp hm).2.symm.trans
          (deg5_outer_edge_colors_ep hEP d₁ hdeg5 hC).2.2.1) (by decide)⟩

theorem memEdges_majorRedCanal12_01 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    (majorRedCanal12 hEP d₁ hdeg5 hC).memEdges
      s(deg5OuterVert hEP.isMPG d₁ 0, deg5OuterVert hEP.isMPG d₁ 1) :=
  (CanalLine.memEdges_iff _ _).mpr ⟨_, rfl⟩

theorem memEdges_majorRedCanal34_23 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    (majorRedCanal34 hEP d₁ hdeg5 hC).memEdges
      s(deg5OuterVert hEP.isMPG d₁ 2, deg5OuterVert hEP.isMPG d₁ 3) :=
  (CanalLine.memEdges_iff _ _).mpr ⟨_, rfl⟩

private lemma memEdges_of_bankPair_eq [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    {d_out : G.Dart} {n : ℕ} (hM : IsSemiMPG M d_out n) {T : Set (Sym2 V)}
    (hT : IsRTiling M d_out T) (L : CanalLine M d_out T) {u v : V} (huv : G.Adj u v)
    (hnT : s(u, v) ∉ T) (hbp : L.bankPair hM hT =
      s((edgeSubgraph G T).connectedComponentMk u, (edgeSubgraph G T).connectedComponentMk v)) :
    L.memEdges s(u, v) :=
  (CanalLine.memEdges_iff _ _).mpr ⟨⟨huv, hnT⟩, CanalLine.bankPair_injective hM hT <|
    (CanalLine.bankPair_eq_of_memEdges hM hT ((CanalLine.memEdges_iff _ _).mpr ⟨_, rfl⟩)).trans
      hbp.symm⟩

theorem memEdges_majorRedCanal12_12 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    (majorRedCanal12 hEP d₁ hdeg5 hC).memEdges
      s(deg5OuterVert hEP.isMPG d₁ 1, deg5OuterVert hEP.isMPG d₁ 2) := by
  let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
  let hT := (hS.rgbTilingOfColoringFour C).isRTiling_colorSet .red
  refine memEdges_of_bankPair_eq hS hT _ (adj_deg5OuterVert_succ _ (card4_of_ep hEP) d₁ hdeg5 1)
    (fun hm ↦ absurd (((RGBTiling.mem_colorSet _ _ _).mp hm).2.symm.trans
      (deg5_outer_edge_colors_ep hEP d₁ hdeg5 hC).2.1) (by decide)) ?_
  rw [CanalLine.bankPair_eq_of_memEdges hS hT (memEdges_majorRedCanal12_01 hEP d₁ hdeg5 hC),
    w2_mem_majorRedBlockV13 hEP d₁ hdeg5 hC, Sym2.eq_swap]; rfl

theorem memEdges_majorRedCanal34_40 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    (majorRedCanal34 hEP d₁ hdeg5 hC).memEdges
      s(deg5OuterVert hEP.isMPG d₁ 4, deg5OuterVert hEP.isMPG d₁ 0) := by
  let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
  let hT := (hS.rgbTilingOfColoringFour C).isRTiling_colorSet .red
  refine memEdges_of_bankPair_eq hS hT _ (adj_deg5OuterVert_succ _ (card4_of_ep hEP) d₁ hdeg5 4)
    (fun hm ↦ absurd (((RGBTiling.mem_colorSet _ _ _).mp hm).2.symm.trans
      (deg5_outer_edge_colors_ep hEP d₁ hdeg5 hC).2.2.2.2) (by decide)) ?_
  rw [CanalLine.bankPair_eq_of_memEdges hS hT (memEdges_majorRedCanal34_23 hEP d₁ hdeg5 hC),
    w2_mem_majorRedBlockV13 hEP d₁ hdeg5 hC, w4_mem_majorRedBlockV45 hEP d₁ hdeg5 hC,
    Sym2.eq_swap]; rfl

theorem majorRedCanal12_ne_majorRedCanal34 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    majorRedCanal12 hEP d₁ hdeg5 hC ≠ majorRedCanal34 hEP d₁ hdeg5 hC := by
  let hS := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
  let hT := (hS.rgbTilingOfColoringFour C).isRTiling_colorSet .red
  intro heq; have hbp := congrArg (CanalLine.bankPair hS hT) heq
  rw [CanalLine.bankPair_eq_of_memEdges hS hT (memEdges_majorRedCanal12_01 hEP d₁ hdeg5 hC),
    CanalLine.bankPair_eq_of_memEdges hS hT (memEdges_majorRedCanal34_23 hEP d₁ hdeg5 hC),
    w2_mem_majorRedBlockV13 hEP d₁ hdeg5 hC] at hbp
  rcases Sym2.eq_iff.mp hbp with ⟨_, h2⟩ | ⟨h1, _⟩
  exacts [(majorRedBlocks_pairwise_ne hEP d₁ hdeg5 hC).2.2 h2,
    (majorRedBlocks_pairwise_ne hEP d₁ hdeg5 hC).2.1 h1]

/-- On `EP - {v₀}` (`deg(v₀) = 5`), there are at least `N ≥ 2` red canal lines
(`RGB2_nolineno.tex:334`). -/
theorem two_le_card_canalLine_deg5 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    2 ≤ Nat.card (CanalLine (M.deleteVertex hEP.isMPG.2.1 d₁.fst)
      (deleteVertexOuterDart hEP.isMPG d₁)
      (((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorSet
        .red)) := by
  classical
  let _ := Fintype.ofFinite (CanalLine (M.deleteVertex hEP.isMPG.2.1 d₁.fst)
    (deleteVertexOuterDart hEP.isMPG d₁)
    (((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C).colorSet .red))
  rw [Nat.card_eq_fintype_card,
    ← Finset.card_pair (majorRedCanal12_ne_majorRedCanal34 hEP d₁ hdeg5 hC)]
  exact Finset.card_le_univ _

section Sec2Helpers2
variable [Finite V] {G : SimpleGraph V} {M₀ : PlanarMap G} {d₀ : G.Dart} {n : ℕ}
  (hM₀ : IsSemiMPG M₀ d₀ n)
private lemma blockPotential_eq_or_ne {T : Set (Sym2 V)} (hT : IsRTiling M₀ d₀ T) {u v : V}
    (huv : G.Adj u v) (L₀ L : CanalLine M₀ d₀ T) (hm₀ : L₀.memEdges s(u, v))
    {K₁ K₂ : (edgeSubgraph G T).ConnectedComponent}
    (hK₁ : (edgeSubgraph G T).connectedComponentMk u = K₁)
    (hK₂ : (edgeSubgraph G T).connectedComponentMk v = K₂) :
    (L = L₀ → L.blockPotential hM₀ hT K₁ ≠ L.blockPotential hM₀ hT K₂) ∧
    (L ≠ L₀ → L.blockPotential hM₀ hT K₁ = L.blockPotential hM₀ hT K₂) :=
  ⟨fun hL ↦ hK₁ ▸ hK₂ ▸ (CanalLine.memEdges_iff_blockPotential_ne hM₀ hT L huv).mp (hL ▸ hm₀),
   fun hne ↦ hK₁ ▸ hK₂ ▸ not_ne_iff.mp (mt (CanalLine.memEdges_iff_blockPotential_ne
     hM₀ hT L huv).mpr fun hm ↦ hne (CanalLine.eq_of_memEdges hm hm₀))⟩
/-- Set of `T`-connected components whose `F`-parity matches `side`. -/
noncomputable def canalSideSet {T : Set (Sym2 V)} (hT : IsRTiling M₀ d₀ T)
    (F : Finset (CanalLine M₀ d₀ T)) (side : CanalLine M₀ d₀ T → ZMod 2) :
    Set (edgeSubgraph G T).ConnectedComponent :=
  {K | (∑ L ∈ F, if L.blockPotential hM₀ hT K = side L then (1 : ZMod 2) else 0) = 1}
lemma canalSideSet_singleton {T : Set (Sym2 V)} (hT : IsRTiling M₀ d₀ T)
    (L₀ : CanalLine M₀ d₀ T) (side : CanalLine M₀ d₀ T → ZMod 2) {K₀}
    (hK₀ : K₀ ∈ canalSideSet hM₀ hT {L₀} side) : canalSideSet hM₀ hT {L₀} side =
      {K | L₀.blockPotential hM₀ hT K = L₀.blockPotential hM₀ hT K₀} := by
  have hs K : K ∈ canalSideSet hM₀ hT {L₀} side ↔ L₀.blockPotential hM₀ hT K = side L₀ := by
    simp only [canalSideSet, Set.mem_ofPred_eq, Finset.sum_singleton]; split_ifs <;> simp [*]
  ext K; simp only [Set.mem_ofPred_eq]; rw [hs K, (hs K₀).mp hK₀]
lemma rgbTilingOfColoringFour_ecsSet_eq_vcsSet (C : G.Coloring (Fin 4)) (c : EdgeColor)
    (F : Finset (CanalLine M₀ d₀ ((hM₀.rgbTilingOfColoringFour C).colorSet c)))
    (side : CanalLine M₀ d₀ ((hM₀.rgbTilingOfColoringFour C).colorSet c) → ZMod 2) :
    let T_rgb := hM₀.rgbTilingOfColoringFour C; let hT := T_rgb.isRTiling_colorSet c
    hM₀.rgbTilingOfColoringFour (vcsSetColoring hM₀ C c (canalSideSet hM₀ hT F side)) =
      T_rgb.ecsSet c (↑F : Set _) := by
  classical
  intro T_rgb hT; rw [rgbTilingOfColoringFour_vcsSetColoring]; congr 1; ext L'
  let B := canalSideSet hM₀ hT F side
  change (∃ C₁ ∈ B, ∃ C₂ ∉ B, CanalLine.bankPair hM₀ hT L' = s(C₁, C₂)) ↔ L' ∈ (↑F : Set _)
  obtain ⟨u, v, huv, hm', hbp'⟩ := CanalLine.exists_memEdges_of_bankPair hM₀ hT L'
  let Cu := (edgeSubgraph G (T_rgb.colorSet c)).connectedComponentMk u
  let Cv := (edgeSubgraph G (T_rgb.colorSet c)).connectedComponentMk v
  let ind (L : CanalLine _ _ _) K : ZMod 2 := if L.blockPotential hM₀ hT K = side L then 1 else 0
  have hsum_add : (∑ L ∈ F, ind L Cu) + (∑ L ∈ F, ind L Cv) = if L' ∈ F then 1 else 0 := by
    rw [← Finset.sum_add_distrib]
    have hterm L : ind L Cu + ind L Cv = if L = L' then 1 else 0 := by
      obtain ⟨hne, heq⟩ := blockPotential_eq_or_ne hM₀ hT huv L' L hm' rfl rfl
      dsimp only [ind]; rw [zmod2_ite_add]; by_cases hL : L = L'
      · subst hL; simp only [↓reduceIte]; exact ite_eq_right_iff.mpr fun h ↦ (hne rfl h).elim
      · simp only [hL, ↓reduceIte]; exact ite_eq_left_iff.mpr fun h ↦ (h (heq hL)).elim
    simp_rw [hterm, Finset.sum_ite_eq']
  have hxor : (∑ L ∈ F, ind L Cu) + (∑ L ∈ F, ind L Cv) = 1 ↔ (Cu ∈ B ↔ Cv ∉ B) := by
    change _ ↔ ((∑ L ∈ F, ind L Cu) = 1 ↔ (∑ L ∈ F, ind L Cv) ≠ 1)
    rcases zmod2_or (∑ L ∈ F, ind L Cu) with hu | hu <;>
      rcases zmod2_or (∑ L ∈ F, ind L Cv) with hv | hv <;> simp [hu, hv]
  refine ⟨fun ⟨C₁, hC₁, C₂, hC₂, hbp_eq⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have h1 := hxor.mpr (by
      rcases Sym2.eq_iff.mp (hbp_eq.symm.trans hbp') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [iff_of_true hC₁ hC₂, iff_of_false hC₂ (not_not.mpr hC₁)])
    rw [hsum_add] at h1; by_contra hnot; rw [Finset.mem_coe] at hnot; simp [hnot] at h1
  · rw [Finset.mem_coe] at hmem; have hiff := hxor.mp (by simp [hsum_add, hmem])
    by_cases hCu : Cu ∈ B
    · exact ⟨Cu, hCu, Cv, hiff.mp hCu, hbp'⟩
    · exact ⟨Cv, not_not.mp (mt hiff.mpr hCu), Cu, hCu, hbp'.trans Sym2.eq_swap⟩
end Sec2Helpers2

lemma deg5_side_potentials [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) (F : Finset _) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let hT := (hSemi.rgbTilingOfColoringFour C).isRTiling_colorSet .red
    let rC13 := majorRedBlockV13 hEP d₁ hdeg5 C
    let B := canalSideSet hSemi hT F fun L ↦ L.blockPotential hSemi hT rC13 + 1
    rC13 ∉ B ∧ (majorRedBlockV2 hEP d₁ hdeg5 C ∈ B ↔ majorRedCanal12 hEP d₁ hdeg5 hC ∈ F) ∧
    (majorRedBlockV45 hEP d₁ hdeg5 C ∈ B ↔ majorRedCanal34 hEP d₁ hdeg5 hC ∈ F) := by
  classical
  intro hSemi hT rC13 B
  let ind (L : CanalLine _ _ _) K : ZMod 2 :=
    if L.blockPotential hSemi hT K = L.blockPotential hSemi hT rC13 + 1 then 1 else 0
  have hstep {u v} (huv : (G.induce ({d₁.fst}ᶜ : Set V)).Adj u v) (L₀ : CanalLine _ _ _)
      (hm₀ : L₀.memEdges s(u, v)) {K₂} (hK₁ : (edgeSubgraph _ _).connectedComponentMk u = rC13)
      (hK₂ : (edgeSubgraph _ _).connectedComponentMk v = K₂) : K₂ ∈ B ↔ L₀ ∈ F := by
    have hterm L : ind L K₂ = if L = L₀ then 1 else 0 := by
      obtain ⟨hne, heq⟩ := blockPotential_eq_or_ne hSemi hT huv L₀ L hm₀ hK₁ hK₂
      dsimp only [ind]; by_cases hL : L = L₀
      · subst hL; simp only [↓reduceIte]; exact ite_eq_left_iff.mpr fun h ↦
          (h ((zmod2_ne_iff_eq_add_one _ _).mp (hne rfl).symm)).elim
      · simp only [hL, ↓reduceIte]; exact ite_eq_right_iff.mpr fun h ↦
          (zmod2_ne_add_one _ (h.trans (congrArg (· + 1) (heq hL)))).elim
    change (∑ L ∈ F, ind L K₂) = 1 ↔ L₀ ∈ F; simp only [hterm, Finset.sum_ite_eq']
    split_ifs with h <;> simp [h]
  refine ⟨fun hm ↦ ?_,
    hstep (adj_deg5OuterVert_succ _ (card4_of_ep hEP) d₁ hdeg5 0) _
      (memEdges_majorRedCanal12_01 hEP d₁ hdeg5 hC) rfl rfl,
    hstep (adj_deg5OuterVert_succ _ (card4_of_ep hEP) d₁ hdeg5 2) _
      (memEdges_majorRedCanal34_23 hEP d₁ hdeg5 hC) (w2_mem_majorRedBlockV13 hEP d₁ hdeg5 hC) rfl⟩
  have hz : (∑ L ∈ F, ind L rC13) = 0 :=
    Finset.sum_eq_zero fun L _ ↦ ite_eq_right_iff.mpr fun h ↦ (zmod2_ne_add_one _ h).elim
  change (∑ L ∈ F, ind L rC13) = 1 at hm; rw [hz] at hm; exact absurd hm (by decide)

/-- **Lemma `thm:rCijrCLk` (`RGB2_nolineno.tex:303-305`)**:
1. VCS on minor red blocks (`rC(v₂), rC(v₁;v₃), rC(v₄;v₅) ∉ B`) preserves `Deg5StandardColoring`,
   outer coloring `T_rgb'|_Ω = T_rgb|_Ω`, dual chains `(K_r|_{v₁}^{v₃}, K_g|_{v₁}^{v₄})`, and
   `Deg5IsSkeletonEquivalent`.
2. ECS on minor red canal lines (`rCL_12, rCL_34 ∉ S`) equals VCS on minor blocks and preserves
   `Deg5IsSkeletonEquivalent`. -/
theorem rCijrCLk_preserves_skeleton [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C; let T_r := T_rgb.colorSet .red
    let w := deg5OuterVert hEP.isMPG d₁
    (∀ B : Set (edgeSubgraph _ T_r).ConnectedComponent,
      majorRedBlockV2 hEP d₁ hdeg5 C ∉ B → majorRedBlockV13 hEP d₁ hdeg5 C ∉ B →
      majorRedBlockV45 hEP d₁ hdeg5 C ∉ B →
      let C' := vcsSetColoring hSemi C .red B; let T_rgb' := hSemi.rgbTilingOfColoringFour C'
      Deg5StandardColoring hEP.isMPG d₁ C' ∧
      (∀ i : Fin 5, T_rgb'.color s(w i, w (i + 1)) = T_rgb.color s(w i, w (i + 1))) ∧
      (T_rgb'.colorGraph .red).Reachable (w 0) (w 2) ∧
      (T_rgb'.colorGraph .green).Reachable (w 0) (w 3) ∧
      Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_rgb T_rgb') ∧
    (∀ S : Set (CanalLine (M.deleteVertex hEP.isMPG.2.1 d₁.fst)
        (deleteVertexOuterDart hEP.isMPG d₁) T_r),
      majorRedCanal12 hEP d₁ hdeg5 hC ∉ S → majorRedCanal34 hEP d₁ hdeg5 hC ∉ S →
      (∃ B : Set (edgeSubgraph _ T_r).ConnectedComponent,
        majorRedBlockV2 hEP d₁ hdeg5 C ∉ B ∧ majorRedBlockV13 hEP d₁ hdeg5 C ∉ B ∧
        majorRedBlockV45 hEP d₁ hdeg5 C ∉ B ∧
        T_rgb.ecsSet .red S = hSemi.rgbTilingOfColoringFour (vcsSetColoring hSemi C .red B)) ∧
      Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_rgb (T_rgb.ecsSet .red S)) := by
  classical
  intro hSemi T_rgb T_r w
  have hmin B (hn2 : majorRedBlockV2 hEP d₁ hdeg5 C ∉ B)
      (hn13 : majorRedBlockV13 hEP d₁ hdeg5 C ∉ B)
      (hn45 : majorRedBlockV45 hEP d₁ hdeg5 C ∉ B) :
      let C' := vcsSetColoring hSemi C .red B; let T_rgb' := hSemi.rgbTilingOfColoringFour C'
      Deg5StandardColoring hEP.isMPG d₁ C' ∧
      (∀ i : Fin 5, T_rgb'.color s(w i, w (i + 1)) = T_rgb.color s(w i, w (i + 1))) ∧
      (T_rgb'.colorGraph .red).Reachable (w 0) (w 2) ∧
      (T_rgb'.colorGraph .green).Reachable (w 0) (w 3) ∧
      Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_rgb T_rgb' := by
    obtain ⟨hv0, hv2, hv1, _, hv34, _⟩ := vcsSet_deg5_outer_vals hEP d₁ hdeg5 hC B hn13
    have hC' : Deg5StandardColoring hEP.isMPG d₁ (vcsSetColoring hSemi C .red B) :=
      (deg5StandardColoring_iff _ _ _).mpr ⟨hv0, hv1 hn2, hv2, (hv34 hn45).1, (hv34 hn45).2⟩
    have hedge := deg5_outer_edges_eq _ T_rgb (fun i ↦ w i)
      (deg5_outer_edge_colors_ep hEP d₁ hdeg5 hC') (deg5_outer_edge_colors_ep hEP d₁ hdeg5 hC)
    have hkr' := reachable_red_v1_v3 hEP d₁ hdeg5 hC'
    have hkg' := reachable_green_v1_v4 hEP d₁ hdeg5 hC'
    have hsk : Deg5IsSkeletonEquivalent hEP.isMPG d₁ T_rgb _ := ⟨fun i ↦ (hedge i).symm,
      ⟨fun _ ↦ hkr', fun _ ↦ reachable_red_v1_v3 hEP d₁ hdeg5 hC⟩,
      ⟨fun _ ↦ hkg', fun _ ↦ reachable_green_v1_v4 hEP d₁ hdeg5 hC⟩⟩
    exact ⟨hC', hedge, hkr', hkg', hsk⟩
  refine ⟨hmin, fun S hn12 hn34 ↦ ?_⟩
  let _ := Fintype.ofFinite (CanalLine (M.deleteVertex hEP.isMPG.2.1 d₁.fst)
    (deleteVertexOuterDart hEP.isMPG d₁) T_r)
  let hT := T_rgb.isRTiling_colorSet .red; let F := S.toFinset
  let B := canalSideSet hSemi hT F
    fun L ↦ L.blockPotential hSemi hT (majorRedBlockV13 hEP d₁ hdeg5 C) + 1
  obtain ⟨hnB13, hB2, hB45⟩ := deg5_side_potentials hEP d₁ hdeg5 hC F
  have hnB2 : majorRedBlockV2 hEP d₁ hdeg5 C ∉ B := fun h ↦ hn12 (Set.mem_toFinset.mp (hB2.mp h))
  have hnB45 : majorRedBlockV45 hEP d₁ hdeg5 C ∉ B :=
    fun h ↦ hn34 (Set.mem_toFinset.mp (hB45.mp h))
  have hecs : T_rgb.ecsSet .red S =
      hSemi.rgbTilingOfColoringFour (vcsSetColoring hSemi C .red B) := by
    rw [← S.coe_toFinset]; exact (rgbTilingOfColoringFour_ecsSet_eq_vcsSet hSemi C .red F _).symm
  exact ⟨⟨B, hnB2, hnB13, hnB45, hecs⟩, hecs ▸ (hmin B hnB2 hnB13 hnB45).2.2.2.2⟩

end MajorBlocksAndRCijRCLk

end Papers.arxiv_2309_09999
