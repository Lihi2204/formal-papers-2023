module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Anbarloei,
"A more general framework than the delta-primary hyperideals",
arXiv:2304.13526 (v1), https://arxiv.org/abs/2304.13526.
Original paper copyright (c) 2023 M. Anbarloei, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author(s) is implied.
See README.md. -/

public import PaperLib.Algebra.Hyperstructure.KrasnerMNConstructions
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Embedding.Basic

import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for $(t, n)$-Absorbing $\delta$-Semiprimary Hyperideals

This module defines the foundational concepts studied in M. Anbarloei,
"A more general framework than the $\delta$-primary hyperideals" (`arXiv:2304.13526v1`), on top of
the canonical commutative Krasner $(m, n)$-hyperring hierarchy
`Hyperstructure.CommKrasnerMNHyperring` and `Hyperstructure.Hyperideal`:

1. **Hyperideal expansions (`HyperidealExpansion`)**: inflationary monotone operators
   $\delta : \mathcal{HI}(G) \to \mathcal{HI}(G)$, canonical expansions `delta0`, `delta1`,
   `deltaTop`, quotient expansions `quotientExpansion`, intersection preservation
   `IsIntersectionPreserving`, property $(\mathfrak{P})$ (`HasPropertyP`), and
   $\delta\delta'$-homomorphisms (`IsDeltaHom`).
2. **Primary and $(t, n)$-absorbing $\delta$-semiprimary hyperideals**:
   `IsTNAbsorbing`, `IsWeaklyTNAbsorbing`, `IsTNAbsorbingPrimary`, `IsDeltaPrimary`,
   `IsTNAbsorbingDeltaPrimary`, `IsTNAbsorbingDeltaSemiprimary`,
   `IsWeaklyTNAbsorbingDeltaSemiprimary`, `IsStronglyTNAbsorbingDeltaSemiprimary`, and
   `IsStronglyWeaklyTNAbsorbingDeltaSemiprimary`.
3. **$\delta$-$(2, 2)$-zeros and $\delta$-$(t, n)$-zeros**:
   `IsDelta22Zero`, `IsFreeDelta22Zero`, `IsDeltaTNZero`, and `IsFreeDeltaTNZero`.
4. **Cartesian product hyperrings (`G₁ × G₂`) and unital subhyperrings (`Subhyperring`)**:
   scoped `CommKrasnerMNHyperring` structure on `G₁ × G₂`, `prodHyperideal`, `prodExpansion`,
   `piExpansion`, and `Subhyperring` with restriction of hyperideals.

## Main declarations

- `Papers.arxiv_2304_13526.HyperidealExpansion`
- `Papers.arxiv_2304_13526.delta0`, `Papers.arxiv_2304_13526.delta1`,
  `Papers.arxiv_2304_13526.deltaTop`, `Papers.arxiv_2304_13526.quotientExpansion`
- `Papers.arxiv_2304_13526.IsTNAbsorbingDeltaSemiprimary`
- `Papers.arxiv_2304_13526.IsWeaklyTNAbsorbingDeltaSemiprimary`
- `Papers.arxiv_2304_13526.IsStronglyTNAbsorbingDeltaSemiprimary`
- `Papers.arxiv_2304_13526.IsStronglyWeaklyTNAbsorbingDeltaSemiprimary`
- `Papers.arxiv_2304_13526.IsDelta22Zero`, `Papers.arxiv_2304_13526.IsFreeDelta22Zero`
- `Papers.arxiv_2304_13526.IsDeltaTNZero`, `Papers.arxiv_2304_13526.IsFreeDeltaTNZero`
- `Papers.arxiv_2304_13526.Subhyperring`

## Source correspondence

- `main.tex` (`arXiv:2304.13526v1`):
  - Section 1 preliminaries (`main.tex:104-111`, `main.tex:181`, `main.tex:410-412`,
    `main.tex:464`): `HyperidealExpansion`, `delta0`, `delta1`, `deltaTop`, `quotientExpansion`,
    `HyperidealExpansion.IsIntersectionPreserving`, `HyperidealExpansion.HasPropertyP`,
    `IsDeltaHom`, `IsTNAbsorbing`, `IsWeaklyTNAbsorbing`, `IsTNAbsorbingPrimary`,
    `IsDeltaPrimary`, `IsTNAbsorbingDeltaPrimary`, `Subhyperring`.
  - Definition at `main.tex:120-123`: `IsTNAbsorbingDeltaSemiprimary`.
  - Definition at `main.tex:209-211`: `IsWeaklyTNAbsorbingDeltaSemiprimary`.
  - Definition at `main.tex:264-266`: `IsStronglyTNAbsorbingDeltaSemiprimary`,
    `IsStronglyWeaklyTNAbsorbingDeltaSemiprimary`.
  - Definition at `main.tex:267-269`: `IsDelta22Zero`.
  - Definition at `main.tex:282-284`: `IsFreeDelta22Zero`.
  - Definitions at `main.tex:292-294` and `main.tex:363-365`: `IsDeltaTNZero`.
  - Definition at `main.tex:310-312`: `IsFreeDeltaTNZero`.

## Formalization Notes

None in definitions; Note that the definition of a $\delta$-$(t, n)$-zero appears twice verbatim
in `main.tex` (`main.tex:292-294` and `main.tex:363-365`, both with prose typo `(k,n)` for `(t,n)`)
and is unified as `IsDeltaTNZero`.
-/

@[expose] public section

namespace Papers.arxiv_2304_13526

open Hyperstructure
open Hyperstructure.CanonicalMAryHypergroup
open Hyperstructure.CommKrasnerMNHyperring

/-! ### Section 1: Hyperideal Expansions and $\delta\delta'$-Homomorphisms -/

/-- A hyperideal expansion $\delta$ on a commutative Krasner $(m, n)$-hyperring $G$ assigns to each
hyperideal $I$ a hyperideal $\delta(I)$ satisfying $I \le \delta(I)$ and monotonicity
$I \le J \implies \delta(I) \le \delta(J)$. -/
structure HyperidealExpansion (m n : ℕ) (G : Type*) [CommKrasnerMNHyperring m n G] where
  /-- Underlying order-preserving inflationary map on hyperideals. -/
  toFun : Hyperideal m n G → Hyperideal m n G
  /-- Inflationary law $I \subseteq \delta(I)$. -/
  le_apply' : ∀ I : Hyperideal m n G, I ≤ toFun I
  /-- Monotonicity $I \subseteq J \implies \delta(I) \subseteq \delta(J)$. -/
  mono' : Monotone toFun

namespace HyperidealExpansion

section Basic
variable {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]

instance instFunLike :
    FunLike (HyperidealExpansion m n G) (Hyperideal m n G) (Hyperideal m n G) where
  coe δ := δ.toFun
  coe_injective δ₁ δ₂ h := by cases δ₁; cases δ₂; congr

/-- Extensionality for hyperideal expansions. -/
@[ext]
theorem ext {δ₁ δ₂ : HyperidealExpansion m n G}
    (h : ∀ I : Hyperideal m n G, δ₁ I = δ₂ I) : δ₁ = δ₂ :=
  DFunLike.ext δ₁ δ₂ h

/-- Every hyperideal is contained in its image under a hyperideal expansion. -/
theorem le_apply (δ : HyperidealExpansion m n G) (I : Hyperideal m n G) : I ≤ δ I :=
  δ.le_apply' I

/-- Every hyperideal expansion is monotone with respect to hyperideal inclusion. -/
theorem mono (δ : HyperidealExpansion m n G) {I J : Hyperideal m n G} (h : I ≤ J) :
    δ I ≤ δ J :=
  δ.mono' h

/-- Every hyperideal expansion maps the top hyperideal `⊤` to `⊤`. -/
@[simp]
theorem apply_top (δ : HyperidealExpansion m n G) : δ ⊤ = ⊤ :=
  top_unique (δ.le_apply ⊤)

/-- If $\delta(I)$ is proper, then $I$ is proper. -/
theorem ne_top_of_apply_ne_top (δ : HyperidealExpansion m n G) {I : Hyperideal m n G}
    (h : δ I ≠ ⊤) : I ≠ ⊤ :=
  fun hI ↦ h (by simp [hI])

/-- A hyperideal expansion $\delta$ is *intersection preserving* if
$\delta(I \sqcap J) = \delta(I) \sqcap \delta(J)$ for all hyperideals $I, J$. -/
def IsIntersectionPreserving (δ : HyperidealExpansion m n G) : Prop :=
  ∀ I J : Hyperideal m n G, δ (I ⊓ J) = δ I ⊓ δ J

lemma isIntersectionPreserving_def (δ : HyperidealExpansion m n G) :
    δ.IsIntersectionPreserving ↔ ∀ I J : Hyperideal m n G, δ (I ⊓ J) = δ I ⊓ δ J :=
  Iff.rfl

/-- A hyperideal expansion $\delta$ satisfies property $(\mathfrak{P})$ if $\delta(Q) = \top$
holds if and only if $Q = \top$ for every hyperideal $Q$. -/
def HasPropertyP (δ : HyperidealExpansion m n G) : Prop :=
  ∀ Q : Hyperideal m n G, δ Q = ⊤ ↔ Q = ⊤

lemma hasPropertyP_def (δ : HyperidealExpansion m n G) :
    δ.HasPropertyP ↔ ∀ Q : Hyperideal m n G, δ Q = ⊤ ↔ Q = ⊤ :=
  Iff.rfl

end Basic

end HyperidealExpansion

section StandardExpansions
variable {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]

/-- The identity hyperideal expansion $\delta_0(I) = I$. -/
def delta0 : HyperidealExpansion m n G where
  toFun I := I
  le_apply' _ := le_rfl
  mono' _ _ h := h

/-- Applying `delta0` returns the input hyperideal unchanged. -/
@[simp]
theorem delta0_apply (I : Hyperideal m n G) : delta0 I = I := rfl

/-- The identity expansion `delta0` is intersection preserving. -/
theorem isIntersectionPreserving_delta0 :
    (delta0 : HyperidealExpansion m n G).IsIntersectionPreserving :=
  fun _ _ ↦ rfl

/-- The identity expansion `delta0` satisfies property $(\mathfrak{P})$. -/
theorem hasPropertyP_delta0 : (delta0 : HyperidealExpansion m n G).HasPropertyP :=
  fun _ ↦ Iff.rfl

/-- The radical hyperideal expansion $\delta_1(I) = \mathrm{rad}(I)$. -/
def delta1 : HyperidealExpansion m n G where
  toFun := Hyperideal.radical
  le_apply' := Hyperideal.le_radical
  mono' _ _ h := Hyperideal.radical_mono h

/-- Applying `delta1` computes `Hyperideal.radical`. -/
@[simp]
theorem delta1_apply (I : Hyperideal m n G) : delta1 I = I.radical := rfl

/-- The radical expansion `delta1` is idempotent. -/
theorem delta1_idem (I : Hyperideal m n G) : delta1 (delta1 I) = delta1 I :=
  Hyperideal.radical_radical I

/-- The radical of the binary intersection of two hyperideals equals the intersection of their
radicals. -/
theorem radical_inf_eq (I J : Hyperideal m n G) : (I ⊓ J).radical = I.radical ⊓ J.radical := by
  refine le_antisymm (le_inf (Hyperideal.radical_mono inf_le_left)
    (Hyperideal.radical_mono inf_le_right)) fun x hx ↦ ?_
  rcases Hyperideal.mem_inf.mp hx with ⟨hxI, hxJ⟩
  rcases Hyperideal.mem_radical_iff_binPow.mp hxI with ⟨t₁, ht₁, hpow₁⟩
  rcases Hyperideal.mem_radical_iff_binPow.mp hxJ with ⟨t₂, ht₂, hpow₂⟩
  refine Hyperideal.mem_radical_iff_binPow.mpr ⟨t₁ + t₂, by omega, Hyperideal.mem_inf.mpr ⟨?_, ?_⟩⟩
  · rw [binPow_add]
    exact I.binMul_mem_right _ hpow₁
  · rw [binPow_add]
    exact J.binMul_mem_left _ hpow₂

/-- The radical expansion `delta1` is intersection preserving. -/
theorem isIntersectionPreserving_delta1 :
    (delta1 : HyperidealExpansion m n G).IsIntersectionPreserving :=
  radical_inf_eq

/-- The radical expansion `delta1` satisfies property $(\mathfrak{P})$. -/
theorem hasPropertyP_delta1 : (delta1 : HyperidealExpansion m n G).HasPropertyP := by
  intro Q
  simp only [delta1_apply]
  exact not_iff_not.mp Hyperideal.radical_ne_top_iff

/-- The constant top hyperideal expansion $\delta_R(I) = \top$. -/
def deltaTop : HyperidealExpansion m n G where
  toFun _ := ⊤
  le_apply' _ := le_top
  mono' _ _ _ := le_rfl

/-- Applying `deltaTop` returns `⊤`. -/
@[simp]
theorem deltaTop_apply (I : Hyperideal m n G) : deltaTop I = ⊤ := rfl

/-- The constant top expansion `deltaTop` is intersection preserving. -/
theorem isIntersectionPreserving_deltaTop :
    (deltaTop : HyperidealExpansion m n G).IsIntersectionPreserving := by
  intro I J
  simp

/-- The quotient hyperideal expansion $\delta_q$ on `QuotientHyperring P` induced by an expansion
$\delta$ on $G$, satisfying $\delta_q(I / P) = \delta(I) / P$ for every hyperideal $I \ge P$. -/
noncomputable def quotientExpansion (δ : HyperidealExpansion m n G) (P : Hyperideal m n G) :
    HyperidealExpansion m n (QuotientHyperring P) where
  toFun K := QuotientHyperring.mapIdeal P (δ ((QuotientHyperring.mkHom P).comap K))
  le_apply' K := by
    conv_lhs => rw [← QuotientHyperring.mapIdeal_comap P K]
    exact QuotientHyperring.mapIdeal_mono P (δ.le_apply _)
  mono' _ _ h :=
    QuotientHyperring.mapIdeal_mono P (δ.mono ((QuotientHyperring.mkHom P).comap_mono h))

theorem quotientExpansion_apply (δ : HyperidealExpansion m n G) (P : Hyperideal m n G)
    (K : Hyperideal m n (QuotientHyperring P)) :
    quotientExpansion δ P K =
      QuotientHyperring.mapIdeal P (δ ((QuotientHyperring.mkHom P).comap K)) := rfl

/-- Evaluation of `quotientExpansion δ P` on `mapIdeal P I` when `P ≤ I`. -/
@[simp]
theorem quotientExpansion_mapIdeal_of_le (δ : HyperidealExpansion m n G)
    {P I : Hyperideal m n G} (hPI : P ≤ I) :
    quotientExpansion δ P (QuotientHyperring.mapIdeal P I) =
      QuotientHyperring.mapIdeal P (δ I) := by
  rw [quotientExpansion_apply, QuotientHyperring.comap_mapIdeal_of_le hPI]

end StandardExpansions

section DeltaHom
variable {m n : ℕ} {G₁ G₂ : Type*}
  [CommKrasnerMNHyperring m n G₁] [CommKrasnerMNHyperring m n G₂]

/-- A good unital homomorphism `f : G₁ → G₂` is a *$\delta\delta'$-homomorphism* if
$\delta(f^{-1}(Q_2)) = f^{-1}(\delta'(Q_2))$ for every hyperideal $Q_2$ of $G_2$. -/
def IsDeltaHom (δ : HyperidealExpansion m n G₁) (δ' : HyperidealExpansion m n G₂)
    (f : KrasnerMNHom m n G₁ G₂) : Prop :=
  ∀ Q₂ : Hyperideal m n G₂, δ (f.comap Q₂) = f.comap (δ' Q₂)

lemma isDeltaHom_def (δ : HyperidealExpansion m n G₁) (δ' : HyperidealExpansion m n G₂)
    (f : KrasnerMNHom m n G₁ G₂) :
    IsDeltaHom δ δ' f ↔ ∀ Q₂ : Hyperideal m n G₂, δ (f.comap Q₂) = f.comap (δ' Q₂) :=
  Iff.rfl

/-- Every good unital homomorphism is a $\delta_0\delta_0$-homomorphism. -/
theorem isDeltaHom_delta0 (f : KrasnerMNHom m n G₁ G₂) :
    IsDeltaHom (delta0 : HyperidealExpansion m n G₁) (delta0 : HyperidealExpansion m n G₂) f :=
  fun _ ↦ rfl

/-- Every good unital homomorphism is a $\delta_1\delta_1$-homomorphism. -/
theorem isDeltaHom_delta1 (f : KrasnerMNHom m n G₁ G₂) :
    IsDeltaHom (delta1 : HyperidealExpansion m n G₁) (delta1 : HyperidealExpansion m n G₂) f :=
  fun Q₂ ↦ (f.comap_radical Q₂).symm

/-- The canonical quotient projection `mkHom P` is a $\delta\delta_q$-homomorphism for every
hyperideal expansion $\delta$ and hyperideal $P$. -/
theorem isDeltaHom_mkHom_quotientExpansion {G : Type*} [CommKrasnerMNHyperring m n G]
    (δ : HyperidealExpansion m n G) (P : Hyperideal m n G) :
    IsDeltaHom δ (quotientExpansion δ P) (QuotientHyperring.mkHom P) := by
  intro K
  have hPK : P ≤ (QuotientHyperring.mkHom P).comap K := QuotientHyperring.le_comap_mkHom P K
  have hPδ : P ≤ δ ((QuotientHyperring.mkHom P).comap K) := hPK.trans (δ.le_apply _)
  exact (QuotientHyperring.comap_mapIdeal_of_le hPδ).symm

/-- Surjective image of a preimage along a good unital epimorphism recovers the hyperideal. -/
theorem map_comap_eq_of_surjective (f : KrasnerMNHom m n G₁ G₂) (hs : Function.Surjective f)
    (K₂ : Hyperideal m n G₂) : f.map hs (f.comap K₂) = K₂ := by
  ext y
  rcases hs y with ⟨x, rfl⟩
  simp only [KrasnerMNHom.mem_map, KrasnerMNHom.mem_comap]
  exact ⟨fun ⟨_, hx, hfx⟩ ↦ hfx ▸ hx, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- For a surjective $\delta\delta'$-homomorphism `f` and any hyperideal `Q₁` containing `f.ker`,
`δ' (f.map hs Q₁) = f.map hs (δ Q₁)`. -/
theorem IsDeltaHom.map_eq_of_surjective {δ : HyperidealExpansion m n G₁}
    {δ' : HyperidealExpansion m n G₂} {f : KrasnerMNHom m n G₁ G₂}
    (hf : IsDeltaHom δ δ' f) (hs : Function.Surjective f)
    {Q₁ : Hyperideal m n G₁} (hker : f.ker ≤ Q₁) :
    δ' (f.map hs Q₁) = f.map hs (δ Q₁) := by
  have hcomap : f.comap (f.map hs Q₁) = Q₁ := f.comap_map_eq_of_ker_le hs hker
  have hδ : δ Q₁ = f.comap (δ' (f.map hs Q₁)) := by
    conv_lhs => rw [← hcomap]
    exact hf (f.map hs Q₁)
  rw [hδ, map_comap_eq_of_surjective f hs]

end DeltaHom

/-! ### Section 2: Primary, $(t, n)$-Absorbing, and $\delta$-Semiprimary Hyperideals -/

section AbsorbingDefs
variable {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]

/-- Initial prefix embedding of the first `(t - 1) * (n - 1) + 1` indices into
`Fin (t * (n - 1) + 1)` when `1 ≤ t`. -/
def initSubtupleEmb {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1) where
  toFun i := ⟨i.1, by
    have hle : (t - 1) * (n - 1) ≤ t * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
    omega⟩
  inj' i j h := Fin.ext (by simpa using congrArg Fin.val h)

@[simp]
theorem initSubtupleEmb_val {t : ℕ} (ht : 1 ≤ t) (n : ℕ)
    (i : Fin ((t - 1) * (n - 1) + 1)) :
    (initSubtupleEmb ht n i).1 = i.1 := rfl

/-- A proper hyperideal `Q` is *$(t, n)$-absorbing* (`1 ≤ t`) if whenever an iterated $k$-product
of `t * (n - 1) + 1` elements lies in `Q`, there exist `(t - 1) * (n - 1) + 1` of those elements
whose iterated $k$-product lies in `Q`. -/
def IsTNAbsorbing (t : ℕ) (Q : Hyperideal m n G) : Prop :=
  1 ≤ t ∧ 1 ≤ n ∧ Q ≠ ⊤ ∧
    ∀ a : Fin (t * (n - 1) + 1) → G,
      gIter (m := m) (n := n) t a ∈ Q →
        ∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
          gIter (m := m) (n := n) (t - 1) (a ∘ e) ∈ Q

/-- A proper hyperideal `Q` is *weakly $(t, n)$-absorbing* (`1 ≤ t`) if whenever a nonzero iterated
$k$-product of `t * (n - 1) + 1` elements lies in `Q`, there exist `(t - 1) * (n - 1) + 1` of
those elements whose iterated $k$-product lies in `Q`. -/
def IsWeaklyTNAbsorbing (t : ℕ) (Q : Hyperideal m n G) : Prop :=
  1 ≤ t ∧ 1 ≤ n ∧ Q ≠ ⊤ ∧
    ∀ a : Fin (t * (n - 1) + 1) → G,
      gIter (m := m) (n := n) t a ≠ 0 →
      gIter (m := m) (n := n) t a ∈ Q →
        ∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
          gIter (m := m) (n := n) (t - 1) (a ∘ e) ∈ Q

/-- A proper hyperideal `Q` is *$n$-ary $\delta$-primary* if whenever `hmul m a ∈ Q` and `a i ∉ Q`,
replacing slot `i` by `1` yields an element of `δ Q`. -/
def IsDeltaPrimary (δ : HyperidealExpansion m n G) (Q : Hyperideal m n G) : Prop :=
  Q ≠ ⊤ ∧ ∀ (a : Fin n → G) (i : Fin n),
    KrasnerMNHyperring.hmul m a ∈ Q → a i ∉ Q →
      KrasnerMNHyperring.hmul m (Function.update a i 1) ∈ δ Q

/-- For the radical expansion `delta1`, `IsDeltaPrimary delta1 Q` coincides with
`Hyperideal.IsPrimary Q`. -/
@[simp]
theorem isDeltaPrimary_delta1_iff (Q : Hyperideal m n G) :
    IsDeltaPrimary delta1 Q ↔ Q.IsPrimary := by
  rw [IsDeltaPrimary, Hyperideal.isPrimary_def, delta1_apply]

/-- A proper hyperideal `Q` is *$(t, n)$-absorbing $\delta$-primary* (`1 ≤ t`) if whenever
`gIter t a ∈ Q`, either the initial `(t - 1) * (n - 1) + 1`-subproduct lies in `Q` or a distinct
`(t - 1) * (n - 1) + 1`-subproduct lies in `δ Q`. -/
def IsTNAbsorbingDeltaPrimary (δ : HyperidealExpansion m n G) (t : ℕ)
    (Q : Hyperideal m n G) : Prop :=
  ∃ ht : 1 ≤ t, 1 ≤ n ∧ Q ≠ ⊤ ∧
    ∀ a : Fin (t * (n - 1) + 1) → G,
      gIter (m := m) (n := n) t a ∈ Q →
        gIter (m := m) (n := n) (t - 1) (a ∘ initSubtupleEmb ht n) ∈ Q ∨
          ∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
            Finset.univ.map e ≠ Finset.univ.map (initSubtupleEmb ht n) ∧
              gIter (m := m) (n := n) (t - 1) (a ∘ e) ∈ δ Q

/-- A proper hyperideal `Q` is *$(t, n)$-absorbing primary* if it is $(t, n)$-absorbing
$\delta_1$-primary. -/
def IsTNAbsorbingPrimary (t : ℕ) (Q : Hyperideal m n G) : Prop :=
  IsTNAbsorbingDeltaPrimary delta1 t Q

/-- A proper hyperideal `Q` is a *$(t, n)$-absorbing $\delta$-semiprimary hyperideal* (`1 ≤ t`) if
whenever `gIter t a ∈ Q` for `a : Fin (t * (n - 1) + 1) → G`, there exist `(t - 1) * (n - 1) + 1`
entries of `a` whose iterated $k$-product lies in `δ Q`. -/
def IsTNAbsorbingDeltaSemiprimary (δ : HyperidealExpansion m n G) (t : ℕ)
    (Q : Hyperideal m n G) : Prop :=
  1 ≤ t ∧ 1 ≤ n ∧ Q ≠ ⊤ ∧
    ∀ a : Fin (t * (n - 1) + 1) → G,
      gIter (m := m) (n := n) t a ∈ Q →
        ∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
          gIter (m := m) (n := n) (t - 1) (a ∘ e) ∈ δ Q

/-- A proper hyperideal `Q` is a *weakly $(t, n)$-absorbing $\delta$-semiprimary hyperideal*
(`1 ≤ t`) if whenever `0 ≠ gIter t a ∈ Q` for `a : Fin (t * (n - 1) + 1) → G`, there exist
`(t - 1) * (n - 1) + 1` entries of `a` whose iterated $k$-product lies in `δ Q`. -/
def IsWeaklyTNAbsorbingDeltaSemiprimary (δ : HyperidealExpansion m n G) (t : ℕ)
    (Q : Hyperideal m n G) : Prop :=
  1 ≤ t ∧ 1 ≤ n ∧ Q ≠ ⊤ ∧
    ∀ a : Fin (t * (n - 1) + 1) → G,
      gIter (m := m) (n := n) t a ≠ 0 →
      gIter (m := m) (n := n) t a ∈ Q →
        ∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
          gIter (m := m) (n := n) (t - 1) (a ∘ e) ∈ δ Q

/-- For the identity expansion `delta0`, `IsTNAbsorbingDeltaSemiprimary delta0 t Q` coincides with
`IsTNAbsorbing t Q`. -/
@[simp]
theorem isTNAbsorbingDeltaSemiprimary_delta0_iff (t : ℕ) (Q : Hyperideal m n G) :
    IsTNAbsorbingDeltaSemiprimary delta0 t Q ↔ IsTNAbsorbing t Q :=
  Iff.rfl

/-- For the identity expansion `delta0`, `IsWeaklyTNAbsorbingDeltaSemiprimary delta0 t Q` coincides
with `IsWeaklyTNAbsorbing t Q`. -/
@[simp]
theorem isWeaklyTNAbsorbingDeltaSemiprimary_delta0_iff (t : ℕ) (Q : Hyperideal m n G) :
    IsWeaklyTNAbsorbingDeltaSemiprimary delta0 t Q ↔ IsWeaklyTNAbsorbing t Q :=
  Iff.rfl

/-- Every $(t, n)$-absorbing $\delta$-semiprimary hyperideal is weakly $(t, n)$-absorbing
$\delta$-semiprimary. -/
theorem IsTNAbsorbingDeltaSemiprimary.isWeakly {δ : HyperidealExpansion m n G} {t : ℕ}
    {Q : Hyperideal m n G} (hQ : IsTNAbsorbingDeltaSemiprimary δ t Q) :
    IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q :=
  ⟨hQ.1, hQ.2.1, hQ.2.2.1, fun a _ ha ↦ hQ.2.2.2 a ha⟩

/-- Every $(t, n)$-absorbing hyperideal is weakly $(t, n)$-absorbing. -/
theorem IsTNAbsorbing.isWeakly {t : ℕ} {Q : Hyperideal m n G} (hQ : IsTNAbsorbing t Q) :
    IsWeaklyTNAbsorbing t Q :=
  IsTNAbsorbingDeltaSemiprimary.isWeakly (δ := delta0) hQ

/-- Equivalence between subtuple embeddings and cardinality-`((t - 1) * (n - 1) + 1)` finsets for
iterated products in a commutative Krasner $(m, n)$-hyperring. -/
theorem exists_emb_gIter_mem_iff_finsetProd {t : ℕ} {I : Hyperideal m n G}
    {a : Fin (t * (n - 1) + 1) → G} :
    (∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
      gIter (m := m) (n := n) (t - 1) (a ∘ e) ∈ I) ↔
    (∃ s : Finset (Fin (t * (n - 1) + 1)),
      s.card = (t - 1) * (n - 1) + 1 ∧ finsetProd (m := m) (n := n) s a ∈ I) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨Finset.univ.map e, by simp, ?_⟩
    have hmap : Finset.univ.map e = Finset.univ.image e := Finset.map_eq_image e Finset.univ
    rw [hmap, finsetProd_image (fun _ _ _ _ h ↦ e.injective h)]
    rwa [← gIter_eq_finsetProd]
  · rintro ⟨s, hcard, hs⟩
    let eqv : Fin ((t - 1) * (n - 1) + 1) ≃ s :=
      (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1) :=
      eqv.toEmbedding.trans (Function.Embedding.subtype _)
    refine ⟨e, ?_⟩
    rw [gIter_eq_finsetProd]
    have himg : Finset.univ.image e = s := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eqv i).2, fun hx ↦ ⟨eqv.symm ⟨x, hx⟩, by simp⟩⟩
    have hprod : finsetProd (m := m) (n := n) s a =
        finsetProd (m := m) (n := n) Finset.univ (a ∘ e) := by
      rw [← himg, finsetProd_image (fun _ _ _ _ h ↦ e.injective h)]
      rfl
    rwa [← hprod]

/-- Finset-subproduct characterization of `IsTNAbsorbingDeltaSemiprimary`. -/
theorem isTNAbsorbingDeltaSemiprimary_iff_finsetProd {δ : HyperidealExpansion m n G} {t : ℕ}
    {Q : Hyperideal m n G} :
    IsTNAbsorbingDeltaSemiprimary δ t Q ↔
      1 ≤ t ∧ Q ≠ ⊤ ∧
        ∀ a : Fin (t * (n - 1) + 1) → G,
          finsetProd (m := m) (n := n) Finset.univ a ∈ Q →
            ∃ s : Finset (Fin (t * (n - 1) + 1)),
              s.card = (t - 1) * (n - 1) + 1 ∧ finsetProd (m := m) (n := n) s a ∈ δ Q := by
  have hn : 1 ≤ n := by
    have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
    omega
  rw [IsTNAbsorbingDeltaSemiprimary]
  simp only [hn, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun a ↦ ?_
  rw [exists_emb_gIter_mem_iff_finsetProd, gIter_eq_finsetProd]

/-- Finset-subproduct characterization of `IsWeaklyTNAbsorbingDeltaSemiprimary`. -/
theorem isWeaklyTNAbsorbingDeltaSemiprimary_iff_finsetProd {δ : HyperidealExpansion m n G} {t : ℕ}
    {Q : Hyperideal m n G} :
    IsWeaklyTNAbsorbingDeltaSemiprimary δ t Q ↔
      1 ≤ t ∧ Q ≠ ⊤ ∧
        ∀ a : Fin (t * (n - 1) + 1) → G,
          finsetProd (m := m) (n := n) Finset.univ a ≠ 0 →
          finsetProd (m := m) (n := n) Finset.univ a ∈ Q →
            ∃ s : Finset (Fin (t * (n - 1) + 1)),
              s.card = (t - 1) * (n - 1) + 1 ∧ finsetProd (m := m) (n := n) s a ∈ δ Q := by
  have hn : 1 ≤ n := by
    have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
    omega
  rw [IsWeaklyTNAbsorbingDeltaSemiprimary]
  simp only [hn, true_and]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun a ↦ ?_
  rw [exists_emb_gIter_mem_iff_finsetProd, gIter_eq_finsetProd]

/-- In any nontrivial commutative Krasner $(m, n)$-hyperring, `1 ≠ 0`. -/
theorem one_ne_zero_of_nontrivial [Nontrivial G] : (1 : G) ≠ 0 := by
  intro h10
  rcases exists_pair_ne G with ⟨x, y, hxy⟩
  apply hxy
  calc
    x = binMul (m := m) (n := n) 1 x := (one_binMul x).symm
    _ = binMul (m := m) (n := n) 0 x := by rw [h10]
    _ = 0 := zero_binMul x
    _ = binMul (m := m) (n := n) 0 y := (zero_binMul y).symm
    _ = binMul (m := m) (n := n) 1 y := by rw [h10]
    _ = y := one_binMul y

/-- The bottom hyperideal `⊥` of a nontrivial Krasner $(m, n)$-hyperring is always weakly
$(t, n)$-absorbing $\delta$-semiprimary for every `1 ≤ t`. -/
theorem isWeaklyTNAbsorbingDeltaSemiprimary_bot [Nontrivial G] (δ : HyperidealExpansion m n G)
    {t : ℕ} (ht : 1 ≤ t) : IsWeaklyTNAbsorbingDeltaSemiprimary δ t (⊥ : Hyperideal m n G) := by
  have hn : 1 ≤ n := by
    have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
    omega
  refine ⟨ht, hn, ?_, fun a hne hmem ↦ (hne (Hyperideal.mem_bot.mp hmem)).elim⟩
  rw [Hyperideal.ne_top_iff_one_not_mem, Hyperideal.mem_bot]
  exact one_ne_zero_of_nontrivial (m := m) (n := n)

/-- The bottom hyperideal `⊥` of a nontrivial Krasner $(m, n)$-hyperring is always weakly
$(t, n)$-absorbing for every `1 ≤ t`. -/
theorem isWeaklyTNAbsorbing_bot [Nontrivial G] {t : ℕ} (ht : 1 ≤ t) :
    IsWeaklyTNAbsorbing t (⊥ : Hyperideal m n G) :=
  isWeaklyTNAbsorbingDeltaSemiprimary_bot (δ := delta0) ht

/-- Every proper hyperideal is $(t, n)$-absorbing `deltaTop`-semiprimary for every `1 ≤ t`. -/
theorem isTNAbsorbingDeltaSemiprimary_deltaTop {t : ℕ} (ht : 1 ≤ t) {Q : Hyperideal m n G}
    (hQ : Q ≠ ⊤) : IsTNAbsorbingDeltaSemiprimary deltaTop t Q := by
  have hn : 1 ≤ n := by
    have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
    omega
  refine ⟨ht, hn, hQ, fun _ _ ↦ ⟨initSubtupleEmb ht n, ?_⟩⟩
  simp

/-- A proper hyperideal `Q` is *strongly $(t, n)$-absorbing $\delta$-semiprimary* (`1 ≤ t`) if
whenever `gIterSet t Qs ⊆ Q` for a family of hyperideals `Qs`, there exist
`(t - 1) * (n - 1) + 1` of the `Qs` whose setwise $k$-product is contained in `δ Q`. -/
def IsStronglyTNAbsorbingDeltaSemiprimary (δ : HyperidealExpansion m n G) (t : ℕ)
    (Q : Hyperideal m n G) : Prop :=
  1 ≤ t ∧ 1 ≤ n ∧ Q ≠ ⊤ ∧
    ∀ Qs : Fin (t * (n - 1) + 1) → Hyperideal m n G,
      gIterSet (m := m) (n := n) t (fun i ↦ (Qs i : Set G)) ⊆ (Q : Set G) →
        ∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
          gIterSet (m := m) (n := n) (t - 1) (fun j ↦ (Qs (e j) : Set G)) ⊆ (δ Q : Set G)

/-- A proper hyperideal `Q` is *strongly weakly $(t, n)$-absorbing $\delta$-semiprimary* (`1 ≤ t`)
if whenever `gIterSet t Qs ⊆ Q` and `gIterSet t Qs ≠ {0}` for hyperideals `Qs`, there exist
`(t - 1) * (n - 1) + 1` of the `Qs` whose setwise $k$-product is contained in `δ Q`. -/
def IsStronglyWeaklyTNAbsorbingDeltaSemiprimary (δ : HyperidealExpansion m n G) (t : ℕ)
    (Q : Hyperideal m n G) : Prop :=
  1 ≤ t ∧ 1 ≤ n ∧ Q ≠ ⊤ ∧
    ∀ Qs : Fin (t * (n - 1) + 1) → Hyperideal m n G,
      gIterSet (m := m) (n := n) t (fun i ↦ (Qs i : Set G)) ≠ {(0 : G)} →
      gIterSet (m := m) (n := n) t (fun i ↦ (Qs i : Set G)) ⊆ (Q : Set G) →
        ∃ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
          gIterSet (m := m) (n := n) (t - 1) (fun j ↦ (Qs (e j) : Set G)) ⊆ (δ Q : Set G)

/-- Every strongly $(t, n)$-absorbing $\delta$-semiprimary hyperideal is strongly weakly
$(t, n)$-absorbing $\delta$-semiprimary. -/
theorem IsStronglyTNAbsorbingDeltaSemiprimary.isWeakly {δ : HyperidealExpansion m n G} {t : ℕ}
    {Q : Hyperideal m n G} (hQ : IsStronglyTNAbsorbingDeltaSemiprimary δ t Q) :
    IsStronglyWeaklyTNAbsorbingDeltaSemiprimary δ t Q :=
  ⟨hQ.1, hQ.2.1, hQ.2.2.1, fun Qs _ hsub ↦ hQ.2.2.2 Qs hsub⟩

/-- Every proper hyperideal is strongly $(t, n)$-absorbing `deltaTop`-semiprimary for `1 ≤ t`. -/
theorem isStronglyTNAbsorbingDeltaSemiprimary_deltaTop {t : ℕ} (ht : 1 ≤ t)
    {Q : Hyperideal m n G} (hQ : Q ≠ ⊤) : IsStronglyTNAbsorbingDeltaSemiprimary deltaTop t Q := by
  have hn : 1 ≤ n := by
    have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
    omega
  refine ⟨ht, hn, hQ, fun _ _ ↦ ⟨initSubtupleEmb ht n, ?_⟩⟩
  simp

end AbsorbingDefs

/-! ### Section 3: $\delta$-$(2, 2)$-Zeros and $\delta$-$(t, n)$-Zeros -/

section DeltaZeros

/-- In a commutative Krasner $(m, 2)$-hyperring $G$, a triple `(x, y, z)` is a
*$\delta$-$(2, 2)$-zero* of `Q` if `k(x, y, z) = 0` while `k(x, y) ∉ δ Q`, `k(y, z) ∉ δ Q`,
and `k(x, z) ∉ δ Q`. -/
def IsDelta22Zero {m : ℕ} {G : Type*} [CommKrasnerMNHyperring m 2 G]
    (δ : HyperidealExpansion m 2 G) (Q : Hyperideal m 2 G) (x y z : G) : Prop :=
  gIter (m := m) (n := 2) 2 ![x, y, z] = 0 ∧
    KrasnerMNHyperring.hmul m ![x, y] ∉ δ Q ∧
    KrasnerMNHyperring.hmul m ![y, z] ∉ δ Q ∧
    KrasnerMNHyperring.hmul m ![x, z] ∉ δ Q

/-- Evaluation of `hmul` on a 2-tuple `![x, y]` in a Krasner $(m, 2)$-hyperring agrees with
`binMul x y`. -/
@[scoped simp]
theorem hmul_two_eq_binMul {m : ℕ} {G : Type*} [CommKrasnerMNHyperring m 2 G] (x y : G) :
    KrasnerMNHyperring.hmul m ![x, y] = binMul (m := m) (n := 2) x y := by
  rw [binMul_def]
  congr 1
  funext k
  fin_cases k <;> simp [pairPad_apply]

/-- Evaluation of `gIter 2` on a 3-tuple `![x, y, z]` in a Krasner $(m, 2)$-hyperring agrees with
`binMul (binMul x y) z`. -/
@[scoped simp]
theorem gIter_two_two_eq_binMul {m : ℕ} {G : Type*} [CommKrasnerMNHyperring m 2 G] (x y z : G) :
    gIter (m := m) (n := 2) 2 ![x, y, z] =
      binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) z := by
  rw [gIter_succ]
  have h1 : (fun j : Fin 2 ↦
      if j.1 = 0 then gIter (m := m) (n := 2) 1 (fun i : Fin 2 ↦ ![x, y, z] ⟨i.1, by omega⟩)
      else ![x, y, z] ⟨1 + j.1, by omega⟩) =
      ![gIter (m := m) (n := 2) 1 (fun i : Fin 2 ↦ ![x, y, z] ⟨i.1, by omega⟩), z] := by
    funext j; fin_cases j <;> rfl
  rw [h1, hmul_two_eq_binMul]
  congr 1
  rw [gIter_succ]
  have h0 : (fun j : Fin 2 ↦
      if j.1 = 0 then gIter (m := m) (n := 2) 0 (fun i : Fin 1 ↦ ![x, y, z] ⟨i.1, by omega⟩)
      else ![x, y, z] ⟨0 + j.1, by omega⟩) = ![x, y] := by
    funext j; fin_cases j <;> simp [gIter_zero]
  rw [h0, hmul_two_eq_binMul]

/-- Binary-multiplication characterization of `IsDelta22Zero`. -/
theorem isDelta22Zero_iff_binMul {m : ℕ} {G : Type*} [CommKrasnerMNHyperring m 2 G]
    {δ : HyperidealExpansion m 2 G} {Q : Hyperideal m 2 G} {x y z : G} :
    IsDelta22Zero δ Q x y z ↔
      binMul (m := m) (n := 2) (binMul (m := m) (n := 2) x y) z = 0 ∧
        binMul (m := m) (n := 2) x y ∉ δ Q ∧
        binMul (m := m) (n := 2) y z ∉ δ Q ∧
        binMul (m := m) (n := 2) x z ∉ δ Q := by
  simp [IsDelta22Zero]

/-- In a commutative Krasner $(m, 2)$-hyperring $G$, `Q` is a *free $\delta$-$(2, 2)$-zero* with
respect to `(Q₁, Q₂, Q₃)` if no `(q₁, q₂, q₃) ∈ Q₁ × Q₂ × Q₃` is a $\delta$-$(2, 2)$-zero of
`Q`. -/
def IsFreeDelta22Zero {m : ℕ} {G : Type*} [CommKrasnerMNHyperring m 2 G]
    (δ : HyperidealExpansion m 2 G) (Q Q₁ Q₂ Q₃ : Hyperideal m 2 G) : Prop :=
  ∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, ∀ q₃ ∈ Q₃, ¬ IsDelta22Zero δ Q q₁ q₂ q₃

/-- Every $(2, 2)$-absorbing $\delta$-semiprimary hyperideal is a free $\delta$-$(2, 2)$-zero with
respect to any triple of hyperideals `(Q₁, Q₂, Q₃)`. -/
theorem IsTNAbsorbingDeltaSemiprimary.isFreeDelta22Zero {m : ℕ} {G : Type*}
    [CommKrasnerMNHyperring m 2 G] {δ : HyperidealExpansion m 2 G} {Q : Hyperideal m 2 G}
    (hQ : IsTNAbsorbingDeltaSemiprimary δ 2 Q) (Q₁ Q₂ Q₃ : Hyperideal m 2 G) :
    IsFreeDelta22Zero δ Q Q₁ Q₂ Q₃ := by
  intro q₁ _ q₂ _ q₃ _ hzero
  rcases hzero with ⟨h0, h12, h23, h13⟩
  have hmem : gIter (m := m) (n := 2) 2 ![q₁, q₂, q₃] ∈ Q := by
    rw [h0]; exact Q.zero_mem
  rcases (isTNAbsorbingDeltaSemiprimary_iff_finsetProd.mp hQ).2.2 ![q₁, q₂, q₃]
      (by rwa [← gIter_eq_finsetProd]) with ⟨s, hcard, hs⟩
  have hcompl : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s)]
    simp [hcard]
  rcases Finset.card_eq_one.mp hcompl with ⟨k, hk⟩
  have hs_eq : s = Finset.univ.erase k := by
    ext j
    have : j ∈ Finset.univ \ s ↔ j = k := by rw [hk, Finset.mem_singleton]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
    simp [Finset.mem_erase, not_iff_comm.mp this]
  rw [hs_eq] at hs
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk_cases with rfl | rfl | rfl
  · have hp : finsetProd (m := m) (n := 2) (Finset.univ.erase 0) ![q₁, q₂, q₃] =
        binMul (m := m) (n := 2) q₂ q₃ := by
      have : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
      rw [this, finsetProd_insert (by decide), finsetProd_singleton]
      rfl
    rw [hp, ← hmul_two_eq_binMul] at hs
    exact h23 hs
  · have hp : finsetProd (m := m) (n := 2) (Finset.univ.erase 1) ![q₁, q₂, q₃] =
        binMul (m := m) (n := 2) q₁ q₃ := by
      have : (Finset.univ.erase (1 : Fin 3)) = {0, 2} := by decide
      rw [this, finsetProd_insert (by decide), finsetProd_singleton]
      rfl
    rw [hp, ← hmul_two_eq_binMul] at hs
    exact h13 hs
  · have hp : finsetProd (m := m) (n := 2) (Finset.univ.erase 2) ![q₁, q₂, q₃] =
        binMul (m := m) (n := 2) q₁ q₂ := by
      have : (Finset.univ.erase (2 : Fin 3)) = {0, 1} := by decide
      rw [this, finsetProd_insert (by decide), finsetProd_singleton]
      rfl
    rw [hp, ← hmul_two_eq_binMul] at hs
    exact h12 hs

/-- A tuple `a : Fin (t * (n - 1) + 1) → G` is a *$\delta$-$(t, n)$-zero* of `Q` (`1 ≤ t`) if
`gIter t a = 0` and no `(t - 1) * (n - 1) + 1`-subproduct of `a` lies in `δ Q`. -/
def IsDeltaTNZero {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]
    (δ : HyperidealExpansion m n G) (t : ℕ) (Q : Hyperideal m n G)
    (a : Fin (t * (n - 1) + 1) → G) : Prop :=
  1 ≤ t ∧ 1 ≤ n ∧ gIter (m := m) (n := n) t a = 0 ∧
    ∀ e : Fin ((t - 1) * (n - 1) + 1) ↪ Fin (t * (n - 1) + 1),
      gIter (m := m) (n := n) (t - 1) (a ∘ e) ∉ δ Q

/-- Finset-subproduct characterization of `IsDeltaTNZero`. -/
theorem isDeltaTNZero_iff_finsetProd {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]
    {δ : HyperidealExpansion m n G} {t : ℕ} {Q : Hyperideal m n G}
    {a : Fin (t * (n - 1) + 1) → G} :
    IsDeltaTNZero δ t Q a ↔
      1 ≤ t ∧ finsetProd (m := m) (n := n) Finset.univ a = 0 ∧
        ∀ s : Finset (Fin (t * (n - 1) + 1)),
          s.card = (t - 1) * (n - 1) + 1 → finsetProd (m := m) (n := n) s a ∉ δ Q := by
  have hn : 1 ≤ n := by
    have := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
    omega
  simp only [IsDeltaTNZero, hn, true_and, gIter_eq_finsetProd]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hneg := not_congr
    (exists_emb_gIter_mem_iff_finsetProd (m := m) (n := n) (t := t) (I := δ Q) (a := a))
  simp only [gIter_eq_finsetProd] at hneg
  push Not at hneg
  exact hneg

/-- A hyperideal `Q` is a *free $\delta$-$(t, n)$-zero* with respect to a tuple of hyperideals `Qs`
if no selector `q` with `∀ i, q i ∈ Qs i` is a $\delta$-$(t, n)$-zero of `Q`. -/
def IsFreeDeltaTNZero {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]
    (δ : HyperidealExpansion m n G) (t : ℕ) (Q : Hyperideal m n G)
    (Qs : Fin (t * (n - 1) + 1) → Hyperideal m n G) : Prop :=
  1 ≤ t ∧ 1 ≤ n ∧
    ∀ q : Fin (t * (n - 1) + 1) → G, (∀ i, q i ∈ Qs i) → ¬ IsDeltaTNZero δ t Q q

/-- Every $(t, n)$-absorbing $\delta$-semiprimary hyperideal is a free $\delta$-$(t, n)$-zero with
respect to any family of hyperideals `Qs`. -/
theorem IsTNAbsorbingDeltaSemiprimary.isFreeDeltaTNZero {m n : ℕ} {G : Type*}
    [CommKrasnerMNHyperring m n G] {δ : HyperidealExpansion m n G} {t : ℕ}
    {Q : Hyperideal m n G} (hQ : IsTNAbsorbingDeltaSemiprimary δ t Q)
    (Qs : Fin (t * (n - 1) + 1) → Hyperideal m n G) :
    IsFreeDeltaTNZero δ t Q Qs := by
  refine ⟨hQ.1, hQ.2.1, fun q _ hzero ↦ ?_⟩
  have hmem : gIter (m := m) (n := n) t q ∈ Q := by
    rw [hzero.2.2.1]; exact Q.zero_mem
  rcases hQ.2.2.2 q hmem with ⟨e, he⟩
  exact hzero.2.2.2 e he

end DeltaZeros

/-! ### Section 4: Binary Product Hyperrings (`G₁ × G₂`) and Subhyperrings -/

section BinaryProduct
variable {m n : ℕ} {G₁ G₂ : Type*}
  [CommKrasnerMNHyperring m n G₁] [CommKrasnerMNHyperring m n G₂]

/-- Coordinatewise commutative Krasner $(m, n)$-hyperring structure on the binary product
`G₁ × G₂`. -/
scoped instance instProdCommKrasnerMNHyperring : CommKrasnerMNHyperring m n (G₁ × G₂) where
  zero := (0, 0)
  neg p := (-p.1, -p.2)
  one := (1, 1)
  two_le := CanonicalMAryHypergroup.two_le (m := m) (H := G₁)
  hadd x := {z | z.1 ∈ CanonicalMAryHypergroup.hadd (fun k ↦ (x k).1) ∧
                 z.2 ∈ CanonicalMAryHypergroup.hadd (fun k ↦ (x k).2)}
  hadd_nonempty x := by
    rcases CanonicalMAryHypergroup.hadd_nonempty (fun k ↦ (x k).1) with ⟨a, ha⟩
    rcases CanonicalMAryHypergroup.hadd_nonempty (fun k ↦ (x k).2) with ⟨b, hb⟩
    exact ⟨(a, b), ha, hb⟩
  hadd_comm x σ := by
    ext z
    simp only [Set.mem_ofPred_eq, Function.comp_apply]
    have h1 := CanonicalMAryHypergroup.hadd_comm (fun k ↦ (x k).1) σ
    have h2 := CanonicalMAryHypergroup.hadd_comm (fun k ↦ (x k).2) σ
    exact and_congr (Iff.of_eq (congrArg (z.1 ∈ ·) h1)) (Iff.of_eq (congrArg (z.2 ∈ ·) h2))
  hadd_assoc x i j := by
    have hslice : ∀ (s : Fin m) (z : G₁ × G₂),
        z ∈ sliceApply (fun y : Fin m → G₁ × G₂ ↦
          {w | w.1 ∈ CanonicalMAryHypergroup.hadd (fun k ↦ (y k).1) ∧
               w.2 ∈ CanonicalMAryHypergroup.hadd (fun k ↦ (y k).2)}) x s ↔
        z.1 ∈ sliceApply CanonicalMAryHypergroup.hadd (fun k ↦ (x k).1) s ∧
        z.2 ∈ sliceApply CanonicalMAryHypergroup.hadd (fun k ↦ (x k).2) s := by
      intro s z
      rw [mem_sliceApply, mem_sliceApply, mem_sliceApply]
      constructor
      · rintro ⟨y, ⟨hy1, hy2⟩, hz1, hz2⟩
        refine ⟨⟨y.1, hy1, ?_⟩, ⟨y.2, hy2, ?_⟩⟩
        · convert hz1 using 2
          funext k; dsimp only; split_ifs <;> rfl
        · convert hz2 using 2
          funext k; dsimp only; split_ifs <;> rfl
      · rintro ⟨⟨y1, hy1, hz1⟩, ⟨y2, hy2, hz2⟩⟩
        refine ⟨(y1, y2), ⟨hy1, hy2⟩, ?_, ?_⟩
        · convert hz1 using 2
          funext k; dsimp only; split_ifs <;> rfl
        · convert hz2 using 2
          funext k; dsimp only; split_ifs <;> rfl
    ext z
    rw [hslice i, hslice j,
      CanonicalMAryHypergroup.hadd_assoc (fun k ↦ (x k).1) i j,
      CanonicalMAryHypergroup.hadd_assoc (fun k ↦ (x k).2) i j]
  hadd_zero a := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.ext_iff]
    have hp1 : (fun k : Fin m ↦ (singlePad (0 : G₁ × G₂) a k).1) = singlePad (0 : G₁) a.1 := by
      funext k; simp only [singlePad_apply]; split_ifs <;> rfl
    have hp2 : (fun k : Fin m ↦ (singlePad (0 : G₁ × G₂) a k).2) = singlePad (0 : G₂) a.2 := by
      funext k; simp only [singlePad_apply]; split_ifs <;> rfl
    rw [hp1, hp2, CanonicalMAryHypergroup.hadd_zero, CanonicalMAryHypergroup.hadd_zero]
    simp
  zero_mem_hadd_neg a := by
    have hp1 : (fun k : Fin m ↦ (pairPad (0 : G₁ × G₂) a (-a.1, -a.2) k).1) =
        pairPad (0 : G₁) a.1 (-a.1) := by
      funext k; simp only [pairPad_apply]; split_ifs <;> rfl
    have hp2 : (fun k : Fin m ↦ (pairPad (0 : G₁ × G₂) a (-a.1, -a.2) k).2) =
        pairPad (0 : G₂) a.2 (-a.2) := by
      funext k; simp only [pairPad_apply]; split_ifs <;> rfl
    exact ⟨by rw [hp1]; exact CanonicalMAryHypergroup.zero_mem_hadd_neg a.1,
           by rw [hp2]; exact CanonicalMAryHypergroup.zero_mem_hadd_neg a.2⟩
  neg_unique a b h := by
    have hp1 : (fun k : Fin m ↦ (pairPad (0 : G₁ × G₂) a b k).1) = pairPad (0 : G₁) a.1 b.1 := by
      funext k; simp only [pairPad_apply]; split_ifs <;> rfl
    have hp2 : (fun k : Fin m ↦ (pairPad (0 : G₁ × G₂) a b k).2) = pairPad (0 : G₂) a.2 b.2 := by
      funext k; simp only [pairPad_apply]; split_ifs <;> rfl
    rcases h with ⟨h1, h2⟩
    rw [hp1] at h1; rw [hp2] at h2
    exact Prod.ext (CanonicalMAryHypergroup.neg_unique a.1 b.1 h1)
      (CanonicalMAryHypergroup.neg_unique a.2 b.2 h2)
  hadd_rev a x i h := by
    rcases h with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · convert CanonicalMAryHypergroup.hadd_rev a.1 (fun k ↦ (x k).1) i h1 using 2
      funext k; by_cases hki : k = i <;> simp [hki]
    · convert CanonicalMAryHypergroup.hadd_rev a.2 (fun k ↦ (x k).2) i h2 using 2
      funext k; by_cases hki : k = i <;> simp [hki]
  two_le_mul := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G₁)
  hmul a := (KrasnerMNHyperring.hmul m (fun k ↦ (a k).1),
             KrasnerMNHyperring.hmul m (fun k ↦ (a k).2))
  hmul_assoc x i j := by
    have hslice1 : ∀ s : Fin n,
        (mulSliceApply (fun a : Fin n → G₁ × G₂ ↦
          (KrasnerMNHyperring.hmul m (fun k ↦ (a k).1),
           KrasnerMNHyperring.hmul m (fun k ↦ (a k).2))) x s).1 =
        mulSliceApply (KrasnerMNHyperring.hmul m) (fun k ↦ (x k).1) s := fun s ↦ by
      rw [mulSliceApply_def, mulSliceApply_def]
      change KrasnerMNHyperring.hmul m _ = KrasnerMNHyperring.hmul m _
      congr 1
      funext k; dsimp only; split_ifs <;> rfl
    have hslice2 : ∀ s : Fin n,
        (mulSliceApply (fun a : Fin n → G₁ × G₂ ↦
          (KrasnerMNHyperring.hmul m (fun k ↦ (a k).1),
           KrasnerMNHyperring.hmul m (fun k ↦ (a k).2))) x s).2 =
        mulSliceApply (KrasnerMNHyperring.hmul m) (fun k ↦ (x k).2) s := fun s ↦ by
      rw [mulSliceApply_def, mulSliceApply_def]
      change KrasnerMNHyperring.hmul m _ = KrasnerMNHyperring.hmul m _
      congr 1
      funext k; dsimp only; split_ifs <;> rfl
    exact Prod.ext
      (by rw [hslice1 i, hslice1 j, KrasnerMNHyperring.hmul_assoc (m := m) (fun k ↦ (x k).1) i j])
      (by rw [hslice2 i, hslice2 j, KrasnerMNHyperring.hmul_assoc (m := m) (fun k ↦ (x k).2) i j])
  hmul_hadd a i x := by
    have hu1 : ∀ u : G₁ × G₂,
        (fun k : Fin n ↦ (Function.update a i u k).1) =
          Function.update (fun k ↦ (a k).1) i u.1 := fun u ↦ by
      funext k; by_cases hki : k = i <;> simp [hki]
    have hu2 : ∀ u : G₁ × G₂,
        (fun k : Fin n ↦ (Function.update a i u k).2) =
          Function.update (fun k ↦ (a k).2) i u.2 := fun u ↦ by
      funext k; by_cases hki : k = i <;> simp [hki]
    ext z
    constructor
    · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
      have hd1 := KrasnerMNHyperring.hmul_hadd (m := m) (fun k ↦ (a k).1) i (fun j ↦ (x j).1)
      have hd2 := KrasnerMNHyperring.hmul_hadd (m := m) (fun k ↦ (a k).2) i (fun j ↦ (x j).2)
      refine ⟨?_, ?_⟩
      · have hm1 : KrasnerMNHyperring.hmul m (Function.update (fun k ↦ (a k).1) i y.1) ∈
            CanonicalMAryHypergroup.hadd (fun j ↦
              KrasnerMNHyperring.hmul m (Function.update (fun k ↦ (a k).1) i (x j).1)) := by
          rw [← hd1]; exact ⟨y.1, hy1, rfl⟩
        simpa only [hu1] using hm1
      · have hm2 : KrasnerMNHyperring.hmul m (Function.update (fun k ↦ (a k).2) i y.2) ∈
            CanonicalMAryHypergroup.hadd (fun j ↦
              KrasnerMNHyperring.hmul m (Function.update (fun k ↦ (a k).2) i (x j).2)) := by
          rw [← hd2]; exact ⟨y.2, hy2, rfl⟩
        simpa only [hu2] using hm2
    · rintro ⟨hz1, hz2⟩
      have hd1 := KrasnerMNHyperring.hmul_hadd (m := m) (fun k ↦ (a k).1) i (fun j ↦ (x j).1)
      have hd2 := KrasnerMNHyperring.hmul_hadd (m := m) (fun k ↦ (a k).2) i (fun j ↦ (x j).2)
      simp only [hu1] at hz1; simp only [hu2] at hz2
      rw [← hd1] at hz1; rw [← hd2] at hz2
      rcases hz1 with ⟨y1, hy1, hzy1⟩
      rcases hz2 with ⟨y2, hy2, hzy2⟩
      refine ⟨(y1, y2), ⟨hy1, hy2⟩, Prod.ext ?_ ?_⟩
      · simpa only [hu1] using hzy1
      · simpa only [hu2] using hzy2
  hmul_zero a i h0 := Prod.ext
    (KrasnerMNHyperring.hmul_zero (m := m) (fun k ↦ (a k).1) i (congrArg Prod.fst h0))
    (KrasnerMNHyperring.hmul_zero (m := m) (fun k ↦ (a k).2) i (congrArg Prod.snd h0))
  hmul_comm a σ := Prod.ext
    (CommKrasnerMNHyperring.hmul_comm (m := m) (fun k ↦ (a k).1) σ)
    (CommKrasnerMNHyperring.hmul_comm (m := m) (fun k ↦ (a k).2) σ)
  hmul_one a := by
    have hp1 : (fun k : Fin n ↦ (singlePad (1 : G₁ × G₂) a k).1) = singlePad (1 : G₁) a.1 := by
      funext k; simp only [singlePad_apply]; split_ifs <;> rfl
    have hp2 : (fun k : Fin n ↦ (singlePad (1 : G₁ × G₂) a k).2) = singlePad (1 : G₂) a.2 := by
      funext k; simp only [singlePad_apply]; split_ifs <;> rfl
    exact Prod.ext (by rw [hp1, CommKrasnerMNHyperring.hmul_one])
      (by rw [hp2, CommKrasnerMNHyperring.hmul_one])

@[scoped simp]
theorem prod_hmul_fst (a : Fin n → G₁ × G₂) :
    (KrasnerMNHyperring.hmul m a).1 = KrasnerMNHyperring.hmul m (fun k ↦ (a k).1) := rfl

@[scoped simp]
theorem prod_hmul_snd (a : Fin n → G₁ × G₂) :
    (KrasnerMNHyperring.hmul m a).2 = KrasnerMNHyperring.hmul m (fun k ↦ (a k).2) := rfl

@[scoped simp]
theorem prod_binMul (x y : G₁ × G₂) :
    binMul (m := m) (n := n) x y =
      (binMul (m := m) (n := n) x.1 y.1, binMul (m := m) (n := n) x.2 y.2) := by
  rw [binMul_def, binMul_def, binMul_def]
  refine Prod.ext ?_ ?_
  · rw [prod_hmul_fst]; congr 1; funext k
    simp only [pairPad_apply]; split_ifs <;> rfl
  · rw [prod_hmul_snd]; congr 1; funext k
    simp only [pairPad_apply]; split_ifs <;> rfl

@[scoped simp]
theorem prod_finsetProd {ι : Type*} (s : Finset ι) (f : ι → G₁ × G₂) :
    finsetProd (m := m) (n := n) s f =
      (finsetProd (m := m) (n := n) s (fun i ↦ (f i).1),
       finsetProd (m := m) (n := n) s (fun i ↦ (f i).2)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetProd_empty]; rfl
  | @insert a s ha ih => simp [finsetProd_insert ha, ih]

@[scoped simp]
theorem prod_gIter (k : ℕ) (a : Fin (k * (n - 1) + 1) → G₁ × G₂) :
    gIter (m := m) (n := n) k a =
      (gIter (m := m) (n := n) k (fun i ↦ (a i).1),
       gIter (m := m) (n := n) k (fun i ↦ (a i).2)) := by
  rw [gIter_eq_finsetProd, gIter_eq_finsetProd, gIter_eq_finsetProd, prod_finsetProd]

/-- Product hyperideal `Q₁ × Q₂` inside `G₁ × G₂`. -/
def prodHyperideal (Q₁ : Hyperideal m n G₁) (Q₂ : Hyperideal m n G₂) :
    Hyperideal m n (G₁ × G₂) where
  carrier := {p | p.1 ∈ Q₁ ∧ p.2 ∈ Q₂}
  zero_mem' := ⟨Q₁.zero_mem, Q₂.zero_mem⟩
  neg_mem' hp := ⟨Q₁.neg_mem hp.1, Q₂.neg_mem hp.2⟩
  hadd_mem' hx _ hz := ⟨Q₁.hadd_mem (fun k ↦ (hx k).1) hz.1, Q₂.hadd_mem (fun k ↦ (hx k).2) hz.2⟩
  hmul_mem' i hi := ⟨Q₁.hmul_mem i hi.1, Q₂.hmul_mem i hi.2⟩

@[simp]
theorem mem_prodHyperideal {Q₁ : Hyperideal m n G₁} {Q₂ : Hyperideal m n G₂} {p : G₁ × G₂} :
    p ∈ prodHyperideal Q₁ Q₂ ↔ p.1 ∈ Q₁ ∧ p.2 ∈ Q₂ := Iff.rfl

theorem prodHyperideal_ne_top_iff {Q₁ : Hyperideal m n G₁} {Q₂ : Hyperideal m n G₂} :
    prodHyperideal Q₁ Q₂ ≠ ⊤ ↔ Q₁ ≠ ⊤ ∨ Q₂ ≠ ⊤ := by
  simp only [Hyperideal.ne_top_iff_one_not_mem, mem_prodHyperideal]
  exact not_and_or

/-- First-coordinate slice of a hyperideal `J` of `G₁ × G₂`. -/
def fstHyperideal (J : Hyperideal m n (G₁ × G₂)) : Hyperideal m n G₁ where
  carrier := {a | (a, (0 : G₂)) ∈ J}
  zero_mem' := J.zero_mem
  neg_mem' ha := by simpa using J.neg_mem ha
  hadd_mem' {a} ha z hz := by
    refine J.hadd_mem (a := fun k ↦ (a k, 0)) ha ⟨hz, ?_⟩
    have h0 : (fun _ : Fin m ↦ (0 : G₂)) = singlePad (0 : G₂) 0 := by
      funext k; simp [singlePad_apply]
    rw [h0, CanonicalMAryHypergroup.hadd_zero]
    rfl
  hmul_mem' {a} i hi := by
    have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G₂)
    have h0 : KrasnerMNHyperring.hmul m (fun _ : Fin n ↦ (0 : G₂)) = 0 :=
      KrasnerMNHyperring.hmul_zero (m := m) _ ⟨0, by omega⟩ rfl
    have heq : KrasnerMNHyperring.hmul m (fun k ↦ (a k, (0 : G₂))) =
        (KrasnerMNHyperring.hmul m a, 0) := Prod.ext rfl h0
    change (KrasnerMNHyperring.hmul m a, 0) ∈ J
    rw [← heq]
    exact J.hmul_mem (a := fun k ↦ (a k, 0)) i hi

@[simp]
theorem mem_fstHyperideal {J : Hyperideal m n (G₁ × G₂)} {a : G₁} :
    a ∈ fstHyperideal J ↔ (a, (0 : G₂)) ∈ J := Iff.rfl

/-- Second-coordinate slice of a hyperideal `J` of `G₁ × G₂`. -/
def sndHyperideal (J : Hyperideal m n (G₁ × G₂)) : Hyperideal m n G₂ where
  carrier := {b | ((0 : G₁), b) ∈ J}
  zero_mem' := J.zero_mem
  neg_mem' hb := by simpa using J.neg_mem hb
  hadd_mem' {b} hb z hz := by
    refine J.hadd_mem (a := fun k ↦ (0, b k)) hb ⟨?_, hz⟩
    have h0 : (fun _ : Fin m ↦ (0 : G₁)) = singlePad (0 : G₁) 0 := by
      funext k; simp [singlePad_apply]
    rw [h0, CanonicalMAryHypergroup.hadd_zero]
    rfl
  hmul_mem' {b} i hi := by
    have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G₁)
    have h0 : KrasnerMNHyperring.hmul m (fun _ : Fin n ↦ (0 : G₁)) = 0 :=
      KrasnerMNHyperring.hmul_zero (m := m) _ ⟨0, by omega⟩ rfl
    have heq : KrasnerMNHyperring.hmul m (fun k ↦ ((0 : G₁), b k)) =
        (0, KrasnerMNHyperring.hmul m b) := Prod.ext h0 rfl
    change (0, KrasnerMNHyperring.hmul m b) ∈ J
    rw [← heq]
    exact J.hmul_mem (a := fun k ↦ (0, b k)) i hi

@[simp]
theorem mem_sndHyperideal {J : Hyperideal m n (G₁ × G₂)} {b : G₂} :
    b ∈ sndHyperideal J ↔ ((0 : G₁), b) ∈ J := Iff.rfl

/-- Every hyperideal of `G₁ × G₂` decomposes as `prodHyperideal` of its slices. -/
theorem eq_prodHyperideal_fst_snd (J : Hyperideal m n (G₁ × G₂)) :
    J = prodHyperideal (fstHyperideal J) (sndHyperideal J) := by
  have hm := CanonicalMAryHypergroup.two_le (m := m) (H := G₂)
  ext ⟨a, b⟩
  simp only [mem_prodHyperideal, mem_fstHyperideal, mem_sndHyperideal]
  constructor
  · intro hab
    refine ⟨?_, ?_⟩
    · have h1 : binMul (m := m) (n := n) ((1 : G₁), (0 : G₂)) (a, b) ∈ J :=
        J.binMul_mem_left (1, 0) hab
      simpa [prod_binMul] using h1
    · have h2 : binMul (m := m) (n := n) ((0 : G₁), (1 : G₂)) (a, b) ∈ J :=
        J.binMul_mem_left (0, 1) hab
      simpa [prod_binMul] using h2
  · rintro ⟨ha, hb⟩
    have hmem : (a, b) ∈ binAdd (m := m) ((a, (0 : G₂))) ((0 : G₁), b) := by
      rw [binAdd_def]
      have hp1 : (fun k : Fin m ↦ (pairPad (0 : G₁ × G₂) (a, 0) (0, b) k).1) =
          singlePad (0 : G₁) a := by
        funext k; simp only [pairPad_apply, singlePad_apply]; split_ifs <;> rfl
      have hp2 : (fun k : Fin m ↦ (pairPad (0 : G₁ × G₂) (a, 0) (0, b) k).2) =
          singlePad (0 : G₂) b ∘ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        funext k
        by_cases hk0 : k = ⟨0, by omega⟩
        · subst hk0; simp
        · by_cases hk1 : k = ⟨1, by omega⟩
          · subst hk1; simp
          · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hk0 hk1]
            simp [pairPad_apply, singlePad_apply,
              show k.1 ≠ 0 from fun h ↦ hk0 (Fin.ext h),
              show k.1 ≠ 1 from fun h ↦ hk1 (Fin.ext h)]
      refine ⟨?_, ?_⟩
      · change a ∈ CanonicalMAryHypergroup.hadd _
        rw [hp1, CanonicalMAryHypergroup.hadd_zero]
        rfl
      · change b ∈ CanonicalMAryHypergroup.hadd _
        rw [hp2, CanonicalMAryHypergroup.hadd_comm, CanonicalMAryHypergroup.hadd_zero]
        rfl
    exact J.binAdd_mem ha hb hmem

/-- Product hyperideal expansion `δ₁ × δ₂` on `G₁ × G₂`. -/
def prodExpansion (δ₁ : HyperidealExpansion m n G₁) (δ₂ : HyperidealExpansion m n G₂) :
    HyperidealExpansion m n (G₁ × G₂) where
  toFun J := prodHyperideal (δ₁ (fstHyperideal J)) (δ₂ (sndHyperideal J))
  le_apply' J := by
    conv_lhs => rw [eq_prodHyperideal_fst_snd J]
    exact fun p hp ↦ ⟨δ₁.le_apply _ hp.1, δ₂.le_apply _ hp.2⟩
  mono' J₁ J₂ h p hp :=
    ⟨δ₁.mono (fun _ hx ↦ h hx) hp.1, δ₂.mono (fun _ hx ↦ h hx) hp.2⟩

theorem prodExpansion_apply (δ₁ : HyperidealExpansion m n G₁)
    (δ₂ : HyperidealExpansion m n G₂) (J : Hyperideal m n (G₁ × G₂)) :
    prodExpansion δ₁ δ₂ J = prodHyperideal (δ₁ (fstHyperideal J)) (δ₂ (sndHyperideal J)) := rfl

@[simp]
theorem prodExpansion_prodHyperideal (δ₁ : HyperidealExpansion m n G₁)
    (δ₂ : HyperidealExpansion m n G₂) (Q₁ : Hyperideal m n G₁) (Q₂ : Hyperideal m n G₂) :
    prodExpansion δ₁ δ₂ (prodHyperideal Q₁ Q₂) = prodHyperideal (δ₁ Q₁) (δ₂ Q₂) := by
  have h1 : fstHyperideal (prodHyperideal Q₁ Q₂) = Q₁ := by
    ext a; simp [Q₂.zero_mem]
  have h2 : sndHyperideal (prodHyperideal Q₁ Q₂) = Q₂ := by
    ext b; simp [Q₁.zero_mem]
  rw [prodExpansion_apply, h1, h2]

end BinaryProduct

section PiExpansion
variable {m n : ℕ} {ι : Type*} [Nonempty ι]
  {G : ι → Type*} [∀ i, CommKrasnerMNHyperring m n (G i)]

/-- Coordinate slice `J_i` of a hyperideal `J` of a finite direct product `∀ i, G i`. -/
def coordHyperideal [DecidableEq ι] (i : ι) (J : Hyperideal m n (∀ j, G j)) :
    Hyperideal m n (G i) where
  carrier := {x | Function.update (0 : ∀ j, G j) i x ∈ J}
  zero_mem' := by
    have h0 : Function.update (0 : ∀ j, G j) i 0 = 0 := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    change Function.update (0 : ∀ j, G j) i 0 ∈ J
    rw [h0]
    exact J.zero_mem
  neg_mem' {x} hx := by
    have hneg : Function.update (0 : ∀ j, G j) i (-x) = -Function.update (0 : ∀ j, G j) i x := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji, CanonicalMAryHypergroup.neg_zero' (m := m)]
    change Function.update (0 : ∀ j, G j) i (-x) ∈ J
    rw [hneg]
    exact J.neg_mem hx
  hadd_mem' {a} ha z hz := by
    refine J.hadd_mem (a := fun k ↦ Function.update (0 : ∀ j, G j) i (a k)) ha ?_
    rw [Pi.mem_hadd]
    intro j
    by_cases hji : j = i
    · subst hji; simpa using hz
    · have h0 : (fun k : Fin m ↦ (Function.update (0 : ∀ u, G u) i (a k)) j) =
          singlePad (0 : G j) 0 := by
        funext k; simp [hji, singlePad_apply]
      rw [h0, CanonicalMAryHypergroup.hadd_zero]
      simp [hji]
  hmul_mem' {a} k₀ hk₀ := by
    have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G i)
    have hmul_upd : Function.update (0 : ∀ j, G j) i (KrasnerMNHyperring.hmul m a) =
        KrasnerMNHyperring.hmul m (fun k ↦ Function.update (0 : ∀ j, G j) i (a k)) := by
      funext j
      rw [Pi.hmul_apply]
      by_cases hji : j = i
      · subst hji; simp
      · have h0 : KrasnerMNHyperring.hmul m (fun _ : Fin n ↦ (0 : G j)) = 0 :=
          KrasnerMNHyperring.hmul_zero (m := m) _ ⟨0, by omega⟩ rfl
        simp [hji, h0]
    change Function.update (0 : ∀ j, G j) i (KrasnerMNHyperring.hmul m a) ∈ J
    rw [hmul_upd]
    exact J.hmul_mem k₀ hk₀

@[simp]
theorem mem_coordHyperideal [DecidableEq ι] {i : ι} {J : Hyperideal m n (∀ j, G j)} {x : G i} :
    x ∈ coordHyperideal i J ↔ Function.update (0 : ∀ j, G j) i x ∈ J := Iff.rfl

/-- Every hyperideal of a finite direct product `∀ i, G i` equals the product of its coordinate
slices. -/
theorem eq_piHyperideal_coordHyperideal [Finite ι] [DecidableEq ι]
    (J : Hyperideal m n (∀ j, G j)) :
    J = piHyperideal (fun i ↦ coordHyperideal i J) := by
  cases nonempty_fintype ι
  ext x
  rw [mem_piHyperideal]
  constructor
  · intro hx i
    rw [mem_coordHyperideal]
    have he : Function.update (0 : ∀ j, G j) i (x i) =
        binMul (m := m) (n := n) (Function.update (0 : ∀ j, G j) i 1) x := by
      funext j
      rw [Pi.binMul_apply]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [he]
    exact J.binMul_mem_left _ hx
  · intro hx
    have hfin : ∀ s : Finset ι,
        (fun j ↦ if j ∈ s then x j else 0) ∈ J := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        change (0 : ∀ j, G j) ∈ J
        exact J.zero_mem
      | @insert a s ha ih =>
        have hmem : (fun j ↦ if j ∈ insert a s then x j else 0) ∈
            binAdd (m := m) (Function.update (0 : ∀ j, G j) a (x a))
              (fun j ↦ if j ∈ s then x j else 0) := by
          rw [Pi.binAdd_mem]
          intro j
          by_cases hja : j = a
          · subst hja
            simp [ha]
          · by_cases hjs : j ∈ s
            · simp [hja, hjs]
            · simp [hja, hjs]
        exact J.binAdd_mem (hx a) ih hmem
    simpa using hfin Finset.univ

/-- Coordinatewise product hyperideal expansion on `∀ i, G i`. -/
def piExpansion [Finite ι] [DecidableEq ι] (δ : ∀ i, HyperidealExpansion m n (G i)) :
    HyperidealExpansion m n (∀ i, G i) where
  toFun J := piHyperideal (fun i ↦ δ i (coordHyperideal i J))
  le_apply' J := by
    conv_lhs => rw [eq_piHyperideal_coordHyperideal J]
    intro x hx
    rw [mem_piHyperideal] at hx ⊢
    exact fun i ↦ (δ i).le_apply _ (hx i)
  mono' J₁ J₂ h x hx := by
    rw [mem_piHyperideal] at hx ⊢
    exact fun i ↦ (δ i).mono (fun _ hy ↦ h hy) (hx i)

theorem piExpansion_apply [Finite ι] [DecidableEq ι] (δ : ∀ i, HyperidealExpansion m n (G i))
    (J : Hyperideal m n (∀ i, G i)) :
    piExpansion δ J = piHyperideal (fun i ↦ δ i (coordHyperideal i J)) := rfl

@[simp]
theorem piExpansion_piHyperideal [Finite ι] [DecidableEq ι]
    (δ : ∀ i, HyperidealExpansion m n (G i)) (Q : ∀ i, Hyperideal m n (G i)) :
    piExpansion δ (piHyperideal Q) = piHyperideal (fun i ↦ δ i (Q i)) := by
  rw [piExpansion_apply]
  have hc : ∀ i, coordHyperideal i (piHyperideal Q) = Q i := by
    intro i
    ext x
    rw [mem_coordHyperideal, mem_piHyperideal]
    constructor
    · intro h; simpa using h i
    · intro hx j
      by_cases hji : j = i
      · subst hji; simpa using hx
      · simp [hji, (Q j).zero_mem]
  simp [hc]

end PiExpansion

section Subhyperrings

/-- A commutative Krasner $(m, n)$-subhyperring `G'` of `G` possessing a scalar multiplicative
identity inside `G'`. -/
structure Subhyperring (m n : ℕ) (G : Type*) [CommKrasnerMNHyperring m n G] where
  /-- Underlying subset of `G`. -/
  carrier : Set G
  /-- Closure under `0`. -/
  zero_mem' : (0 : G) ∈ carrier
  /-- Closure under additive negation. -/
  neg_mem' : ∀ {a : G}, a ∈ carrier → -a ∈ carrier
  /-- Closure under $m$-ary hyperaddition. -/
  hadd_subset' : ∀ {x : Fin m → G},
    (∀ i, x i ∈ carrier) → CanonicalMAryHypergroup.hadd x ⊆ carrier
  /-- Closure under $n$-ary multiplication. -/
  hmul_mem' : ∀ {a : Fin n → G},
    (∀ i, a i ∈ carrier) → KrasnerMNHyperring.hmul m a ∈ carrier
  /-- Existence of a scalar multiplicative identity inside `carrier`. -/
  exists_one' : ∃ e ∈ carrier, ∀ a ∈ carrier,
    KrasnerMNHyperring.hmul m (singlePad (m := n) e a) = a

variable {m n : ℕ} {G : Type*} [CommKrasnerMNHyperring m n G]

namespace Subhyperring

instance instSetLike : SetLike (Subhyperring m n G) G where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr

@[simp]
theorem mem_carrier {S : Subhyperring m n G} {x : G} : x ∈ S.carrier ↔ x ∈ S := Iff.rfl

/-- Extensionality for subhyperrings. -/
@[ext]
theorem ext {S₁ S₂ : Subhyperring m n G} (h : ∀ x : G, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- Chosen scalar multiplicative identity inside a subhyperring `S`. -/
noncomputable def oneElem (S : Subhyperring m n G) : ↥S :=
  ⟨Classical.choose S.exists_one', (Classical.choose_spec S.exists_one').1⟩

theorem hmul_oneElem (S : Subhyperring m n G) (a : ↥S) :
    KrasnerMNHyperring.hmul m (singlePad (m := n) (S.oneElem : G) (a : G)) = (a : G) :=
  (Classical.choose_spec S.exists_one').2 a.1 a.2

/-- Induced commutative Krasner $(m, n)$-hyperring structure on the subtype `↥S` of a
subhyperring `S`. -/
noncomputable scoped instance instCommKrasnerMNHyperring (S : Subhyperring m n G) :
    CommKrasnerMNHyperring m n ↥S where
  zero := ⟨0, S.zero_mem'⟩
  neg a := ⟨-a.1, S.neg_mem' a.2⟩
  one := S.oneElem
  two_le := CanonicalMAryHypergroup.two_le (m := m) (H := G)
  hadd x := {z : ↥S | z.1 ∈ CanonicalMAryHypergroup.hadd (fun i ↦ (x i).1)}
  hadd_nonempty x := by
    rcases CanonicalMAryHypergroup.hadd_nonempty (fun i ↦ (x i).1) with ⟨z, hz⟩
    exact ⟨⟨z, S.hadd_subset' (fun i ↦ (x i).2) hz⟩, hz⟩
  hadd_comm x σ := by
    ext z
    change z.1 ∈ CanonicalMAryHypergroup.hadd (fun i ↦ (x (σ i)).1) ↔
      z.1 ∈ CanonicalMAryHypergroup.hadd (fun i ↦ (x i).1)
    rw [show (fun i ↦ (x (σ i)).1) = (fun i ↦ (x i).1) ∘ σ from rfl,
      CanonicalMAryHypergroup.hadd_comm]
  hadd_assoc x i j := by
    have hslice : ∀ (s : Fin m) (z : ↥S),
        z ∈ sliceApply (fun y : Fin m → ↥S ↦
          {w : ↥S | w.1 ∈ CanonicalMAryHypergroup.hadd (fun k ↦ (y k).1)}) x s ↔
        z.1 ∈ sliceApply CanonicalMAryHypergroup.hadd (fun k ↦ (x k).1) s := by
      intro s z
      rw [mem_sliceApply, mem_sliceApply]
      constructor
      · rintro ⟨y, hy, hz⟩
        refine ⟨y.1, hy, ?_⟩
        change z.1 ∈ CanonicalMAryHypergroup.hadd _ at hz ⊢
        convert hz using 2
        funext k; dsimp only; split_ifs <;> rfl
      · rintro ⟨y, hy, hz⟩
        have hyS : y ∈ S := S.hadd_subset' (fun r ↦ (x ⟨s.1 + r.1, by omega⟩).2) hy
        refine ⟨⟨y, hyS⟩, hy, ?_⟩
        change z.1 ∈ CanonicalMAryHypergroup.hadd _
        convert hz using 2
        funext k; dsimp only; split_ifs <;> rfl
    ext z
    rw [hslice i, hslice j, CanonicalMAryHypergroup.hadd_assoc (fun k ↦ (x k).1) i j]
  hadd_zero a := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.ext_iff]
    change z.1 ∈ CanonicalMAryHypergroup.hadd
      (fun i ↦ (singlePad (m := m) ⟨0, S.zero_mem'⟩ a i).1) ↔ z.1 = a.1
    have hp : (fun k : Fin m ↦ (singlePad (m := m) (⟨0, S.zero_mem'⟩ : ↥S) a k).1) =
        singlePad (m := m) (0 : G) a.1 := by
      funext k; simp only [singlePad_apply]; split_ifs <;> rfl
    rw [hp, CanonicalMAryHypergroup.hadd_zero, Set.mem_singleton_iff]
  zero_mem_hadd_neg a := by
    have hp : (fun k : Fin m ↦
        (pairPad (m := m) (⟨0, S.zero_mem'⟩ : ↥S) a ⟨-a.1, S.neg_mem' a.2⟩ k).1) =
        pairPad (m := m) (0 : G) a.1 (-a.1) := by
      funext k; simp only [pairPad_apply]; split_ifs <;> rfl
    change (0 : G) ∈ CanonicalMAryHypergroup.hadd
      (fun k ↦ (pairPad (m := m) (⟨0, S.zero_mem'⟩ : ↥S) a ⟨-a.1, S.neg_mem' a.2⟩ k).1)
    rw [hp]
    exact CanonicalMAryHypergroup.zero_mem_hadd_neg a.1
  neg_unique a b h := by
    have hp : (fun k : Fin m ↦ (pairPad (m := m) (⟨0, S.zero_mem'⟩ : ↥S) a b k).1) =
        pairPad (m := m) (0 : G) a.1 b.1 := by
      funext k; simp only [pairPad_apply]; split_ifs <;> rfl
    change (0 : G) ∈ CanonicalMAryHypergroup.hadd
      (fun k ↦ (pairPad (m := m) (⟨0, S.zero_mem'⟩ : ↥S) a b k).1) at h
    rw [hp] at h
    exact Subtype.ext (CanonicalMAryHypergroup.neg_unique a.1 b.1 h)
  hadd_rev a x i h := by
    change a.1 ∈ CanonicalMAryHypergroup.hadd (fun k ↦ (x k).1) at h
    have hrev := CanonicalMAryHypergroup.hadd_rev a.1 (fun k ↦ (x k).1) i h
    change (x i).1 ∈ CanonicalMAryHypergroup.hadd _
    convert hrev using 2
    funext k; by_cases hki : k = i <;> simp [hki]
  two_le_mul := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G)
  hmul a := ⟨KrasnerMNHyperring.hmul m (fun k ↦ (a k).1), S.hmul_mem' (fun k ↦ (a k).2)⟩
  hmul_assoc x i j := by
    have hslice : ∀ s : Fin n,
        (mulSliceApply (fun a : Fin n → ↥S ↦
          (⟨KrasnerMNHyperring.hmul m (fun k ↦ (a k).1),
            S.hmul_mem' (fun k ↦ (a k).2)⟩ : ↥S)) x s).1 =
        mulSliceApply (KrasnerMNHyperring.hmul m) (fun k ↦ (x k).1) s := fun s ↦ by
      rw [mulSliceApply_def, mulSliceApply_def]
      change KrasnerMNHyperring.hmul m _ = KrasnerMNHyperring.hmul m _
      congr 1; funext k
      dsimp only; split_ifs <;> rfl
    exact Subtype.ext
      (by rw [hslice i, hslice j, KrasnerMNHyperring.hmul_assoc (m := m) (fun k ↦ (x k).1) i j])
  hmul_hadd a i x := by
    have hu : ∀ u : ↥S,
        (fun k : Fin n ↦ (Function.update a i u k).1) =
          Function.update (fun k ↦ (a k).1) i u.1 := fun u ↦ by
      funext k; by_cases hki : k = i <;> simp [hki]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hd := KrasnerMNHyperring.hmul_hadd (m := m) (fun k ↦ (a k).1) i (fun j ↦ (x j).1)
      have hm : KrasnerMNHyperring.hmul m (Function.update (fun k ↦ (a k).1) i y.1) ∈
          CanonicalMAryHypergroup.hadd (fun j ↦
            KrasnerMNHyperring.hmul m (Function.update (fun k ↦ (a k).1) i (x j).1)) := by
        rw [← hd]; exact ⟨y.1, hy, rfl⟩
      change KrasnerMNHyperring.hmul m (fun k ↦ (Function.update a i y k).1) ∈
        CanonicalMAryHypergroup.hadd _
      simpa only [hu] using hm
    · intro hz
      change z.1 ∈ CanonicalMAryHypergroup.hadd _ at hz
      have hd := KrasnerMNHyperring.hmul_hadd (m := m) (fun k ↦ (a k).1) i (fun j ↦ (x j).1)
      simp only [hu] at hz
      rw [← hd] at hz
      rcases hz with ⟨y, hy, hzy⟩
      have hyS : y ∈ S := S.hadd_subset' (fun j ↦ (x j).2) hy
      refine ⟨⟨y, hyS⟩, hy, Subtype.ext ?_⟩
      change KrasnerMNHyperring.hmul m (fun k ↦ (Function.update a i ⟨y, hyS⟩ k).1) = z.1
      simpa only [hu] using hzy
  hmul_zero a i h0 := Subtype.ext
    (KrasnerMNHyperring.hmul_zero (m := m) (fun k ↦ (a k).1) i (congrArg Subtype.val h0))
  hmul_comm a σ := Subtype.ext
    (CommKrasnerMNHyperring.hmul_comm (m := m) (fun k ↦ (a k).1) σ)
  hmul_one a := by
    have hp : (fun k : Fin n ↦ (singlePad (m := n) S.oneElem a k).1) =
        singlePad (m := n) (S.oneElem : G) a.1 := by
      funext k; simp only [singlePad_apply]; split_ifs <;> rfl
    refine Subtype.ext ?_
    change KrasnerMNHyperring.hmul m (fun k : Fin n ↦ (singlePad (m := n) S.oneElem a k).1) = a.1
    rw [hp]
    exact hmul_oneElem S a

@[scoped simp]
theorem coe_zero (S : Subhyperring m n G) : ((0 : ↥S) : G) = 0 := rfl

@[scoped simp]
theorem coe_neg (S : Subhyperring m n G) (x : ↥S) : ((-x : ↥S) : G) = -x.1 := rfl

@[scoped simp]
theorem coe_hmul (S : Subhyperring m n G) (a : Fin n → ↥S) :
    ((KrasnerMNHyperring.hmul m a : ↥S) : G) =
      KrasnerMNHyperring.hmul m (fun k ↦ (a k : G)) := rfl

@[scoped simp]
theorem coe_gIter (S : Subhyperring m n G) (k : ℕ) (a : Fin (k * (n - 1) + 1) → ↥S) :
    ((gIter (m := m) (n := n) k a : ↥S) : G) =
      gIter (m := m) (n := n) k (fun i ↦ (a i : G)) := by
  induction k with
  | zero => simp [gIter_zero]
  | succ k ih =>
    rw [gIter_succ, gIter_succ, coe_hmul]
    congr 1
    funext j
    by_cases hj : j.1 = 0
    · simp [hj, ih]
    · simp [hj]

/-- Intersection `Q ∩ S` viewed as a hyperideal of the subhyperring `↥S`. -/
noncomputable def restrict (S : Subhyperring m n G) (Q : Hyperideal m n G) :
    Hyperideal m n ↥S where
  carrier := {x : ↥S | (x : G) ∈ Q}
  zero_mem' := Q.zero_mem
  neg_mem' hx := Q.neg_mem hx
  hadd_mem' hx _ hz := Q.hadd_mem hx hz
  hmul_mem' i hi := Q.hmul_mem i hi

@[simp]
theorem mem_restrict {S : Subhyperring m n G} {Q : Hyperideal m n G} {x : ↥S} :
    x ∈ S.restrict Q ↔ (x : G) ∈ Q := Iff.rfl

/-- If `S` is not contained in `Q`, then the restricted hyperideal `S.restrict Q` is proper. -/
theorem restrict_ne_top_of_not_subset {S : Subhyperring m n G} {Q : Hyperideal m n G}
    (hSQ : ¬ ((S : Set G) ⊆ (Q : Set G))) : S.restrict Q ≠ ⊤ := by
  intro htop
  apply hSQ
  intro x hxS
  have hmem : (⟨x, hxS⟩ : ↥S) ∈ S.restrict Q := by simp [htop]
  exact hmem

/-- The ambient hyperring `G` itself as the top subhyperring of `G`. -/
def top : Subhyperring m n G where
  carrier := Set.univ
  zero_mem' := trivial
  neg_mem' _ := trivial
  hadd_subset' _ _ _ := trivial
  hmul_mem' _ := trivial
  exists_one' := ⟨1, trivial, fun a _ ↦ CommKrasnerMNHyperring.hmul_one a⟩

end Subhyperring

end Subhyperrings

/-- The first-factor embedding `G₁ × {0}` as a subhyperring of `G₁ × G₂` with scalar identity
`(1, 0)`. -/
def Subhyperring.fstProd {m n : ℕ} {G₁ G₂ : Type*}
    [CommKrasnerMNHyperring m n G₁] [CommKrasnerMNHyperring m n G₂] :
    Subhyperring m n (G₁ × G₂) where
  carrier := {p | p.2 = 0}
  zero_mem' := rfl
  neg_mem' {p} hp := by
    change -p.2 = 0
    rw [hp, CanonicalMAryHypergroup.neg_zero' (m := m)]
  hadd_subset' {x} hx z hz := by
    have h0 : (fun k : Fin m ↦ (x k).2) = singlePad (m := m) (0 : G₂) 0 := by
      funext k
      have hxk : (x k).2 = 0 := hx k
      simp [hxk, singlePad_apply]
    have hz2 : z.2 ∈ CanonicalMAryHypergroup.hadd (fun k ↦ (x k).2) := hz.2
    rw [h0, CanonicalMAryHypergroup.hadd_zero] at hz2
    exact hz2
  hmul_mem' {a} ha := by
    have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G₂)
    change KrasnerMNHyperring.hmul m (fun k ↦ (a k).2) = 0
    exact KrasnerMNHyperring.hmul_zero (m := m) _ ⟨0, by omega⟩ (ha _)
  exists_one' := ⟨(1, 0), rfl, fun a ha ↦ by
    have hn := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := G₂)
    have ha2 : a.2 = 0 := ha
    refine Prod.ext ?_ ?_
    · have hp1 : (fun k : Fin n ↦ (singlePad (m := n) ((1 : G₁), (0 : G₂)) a k).1) =
          singlePad (m := n) (1 : G₁) a.1 := by
        funext k; simp only [singlePad_apply]; split_ifs <;> rfl
      rw [prod_hmul_fst, hp1, CommKrasnerMNHyperring.hmul_one]
    · rw [prod_hmul_snd]
      have h0 : (singlePad (m := n) ((1 : G₁), (0 : G₂)) a ⟨0, by omega⟩).2 = 0 := by
        simpa [singlePad_apply] using ha2
      exact (KrasnerMNHyperring.hmul_zero (m := m) _ ⟨0, by omega⟩ h0).trans ha2.symm⟩

end Papers.arxiv_2304_13526
