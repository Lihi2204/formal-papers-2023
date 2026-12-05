module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xusheng Zhang, Werner Krauth, "Diameters of
   symmetric and lifted simple exclusion models", arXiv:2311.17346 (v1),
   https://arxiv.org/abs/2311.17346, DOI: https://doi.org/10.1007/s10955-024-03312-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Finset.Sort

/-!
# Symmetric Simple Exclusion, TASEP, and Lifted TASEP Models

Formalization of the configuration spaces, transition rules, Markov kernels, and transition
graphs/digraphs for the Symmetric Simple Exclusion Process (SSEP, hard-wall and periodic), the
Totally Asymmetric Simple Exclusion Process (TASEP), and the lifted TASEP with pullback parameter
`α`.

## Main declarations

- `Papers.«arxiv-2311.17346».SsepConfig`: `N`-particle exclusion configurations on `L` sites.
- `Papers.«arxiv-2311.17346».ssepHardWallGraph`, `Papers.«arxiv-2311.17346».ssepPeriodicGraph`:
  hard-wall and periodic SSEP transition graphs.
- `Papers.«arxiv-2311.17346».tasepDigraph`: periodic TASEP transition digraph.
- `Papers.«arxiv-2311.17346».LiftedTasepConfig`, `Papers.«arxiv-2311.17346».forwardStep`,
  `Papers.«arxiv-2311.17346».pullbackStep`, `Papers.«arxiv-2311.17346».liftedTasepDigraph`,
  `Papers.«arxiv-2311.17346».liftedTasepMatrix`,
  `Papers.«arxiv-2311.17346».liftedTasepKernel`: lifted TASEP configurations, forward and
  pullback bijections, support digraph, double stochasticity, stationary uniform law,
  `α`-independence for `0 < α < 1`, and non-irreducibility at `α = 0`.
- `Papers.«arxiv-2311.17346».digraph_diam_le_of_surjective`: general lifted-chain diameter bound.

## Source correspondence

- `LTASEPDiameterArxiv.tex`:
  - Section 1 (`\label{sec:ExclusionModels}`), `\label{equ:SSEPDefinition}`,
    `\label{equ:TASEPDefinition}`, `\label{equ:LTASEPDefNoBlock}`, `\label{equ:LTASEPDefBlock}`,
    height representation, and double stochasticity of lifted TASEP.
  - Section 2 (`\label{sec:Diameter}`), `\label{equ:DiameterDefinition}`, lifted-chain diameter
    inequality, and `α`-independence / `α = 0` non-irreducibility.
-/

@[expose] public section

open Finset Function MeasureTheory ProbabilityTheory Relation
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2311_17346

/-! ### 1. SSEP configurations, height representation, and transition graphs -/

/-- A configuration of `N` indistinguishable hard-sphere particles on `L` lattice sites
`0, ..., L - 1`, represented as an `N`-element subset of `Fin L`. -/
@[ext]
structure SsepConfig (N L : ℕ) where
  /-- The occupied lattice sites. -/
  sites : Finset (Fin L)
  /-- The number of occupied sites equals `N`. -/
  card_eq : sites.card = N

instance (N L : ℕ) : DecidableEq (SsepConfig N L) :=
  fun x y ↦ decidable_of_iff (x.sites = y.sites) (SsepConfig.ext_iff).symm

instance (N L : ℕ) : Fintype (SsepConfig N L) :=
  Fintype.ofEquiv {s : Finset (Fin L) // s.card = N}
    { toFun := fun s ↦ ⟨s.1, s.2⟩
      invFun := fun x ↦ ⟨x.sites, x.card_eq⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Cardinality of the SSEP configuration space is `Nat.choose L N`. -/
theorem card_ssepConfig (N L : ℕ) : Fintype.card (SsepConfig N L) = Nat.choose L N := by
  have h1 : Fintype.card (SsepConfig N L) = Fintype.card {s : Finset (Fin L) // s.card = N} :=
    Fintype.card_congr
      { toFun := fun x ↦ ⟨x.sites, x.card_eq⟩
        invFun := fun s ↦ ⟨s.1, s.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h1, Fintype.card_subtype]
  have h2 : Finset.univ.filter (fun s : Finset (Fin L) ↦ s.card = N) =
      (Finset.univ : Finset (Fin L)).powersetCard N := by
    ext s
    simp
  rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Any SSEP configuration has `N ≤ L`. -/
theorem SsepConfig.card_le {N L : ℕ} (x : SsepConfig N L) : N ≤ L := by
  simpa [x.card_eq] using Finset.card_le_univ x.sites

/-- The unique sorted enumeration `x₀ < x₁ < ... < x_{N-1}` of particle positions in `x`. -/
def SsepConfig.pos {N L : ℕ} (x : SsepConfig N L) : Fin N ↪o Fin L :=
  x.sites.orderEmbOfFin x.card_eq

@[simp]
theorem SsepConfig.pos_mem {N L : ℕ} (x : SsepConfig N L) (i : Fin N) :
    x.pos i ∈ x.sites :=
  Finset.orderEmbOfFin_mem x.sites x.card_eq i

@[simp]
theorem SsepConfig.range_pos {N L : ℕ} (x : SsepConfig N L) :
    Set.range x.pos = (x.sites : Set (Fin L)) :=
  Finset.range_orderEmbOfFin x.sites x.card_eq

theorem SsepConfig.strictMono_pos {N L : ℕ} (x : SsepConfig N L) : StrictMono x.pos :=
  x.pos.strictMono

theorem SsepConfig.le_val_pos {N L : ℕ} (x : SsepConfig N L) (i : Fin N) :
    i.val ≤ (x.pos i).val := by
  have h : ∀ k : ℕ, (hk : k < N) → k ≤ (x.pos ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < N := Nat.lt_of_succ_lt hk
      exact Nat.succ_le_of_lt
        ((ih hk').trans_lt (x.pos.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))
  exact h i.val i.isLt

theorem SsepConfig.val_pos_le {N L : ℕ} (x : SsepConfig N L) (i : Fin N) :
    (x.pos i).val + (N - 1 - i.val) ≤ L - 1 := by
  have hiLt : i.val < N := i.isLt
  have hmono : ∀ a b : Fin N, a ≤ b → (x.pos a).val + (b.val - a.val) ≤ (x.pos b).val := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a b with
    | zero => simp_all
    | succ d ih =>
      have h1 : a.val + d < N := by omega
      let b' : Fin N := ⟨a.val + d, h1⟩
      have hab' : a ≤ b' := Fin.mk_le_mk.mpr (by omega)
      have hb'b : b' < b := Fin.mk_lt_mk.mpr (by omega)
      have hstep := x.pos.strictMono hb'b
      have hih := ih a b' hab' rfl
      dsimp [b'] at hih hstep
      omega
  have hiN : i ≤ ⟨N - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  have h1 := hmono i ⟨N - 1, by omega⟩ hiN
  have hlast : (x.pos ⟨N - 1, by omega⟩).val ≤ L - 1 := by omega
  dsimp at h1
  omega

/-- Equivalence between `SsepConfig N L` and strictly increasing `N`-tuples in `Fin L`. -/
def ssepConfigEquivStrictMono (N L : ℕ) :
    SsepConfig N L ≃ {f : Fin N → Fin L // StrictMono f} where
  toFun x := ⟨x.pos, x.strictMono_pos⟩
  invFun f :=
    ⟨Finset.univ.image f.1, by
      rw [Finset.card_image_of_injective _ f.2.injective, Finset.card_fin]⟩
  left_inv x := by
    ext s
    simp [SsepConfig.pos]
  right_inv f := by
    ext i
    have himg : (Finset.univ.image f.1).card = N := by
      rw [Finset.card_image_of_injective _ f.2.injective, Finset.card_fin]
    have hfun : (⟨Finset.univ.image f.1, himg⟩ : SsepConfig N L).pos =
        OrderEmbedding.ofStrictMono f.1 f.2 := by
      symm
      apply Finset.orderEmbOfFin_unique' himg
      intro j
      simp
    exact Fin.ext_iff.mp (congrFun (congrArg DFunLike.coe hfun) i)

/-- Particle-hole complement bijection between `SsepConfig N L` and `SsepConfig (L - N) L`. -/
def ssepComplEquiv (N L : ℕ) (hNL : N ≤ L) :
    SsepConfig N L ≃ SsepConfig (L - N) L where
  toFun x :=
    ⟨Finset.univ \ x.sites, by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, x.card_eq]⟩
  invFun y :=
    ⟨Finset.univ \ y.sites, by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, y.card_eq,
        Nat.sub_sub_self hNL]⟩
  left_inv x := by
    ext s
    simp
  right_inv y := by
    ext s
    simp

/-- Canonical configuration with all `N` particles packed on the left `{0, ..., N - 1}`. -/
def ssepLeftPacked (N L : ℕ) (hNL : N ≤ L) : SsepConfig N L where
  sites := (Finset.range N).attach.image
    (fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp i.2) hNL⟩)
  card_eq := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (Fin.mk.inj hab)

@[simp]
theorem mem_ssepLeftPacked_iff {N L : ℕ} (hNL : N ≤ L) (s : Fin L) :
    s ∈ (ssepLeftPacked N L hNL).sites ↔ s.val < N := by
  simp only [ssepLeftPacked, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, Fin.ext_iff]
  exact ⟨fun ⟨a, ha, hsa⟩ ↦ hsa ▸ ha, fun hs ↦ ⟨s.val, hs, rfl⟩⟩

/-- Canonical configuration with all `N` particles packed on the right `{L - N, ..., L - 1}`. -/
def ssepRightPacked (N L : ℕ) (hNL : N ≤ L) : SsepConfig N L where
  sites := (Finset.range N).attach.image
    (fun i ↦ ⟨L - N + i.1, by have := Finset.mem_range.mp i.2; omega⟩)
  card_eq := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (by have := Fin.mk.inj hab; omega)

@[simp]
theorem mem_ssepRightPacked_iff {N L : ℕ} (hNL : N ≤ L) (s : Fin L) :
    s ∈ (ssepRightPacked N L hNL).sites ↔ L - N ≤ s.val := by
  simp only [ssepRightPacked, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_range, Fin.ext_iff]
  constructor
  · rintro ⟨a, _, hsa⟩
    omega
  · intro hs
    exact ⟨s.val - (L - N), by have := s.isLt; omega, by omega⟩

/-- Height representation `H(k)` of an SSEP configuration `x`, counting particles in
`{0, ..., k - 1}`. -/
def heightRep {N L : ℕ} (x : SsepConfig N L) (k : Fin (L + 1)) : ℕ :=
  (x.sites.filter (fun s : Fin L ↦ s.val < k.val)).card

@[simp]
theorem heightRep_zero {N L : ℕ} (x : SsepConfig N L) : heightRep x 0 = 0 := by
  simp [heightRep]

@[simp]
theorem heightRep_last {N L : ℕ} (x : SsepConfig N L) :
    heightRep x ⟨L, Nat.lt_succ_self L⟩ = N := by
  have h : x.sites.filter (fun s : Fin L ↦ s.val < L) = x.sites := by
    ext s
    simp
  rw [heightRep, h, x.card_eq]

theorem heightRep_succ {N L : ℕ} (x : SsepConfig N L) (k : Fin L) :
    heightRep x ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩ =
      heightRep x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ + if k ∈ x.sites then 1 else 0 := by
  classical
  simp only [heightRep]
  by_cases hk : k ∈ x.sites
  · have hins : insert k (x.sites.filter (fun s : Fin L ↦ s.val < k.val)) =
        x.sites.filter (fun s : Fin L ↦ s.val < k.val + 1) := by
      ext s
      simp only [Finset.mem_insert, Finset.mem_filter, Fin.ext_iff]
      constructor
      · rintro (h | ⟨hs, hlt⟩)
        · exact ⟨Fin.ext h ▸ hk, h ▸ Nat.lt_succ_self _⟩
        · exact ⟨hs, Nat.lt_succ_of_lt hlt⟩
      · rintro ⟨hs, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
        · exact Or.inr ⟨hs, hlt'⟩
        · exact Or.inl heq'
    rw [← hins, Finset.card_insert_of_notMem]
    · simp [hk]
    · simp
  · have heq : x.sites.filter (fun s : Fin L ↦ s.val < k.val) =
        x.sites.filter (fun s : Fin L ↦ s.val < k.val + 1) := by
      ext s
      simp only [Finset.mem_filter]
      constructor
      · exact fun h ↦ ⟨h.1, Nat.lt_succ_of_lt h.2⟩
      · rintro ⟨hs, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq'
        · exact ⟨hs, hlt'⟩
        · exact False.elim (hk (Fin.ext heq' ▸ hs))
    rw [← heq]
    simp [hk]

/-- Single-particle hop relation on `Fin L` along an arbitrary site adjacency relation `step`. -/
def hopAdj {N L : ℕ} (step : Fin L → Fin L → Prop) (x y : SsepConfig N L) : Prop :=
  ∃ u v : Fin L, step u v ∧ u ∈ x.sites ∧ v ∉ x.sites ∧ y.sites = insert v (x.sites.erase u)

lemma hopAdj_irrefl {N L : ℕ} {step : Fin L → Fin L → Prop} (x : SsepConfig N L) :
    ¬ hopAdj step x x := by
  rintro ⟨u, v, _, _, hv, heq⟩
  have hmem : v ∈ insert v (x.sites.erase u) := Finset.mem_insert_self v _
  rw [← heq] at hmem
  exact hv hmem

lemma hopAdj_symm {N L : ℕ} {step : Fin L → Fin L → Prop} (hsymm : Std.Symm step) :
    Std.Symm (hopAdj (N := N) (L := L) step) where
  symm := by
    rintro x y ⟨u, v, huv, hu, hv, hy⟩
    have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
    refine ⟨v, u, hsymm.symm u v huv, ?_, ?_, ?_⟩
    · rw [hy]
      exact Finset.mem_insert_self v _
    · rw [hy, Finset.mem_insert]
      push Not
      exact ⟨hne, fun h ↦ (Finset.mem_erase.mp h).1 rfl⟩
    · ext s
      rw [hy]
      by_cases hsu : s = u
      · subst hsu
        simp [hu, hne]
      · by_cases hsv : s = v
        · subst hsv
          simp [hv, hne.symm]
        · simp [hsu, hsv]

/-- Hard-wall site adjacency on `Fin L`: consecutive sites `u` and `v` with `|u - v| = 1`. -/
def hardWallSiteAdj (L : ℕ) (u v : Fin L) : Prop :=
  u.val + 1 = v.val ∨ v.val + 1 = u.val

/-- Periodic site adjacency on `Fin L`: sites consecutive modulo `L`. -/
def periodicSiteAdj (L : ℕ) (u v : Fin L) : Prop :=
  v.val = (u.val + 1) % L ∨ u.val = (v.val + 1) % L

lemma hardWallSiteAdj_symm (L : ℕ) : Std.Symm (hardWallSiteAdj L) :=
  ⟨fun _ _ h ↦ h.symm⟩

lemma periodicSiteAdj_symm (L : ℕ) : Std.Symm (periodicSiteAdj L) :=
  ⟨fun _ _ h ↦ h.symm⟩

lemma hardWallSiteAdj_le_periodicSiteAdj (L : ℕ) {u v : Fin L}
    (h : hardWallSiteAdj L u v) : periodicSiteAdj L u v := by
  rcases h with h | h
  · exact Or.inl (by rw [h, Nat.mod_eq_of_lt v.isLt])
  · exact Or.inr (by rw [h, Nat.mod_eq_of_lt u.isLt])

/-- Hard-wall SSEP transition graph on `SsepConfig N L`. -/
def ssepHardWallGraph (N L : ℕ) : SimpleGraph (SsepConfig N L) where
  Adj := hopAdj (hardWallSiteAdj L)
  symm := hopAdj_symm (hardWallSiteAdj_symm L)
  loopless := ⟨hopAdj_irrefl⟩

/-- Periodic SSEP transition graph on `SsepConfig N L`. -/
def ssepPeriodicGraph (N L : ℕ) : SimpleGraph (SsepConfig N L) where
  Adj := hopAdj (periodicSiteAdj L)
  symm := hopAdj_symm (periodicSiteAdj_symm L)
  loopless := ⟨hopAdj_irrefl⟩

/-- Adjacency characterization of `ssepHardWallGraph N L`. -/
theorem ssepHardWallGraph_adj (N L : ℕ) (x y : SsepConfig N L) :
    (ssepHardWallGraph N L).Adj x y ↔
      ∃ u v : Fin L, (u.val + 1 = v.val ∨ v.val + 1 = u.val) ∧
        u ∈ x.sites ∧ v ∉ x.sites ∧ y.sites = insert v (x.sites.erase u) :=
  Iff.rfl

/-- Adjacency characterization of `ssepPeriodicGraph N L`. -/
theorem ssepPeriodicGraph_adj (N L : ℕ) (x y : SsepConfig N L) :
    (ssepPeriodicGraph N L).Adj x y ↔
      ∃ u v : Fin L, (v.val = (u.val + 1) % L ∨ u.val = (v.val + 1) % L) ∧
        u ∈ x.sites ∧ v ∉ x.sites ∧ y.sites = insert v (x.sites.erase u) :=
  Iff.rfl

theorem ssepHardWallGraph_le_ssepPeriodicGraph (N L : ℕ) :
    ssepHardWallGraph N L ≤ ssepPeriodicGraph N L := by
  rintro x y ⟨u, v, huv, hu, hv, hy⟩
  exact ⟨u, v, hardWallSiteAdj_le_periodicSiteAdj L huv, hu, hv, hy⟩

private lemma mem_sdiff_insert_erase {α : Type*} [Fintype α] [DecidableEq α]
    (S T : Finset α) {u v : α} (hu : u ∉ S) (hv : v ∈ S)
    (h : Finset.univ \ T = insert v ((Finset.univ \ S).erase u)) (s : α) :
    s ∈ T ↔ s ∈ insert u (S.erase v) := by
  have hs := eq_iff_iff.mp (congrArg (fun A : Finset α ↦ s ∈ A) h)
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_erase,
    true_and] at hs ⊢
  rcases eq_or_ne s u with rfl | hsu
  · have hys : s ∈ T := by
      by_contra hns
      rcases hs.mp hns with rfl | ⟨hne, _⟩
      · exact hu hv
      · exact hne rfl
    simp [hys]
  · rcases eq_or_ne s v with rfl | hsv
    · have hys : s ∉ T := fun hy ↦ (hs.mpr (Or.inl rfl)) hy
      simp [hys, hsu]
    · simp only [hsu, hsv, false_or, ne_eq, not_false_eq_true, true_and] at hs ⊢
      exact not_iff_not.mp hs

/-- Particle-hole complement is a graph isomorphism for periodic SSEP. -/
def ssepPeriodicComplIso (N L : ℕ) (hNL : N ≤ L) :
    ssepPeriodicGraph N L ≃g ssepPeriodicGraph (L - N) L where
  toEquiv := ssepComplEquiv N L hNL
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨u, v, huv, hu, hv, hy⟩
      simp only [ssepComplEquiv, Equiv.coe_fn_mk, Finset.mem_sdiff, Finset.mem_univ,
        true_and, not_not] at hu hv
      refine ⟨v, u, (periodicSiteAdj_symm L).symm u v huv, hv, hu, ?_⟩
      ext s
      exact mem_sdiff_insert_erase x.sites y.sites hu hv hy s
    · rintro ⟨u, v, huv, hu, hv, hy⟩
      refine ⟨v, u, (periodicSiteAdj_symm L).symm u v huv, ?_, ?_, ?_⟩
      · simp [ssepComplEquiv, hv]
      · simp [ssepComplEquiv, hu]
      · ext s
        have hy' : Finset.univ \ (Finset.univ \ y.sites) =
            insert v ((Finset.univ \ (Finset.univ \ x.sites)).erase u) := by
          simpa using hy
        exact mem_sdiff_insert_erase (Finset.univ \ x.sites) (Finset.univ \ y.sites)
          (by simp [hu]) (by simp [hv]) hy' s

/-! ### 2. TASEP and Lifted TASEP models -/

/-- Forward-only periodic site step on `Fin L`: `v = (u + 1) mod L`. -/
def tasepSiteAdj (L : ℕ) (u v : Fin L) : Prop :=
  v.val = (u.val + 1) % L

/-- Periodic TASEP transition digraph on `SsepConfig N L`. -/
def tasepDigraph (N L : ℕ) : Digraph (SsepConfig N L) where
  Adj := hopAdj (tasepSiteAdj L)

theorem tasepDigraph_le_ssepPeriodicGraph (N L : ℕ) :
    tasepDigraph N L ≤ (ssepPeriodicGraph N L).toDigraph := by
  rintro x y ⟨u, v, huv, hu, hv, hy⟩
  exact ⟨u, v, Or.inl huv, hu, hv, hy⟩

/-- Configuration of the lifted TASEP with `N` particles on `L` periodic sites:
an `N`-particle configuration together with the position `active` of the active particle. -/
@[ext]
structure LiftedTasepConfig (N L : ℕ) where
  /-- The underlying `N`-particle configuration. -/
  config : SsepConfig N L
  /-- Position of the active particle. -/
  active : Fin L
  /-- The active position is occupied by a particle. -/
  active_mem : active ∈ config.sites

instance (N L : ℕ) : DecidableEq (LiftedTasepConfig N L) :=
  fun x y ↦ decidable_of_iff (x.config = y.config ∧ x.active = y.active)
    ⟨fun ⟨h1, h2⟩ ↦ LiftedTasepConfig.ext h1 h2, fun h ↦ ⟨congrArg _ h, congrArg _ h⟩⟩

instance (N L : ℕ) : Fintype (LiftedTasepConfig N L) :=
  Fintype.ofEquiv {p : SsepConfig N L × Fin L // p.2 ∈ p.1.sites}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun c ↦ ⟨(c.config, c.active), c.active_mem⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance (N L : ℕ) : MeasurableSpace (LiftedTasepConfig N L) := ⊤

instance (N L : ℕ) : MeasurableSingletonClass (LiftedTasepConfig N L) := ⟨fun _ ↦ trivial⟩

/-- Next site clockwise on `Fin L`: `(s + 1) mod L`. -/
def nextSite {L : ℕ} (s : Fin L) : Fin L :=
  ⟨(s.val + 1) % L, Nat.mod_lt _ s.pos⟩

/-- Previous site counterclockwise on `Fin L`: `(s + L - 1) mod L`. -/
def prevSite {L : ℕ} (s : Fin L) : Fin L :=
  ⟨(s.val + L - 1) % L, Nat.mod_lt _ s.pos⟩

@[simp]
theorem prevSite_nextSite {L : ℕ} (s : Fin L) : prevSite (nextSite s) = s := by
  ext
  simp only [prevSite, nextSite]
  have hL : 0 < L := s.pos
  have hsLt : s.val < L := s.isLt
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hsLt) with hs | hs
  · have h1 : (s.val + 1) % L = s.val + 1 := Nat.mod_eq_of_lt hs
    rw [h1]
    have h2 : s.val + 1 + L - 1 = s.val + L := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hsLt]
  · have hs2 : s.val + 1 = L := hs
    have h1 : (s.val + 1) % L = 0 := by rw [hs2, Nat.mod_self]
    rw [h1]
    have h2 : 0 + L - 1 = L - 1 := by omega
    rw [h2, Nat.mod_eq_of_lt (by omega)]
    omega

@[simp]
theorem nextSite_prevSite {L : ℕ} (s : Fin L) : nextSite (prevSite s) = s := by
  ext
  simp only [nextSite, prevSite]
  have hL : 0 < L := s.pos
  have hsLt : s.val < L := s.isLt
  rcases eq_or_ne s.val 0 with hs | hs
  · have h1 : (s.val + L - 1) % L = L - 1 := by
      rw [hs, zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : L - 1 + 1 = L := by omega
    rw [h2, Nat.mod_self, hs]
  · have hspos : 0 < s.val := Nat.pos_of_ne_zero hs
    have h1 : (s.val + L - 1) % L = s.val - 1 := by
      have h2 : s.val + L - 1 = (s.val - 1) + L := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : s.val - 1 + 1 = s.val := by omega
    rw [h2, Nat.mod_eq_of_lt hsLt]

/-- Particle cyclically preceding `a` in `S` (returning `a` if `S \ {a}` is empty). -/
def prevIn {L : ℕ} (S : Finset (Fin L)) (a : Fin L) : Fin L :=
  let below := (S.erase a).filter (· < a)
  if hb : below.Nonempty then below.max' hb
  else if hr : (S.erase a).Nonempty then (S.erase a).max' hr
  else a

theorem prevIn_mem {L : ℕ} {S : Finset (Fin L)} {a : Fin L} (ha : a ∈ S) :
    prevIn S a ∈ S := by
  dsimp only [prevIn]
  split_ifs with hb hr
  · exact Finset.erase_subset _ _ (Finset.filter_subset _ _ (Finset.max'_mem _ hb))
  · exact Finset.erase_subset _ _ (Finset.max'_mem _ hr)
  · exact ha

/-- When `p` is the largest element of `S.erase b` strictly below `b`, `prevIn S b = p`. -/
theorem prevIn_eq_max'_below {L : ℕ} (S : Finset (Fin L)) (b p : Fin L)
    (hp : p ∈ S.erase b) (hpb : p < b) (hmax : ∀ s ∈ S.erase b, s < b → s ≤ p) :
    prevIn S b = p := by
  have hb : ((S.erase b).filter (· < b)).Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hpb⟩⟩
  dsimp only [prevIn]
  rw [dite_eq_left hb]
  exact le_antisymm
    (Finset.max'_le _ hb p fun s hs ↦
      hmax s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2)
    (Finset.le_max' _ p (Finset.mem_filter.mpr ⟨hp, hpb⟩))

/-- When no element of `S.erase b` is strictly below `b` and `p` is the maximum of `S.erase b`,
`prevIn S b = p`. -/
theorem prevIn_eq_max'_above {L : ℕ} (S : Finset (Fin L)) (b p : Fin L)
    (hp : p ∈ S.erase b) (hnone : ∀ s ∈ S.erase b, ¬ s < b)
    (hmax : ∀ s ∈ S.erase b, s ≤ p) :
    prevIn S b = p := by
  have hb : ¬ ((S.erase b).filter (· < b)).Nonempty :=
    fun ⟨s, hs⟩ ↦ hnone s (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
  have hr : (S.erase b).Nonempty := ⟨p, hp⟩
  dsimp only [prevIn]
  rw [dite_eq_right hb, dite_eq_left hr]
  exact le_antisymm (Finset.max'_le _ hr p fun s hs ↦ hmax s hs) (Finset.le_max' _ p hp)

/-- When `S.erase b` is nonempty, `prevIn S b` lies in `S.erase b`. -/
theorem prevIn_mem_erase {L : ℕ} {S : Finset (Fin L)} {b : Fin L}
    (hr : (S.erase b).Nonempty) :
    prevIn S b ∈ S.erase b := by
  dsimp only [prevIn]
  split_ifs with hb
  · exact Finset.filter_subset _ _ (Finset.max'_mem _ hb)
  · exact Finset.max'_mem _ hr

/-- When `S.erase b` is empty, `prevIn S b = b`. -/
theorem prevIn_of_erase_eq_empty {L : ℕ} {S : Finset (Fin L)} {b : Fin L}
    (hr : S.erase b = ∅) :
    prevIn S b = b := by
  have hb : ¬ ((S.erase b).filter (· < b)).Nonempty := by
    rw [hr]
    simp
  have hr' : ¬ (S.erase b).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hr
  dsimp only [prevIn]
  rw [dite_eq_right hb, dite_eq_right hr']

/-- Particle cyclically following `b` in `S` (returning `b` if `S \ {b}` is empty). -/
def nextIn {L : ℕ} (S : Finset (Fin L)) (b : Fin L) : Fin L :=
  let above := (S.erase b).filter (b < ·)
  if ha : above.Nonempty then above.min' ha
  else if hr : (S.erase b).Nonempty then (S.erase b).min' hr
  else b

theorem nextIn_mem {L : ℕ} {S : Finset (Fin L)} {b : Fin L} (hb : b ∈ S) :
    nextIn S b ∈ S := by
  dsimp only [nextIn]
  split_ifs with ha hr
  · exact Finset.erase_subset _ _ (Finset.filter_subset _ _ (Finset.min'_mem _ ha))
  · exact Finset.erase_subset _ _ (Finset.min'_mem _ hr)
  · exact hb

theorem nextIn_prevIn {L : ℕ} (S : Finset (Fin L)) {b : Fin L} (hb : b ∈ S) :
    nextIn S (prevIn S b) = b := by
  by_cases hr : (S.erase b).Nonempty
  · set c := prevIn S b
    have hc_er : c ∈ S.erase b := by
      dsimp only [c, prevIn]
      split_ifs with h1
      · exact Finset.filter_subset _ _ (Finset.max'_mem _ h1)
      · exact Finset.max'_mem _ hr
    have hcb : c ≠ b := (Finset.mem_erase.mp hc_er).1
    have hb_er : b ∈ S.erase c := Finset.mem_erase.mpr ⟨hcb.symm, hb⟩
    by_cases h1 : ((S.erase b).filter (· < b)).Nonempty
    · have hceq : c = ((S.erase b).filter (· < b)).max' h1 := by
        dsimp only [c, prevIn]
        exact dite_eq_left h1
      have hmem : c ∈ (S.erase b).filter (· < b) := hceq ▸ Finset.max'_mem _ h1
      have hlt : c < b := (Finset.mem_filter.mp hmem).2
      have ha : ((S.erase c).filter (c < ·)).Nonempty :=
        ⟨b, Finset.mem_filter.mpr ⟨hb_er, hlt⟩⟩
      dsimp only [nextIn]
      rw [dite_eq_left ha]
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hb_er, hlt⟩)
      · apply Finset.le_min'
        intro x hx
        rw [Finset.mem_filter, Finset.mem_erase] at hx
        by_cases hxb : x = b
        · exact hxb.ge
        · rcases lt_trichotomy x b with hlt' | heq | hgt
          · have hx1 : x ∈ (S.erase b).filter (· < b) :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxb, hx.1.2⟩, hlt'⟩
            have hle : x ≤ c := hceq ▸ Finset.le_max' _ x hx1
            exact False.elim (lt_irrefl c (hx.2.trans_le hle))
          · exact False.elim (hxb heq)
          · exact hgt.le
    · have hceq : c = (S.erase b).max' hr := by
        dsimp only [c, prevIn]
        rw [dite_eq_right h1, dite_eq_left hr]
      have hgt : b < c := by
        have hnot : ¬ c < b := fun h ↦ h1 ⟨c, Finset.mem_filter.mpr ⟨hc_er, h⟩⟩
        exact lt_of_le_of_ne (le_of_not_gt hnot) hcb.symm
      have ha : ¬ ((S.erase c).filter (c < ·)).Nonempty := by
        rintro ⟨x, hx⟩
        rw [Finset.mem_filter, Finset.mem_erase] at hx
        have hxb : x ≠ b := fun h ↦ absurd (h ▸ hx.2) (not_lt_of_gt hgt)
        have hle := Finset.le_max' _ x (Finset.mem_erase.mpr ⟨hxb, hx.1.2⟩)
        exact absurd (hx.2.trans_le (hle.trans_eq hceq.symm)) (lt_irrefl c)
      have hr' : (S.erase c).Nonempty := ⟨b, hb_er⟩
      dsimp only [nextIn]
      rw [dite_eq_right ha, dite_eq_left hr']
      apply le_antisymm
      · exact Finset.min'_le _ _ hb_er
      · apply Finset.le_min'
        intro x hx
        rw [Finset.mem_erase] at hx
        by_contra! hxb
        exact h1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxb.ne, hx.2⟩, hxb⟩⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hr
    have hsub : S ⊆ {b} := fun x hx ↦ by
      by_contra hxb
      have hxb' : x ≠ b := by simpa using hxb
      have hmem : x ∈ S.erase b := Finset.mem_erase.mpr ⟨hxb', hx⟩
      rw [hr] at hmem
      exact Finset.notMem_empty _ hmem
    have hS : S = {b} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hb)
    subst hS
    simp [prevIn, nextIn]

theorem prevIn_nextIn {L : ℕ} (S : Finset (Fin L)) {a : Fin L} (ha : a ∈ S) :
    prevIn S (nextIn S a) = a := by
  by_cases hr : (S.erase a).Nonempty
  · set b := nextIn S a
    have hb_er : b ∈ S.erase a := by
      dsimp only [b, nextIn]
      split_ifs with h1
      · exact Finset.filter_subset _ _ (Finset.min'_mem _ h1)
      · exact Finset.min'_mem _ hr
    have hba : b ≠ a := (Finset.mem_erase.mp hb_er).1
    have ha_er : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hba.symm, ha⟩
    by_cases h1 : ((S.erase a).filter (a < ·)).Nonempty
    · have hbeq : b = ((S.erase a).filter (a < ·)).min' h1 := by
        dsimp only [b, nextIn]
        exact dite_eq_left h1
      have hmem : b ∈ (S.erase a).filter (a < ·) := hbeq ▸ Finset.min'_mem _ h1
      have hlt : a < b := (Finset.mem_filter.mp hmem).2
      have hb' : ((S.erase b).filter (· < b)).Nonempty :=
        ⟨a, Finset.mem_filter.mpr ⟨ha_er, hlt⟩⟩
      dsimp only [prevIn]
      rw [dite_eq_left hb']
      apply le_antisymm
      · apply Finset.max'_le
        intro x hx
        rw [Finset.mem_filter, Finset.mem_erase] at hx
        by_cases hxa : x = a
        · exact hxa.le
        · rcases lt_trichotomy x a with hax | heq | hlt2
          · exact hax.le
          · exact False.elim (hxa heq)
          · have hx1 : x ∈ (S.erase a).filter (a < ·) :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxa, hx.1.2⟩, hlt2⟩
            have hle : b ≤ x := hbeq ▸ Finset.min'_le _ x hx1
            exact False.elim (lt_irrefl b (hle.trans_lt hx.2))
      · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha_er, hlt⟩)
    · have hbeq : b = (S.erase a).min' hr := by
        dsimp only [b, nextIn]
        rw [dite_eq_right h1, dite_eq_left hr]
      have hgt : b < a := by
        have hnot : ¬ a < b := fun h ↦ h1 ⟨b, Finset.mem_filter.mpr ⟨hb_er, h⟩⟩
        exact lt_of_le_of_ne (le_of_not_gt hnot) hba
      have hb' : ¬ ((S.erase b).filter (· < b)).Nonempty := by
        rintro ⟨x, hx⟩
        rw [Finset.mem_filter, Finset.mem_erase] at hx
        have hxa : x ≠ a := fun h ↦ absurd (h ▸ hx.2) (not_lt_of_gt hgt)
        have hle := Finset.min'_le _ x (Finset.mem_erase.mpr ⟨hxa, hx.1.2⟩)
        exact absurd (hx.2.trans_le' (hbeq ▸ hle)) (lt_irrefl b)
      have hr' : (S.erase b).Nonempty := ⟨a, ha_er⟩
      dsimp only [prevIn]
      rw [dite_eq_right hb', dite_eq_left hr']
      apply le_antisymm
      · apply Finset.max'_le
        intro x hx
        rw [Finset.mem_erase] at hx
        by_contra! hax
        exact h1 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hax.ne', hx.2⟩, hax⟩⟩
      · exact Finset.le_max' _ _ ha_er
  · rw [Finset.not_nonempty_iff_eq_empty] at hr
    have hsub : S ⊆ {a} := fun x hx ↦ by
      by_contra hxa
      have hxa' : x ≠ a := by simpa using hxa
      have hmem : x ∈ S.erase a := Finset.mem_erase.mpr ⟨hxa', hx⟩
      rw [hr] at hmem
      exact Finset.notMem_empty _ hmem
    have hS : S = {a} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr ha)
    subst hS
    simp [prevIn, nextIn]

theorem prevIn_nextSite_of_mem {L : ℕ} (S : Finset (Fin L)) {a : Fin L}
    (ha : a ∈ S) (hnext : nextSite a ∈ S) :
    prevIn S (nextSite a) = a := by
  have hL : 0 < L := a.pos
  have haLt : a.val < L := a.isLt
  by_cases hne : nextSite a = a
  · rw [hne]
    have hL1 : L = 1 := by
      have h1 : (a.val + 1) % L = a.val := Fin.ext_iff.mp hne
      rcases eq_or_ne L 1 with rfl | hne1
      · rfl
      · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt haLt) with ha1 | ha1
        · rw [Nat.mod_eq_of_lt ha1] at h1
          omega
        · have ha2 : a.val + 1 = L := ha1
          rw [ha2, Nat.mod_self] at h1
          omega
    have hsub : S = {a} := Finset.Subset.antisymm
      (fun x _ ↦ Finset.mem_singleton.mpr (Fin.ext (by have := x.isLt; omega)))
      (Finset.singleton_subset_iff.mpr ha)
    subst hsub
    simp [prevIn]
  · set b := nextSite a
    have ha_er : a ∈ S.erase b := Finset.mem_erase.mpr ⟨Ne.symm hne, ha⟩
    have hL2 : 2 ≤ L := by
      by_contra! hL1
      have : a = b := Fin.ext (by have := b.isLt; omega)
      exact hne this.symm
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt haLt) with ha1 | ha1
    · have hbval : b.val = a.val + 1 := Nat.mod_eq_of_lt ha1
      have hlt : a < b := Fin.mk_lt_mk.mpr
        (by change a.val < b.val; rw [hbval]; exact Nat.lt_succ_self _)
      have h1 : ((S.erase b).filter (· < b)).Nonempty :=
        ⟨a, Finset.mem_filter.mpr ⟨ha_er, hlt⟩⟩
      dsimp only [prevIn]
      rw [dite_eq_left h1]
      apply le_antisymm
      · apply Finset.max'_le
        intro x hx
        rw [Finset.mem_filter, Finset.mem_erase] at hx
        have hxLt : x.val < b.val := hx.2
        exact Fin.mk_le_mk.mpr (by omega)
      · exact Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨ha_er, hlt⟩)
    · have ha2 : a.val + 1 = L := ha1
      have hbval : b.val = 0 := by simp [b, nextSite, ha2]
      have h1 : ¬ ((S.erase b).filter (· < b)).Nonempty := by
        rintro ⟨x, hx⟩
        rw [Finset.mem_filter] at hx
        have hxLt : x.val < b.val := hx.2
        omega
      have hr : (S.erase b).Nonempty := ⟨a, ha_er⟩
      dsimp only [prevIn]
      rw [dite_eq_right h1, dite_eq_left hr]
      apply le_antisymm
      · apply Finset.max'_le
        intro x _
        exact Fin.mk_le_mk.mpr (by have := x.isLt; omega)
      · exact Finset.le_max' _ _ ha_er

/-- Forward move of the lifted TASEP (`equ:LTASEPDefNoBlock` and `equ:LTASEPDefBlock`,
bottom branch): if the active particle is unblocked, it advances one site clockwise and keeps
the pointer; if blocked, it passes the pointer to the blocking particle without moving. -/
def forwardStepFun {N L : ℕ} (c : LiftedTasepConfig N L) : LiftedTasepConfig N L :=
  let a := c.active
  let b := nextSite a
  if hb : b ∈ c.config.sites then
    ⟨c.config, b, hb⟩
  else
    ⟨⟨insert b (c.config.sites.erase a), by
      rw [Finset.card_insert_of_notMem (fun h ↦ hb (Finset.erase_subset _ _ h)),
        Finset.card_erase_of_mem c.active_mem, c.config.card_eq]
      have hpos : 0 < N := c.config.card_eq ▸ Finset.card_pos.mpr ⟨a, c.active_mem⟩
      omega⟩,
      b, Finset.mem_insert_self b _⟩

/-- Inverse of `forwardStepFun`. -/
def forwardStepInvFun {N L : ℕ} (c : LiftedTasepConfig N L) : LiftedTasepConfig N L :=
  let b := c.active
  let a := prevSite b
  if ha : a ∈ c.config.sites then
    ⟨c.config, a, ha⟩
  else
    ⟨⟨insert a (c.config.sites.erase b), by
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.erase_subset _ _ h)),
        Finset.card_erase_of_mem c.active_mem, c.config.card_eq]
      have hpos : 0 < N := c.config.card_eq ▸ Finset.card_pos.mpr ⟨b, c.active_mem⟩
      omega⟩,
      a, Finset.mem_insert_self a _⟩

@[simp]
theorem forwardStepFun_of_mem {N L : ℕ} {c : LiftedTasepConfig N L}
    (hb : nextSite c.active ∈ c.config.sites) :
    forwardStepFun c = ⟨c.config, nextSite c.active, hb⟩ := by
  dsimp only [forwardStepFun]
  exact dite_eq_left hb

theorem forwardStepFun_of_notMem {N L : ℕ} {c : LiftedTasepConfig N L}
    (hb : nextSite c.active ∉ c.config.sites) :
    (forwardStepFun c).config.sites = insert (nextSite c.active) (c.config.sites.erase c.active) ∧
      (forwardStepFun c).active = nextSite c.active := by
  dsimp only [forwardStepFun]
  rw [dite_eq_right hb]
  exact ⟨rfl, rfl⟩

@[simp]
theorem forwardStepInvFun_of_mem {N L : ℕ} {c : LiftedTasepConfig N L}
    (ha : prevSite c.active ∈ c.config.sites) :
    forwardStepInvFun c = ⟨c.config, prevSite c.active, ha⟩ := by
  dsimp only [forwardStepInvFun]
  exact dite_eq_left ha

theorem forwardStepInvFun_of_notMem {N L : ℕ} {c : LiftedTasepConfig N L}
    (ha : prevSite c.active ∉ c.config.sites) :
    (forwardStepInvFun c).config.sites =
        insert (prevSite c.active) (c.config.sites.erase c.active) ∧
      (forwardStepInvFun c).active = prevSite c.active := by
  dsimp only [forwardStepInvFun]
  rw [dite_eq_right ha]
  exact ⟨rfl, rfl⟩

private lemma insert_erase_insert_erase {α : Type*} [DecidableEq α] (S : Finset α) {a b : α}
    (ha : a ∈ S) (hb : b ∉ S) :
    insert a ((insert b (S.erase a)).erase b) = S := by
  ext s
  by_cases hsa : s = a <;> by_cases hsb : s = b <;> simp_all

/-- Forward move as a bijection `LiftedTasepConfig N L ≃ LiftedTasepConfig N L`. -/
def forwardStep {N L : ℕ} : LiftedTasepConfig N L ≃ LiftedTasepConfig N L where
  toFun := forwardStepFun
  invFun := forwardStepInvFun
  left_inv c := by
    by_cases hb : nextSite c.active ∈ c.config.sites
    · rw [forwardStepFun_of_mem hb]
      have ha : prevSite (nextSite c.active) ∈ c.config.sites := by
        simpa using c.active_mem
      dsimp only [forwardStepInvFun]
      rw [dite_eq_left ha]
      ext
      · rfl
      · simp
    · have hfb := forwardStepFun_of_notMem hb
      have ha : prevSite (forwardStepFun c).active ∉ (forwardStepFun c).config.sites := by
        rw [hfb.1, hfb.2, prevSite_nextSite]
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | her
        · exact hb (heq ▸ c.active_mem)
        · exact (Finset.mem_erase.mp her).1 rfl
      dsimp only [forwardStepInvFun]
      rw [dite_eq_right ha]
      apply LiftedTasepConfig.ext
      · apply SsepConfig.ext
        change insert (prevSite (forwardStepFun c).active)
          ((forwardStepFun c).config.sites.erase (forwardStepFun c).active) = c.config.sites
        rw [hfb.1, hfb.2, prevSite_nextSite]
        exact insert_erase_insert_erase c.config.sites c.active_mem hb
      · simp [hfb.2]
  right_inv c := by
    by_cases ha : prevSite c.active ∈ c.config.sites
    · have hinv : forwardStepInvFun c = ⟨c.config, prevSite c.active, ha⟩ := by
        dsimp only [forwardStepInvFun]
        exact dite_eq_left ha
      rw [hinv]
      have hb : nextSite (prevSite c.active) ∈ c.config.sites := by
        simpa using c.active_mem
      rw [forwardStepFun_of_mem hb]
      ext
      · rfl
      · simp
    · set c' : LiftedTasepConfig N L :=
        ⟨⟨insert (prevSite c.active) (c.config.sites.erase c.active), by
          rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.erase_subset _ _ h)),
            Finset.card_erase_of_mem c.active_mem, c.config.card_eq]
          have hpos : 0 < N := c.config.card_eq ▸ Finset.card_pos.mpr ⟨c.active, c.active_mem⟩
          omega⟩,
          prevSite c.active, Finset.mem_insert_self _ _⟩
      have hinv : forwardStepInvFun c = c' := by
        dsimp only [forwardStepInvFun]
        exact dite_eq_right ha
      rw [hinv]
      have hb : nextSite c'.active ∉ c'.config.sites := by
        change nextSite (prevSite c.active) ∉
          insert (prevSite c.active) (c.config.sites.erase c.active)
        rw [nextSite_prevSite]
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | her
        · exact ha (heq ▸ c.active_mem)
        · exact (Finset.mem_erase.mp her).1 rfl
      have hfb := forwardStepFun_of_notMem hb
      apply LiftedTasepConfig.ext
      · apply SsepConfig.ext
        rw [hfb.1]
        change insert (nextSite (prevSite c.active))
          ((insert (prevSite c.active) (c.config.sites.erase c.active)).erase (prevSite c.active)) =
          c.config.sites
        rw [nextSite_prevSite]
        exact insert_erase_insert_erase c.config.sites c.active_mem ha
      · simp [hfb.2, c']

/-- Coercion of `forwardStep` to a function agrees with `forwardStepFun`. -/
theorem forwardStep_coe {N L : ℕ} (c : LiftedTasepConfig N L) :
    (forwardStep c : LiftedTasepConfig N L) = forwardStepFun c := rfl

/-- Coercion of `forwardStep.symm` to a function agrees with `forwardStepInvFun`. -/
theorem forwardStep_symm_coe {N L : ℕ} (c : LiftedTasepConfig N L) :
    (forwardStep.symm c : LiftedTasepConfig N L) = forwardStepInvFun c := rfl

/-- Pullback move of the lifted TASEP (`equ:LTASEPDefNoBlock` and `equ:LTASEPDefBlock`,
top branch): if the active particle is unblocked, it advances one site clockwise and transfers
the pointer to the preceding particle; if blocked, the configuration stays unchanged. -/
def pullbackStepFun {N L : ℕ} (c : LiftedTasepConfig N L) : LiftedTasepConfig N L :=
  let a := c.active
  let b := nextSite a
  if hb : b ∈ c.config.sites then
    c
  else
    let S' := insert b (c.config.sites.erase a)
    have hS' : b ∈ S' := Finset.mem_insert_self b _
    ⟨⟨S', by
      rw [Finset.card_insert_of_notMem (fun h ↦ hb (Finset.erase_subset _ _ h)),
        Finset.card_erase_of_mem c.active_mem, c.config.card_eq]
      have hpos : 0 < N := c.config.card_eq ▸ Finset.card_pos.mpr ⟨a, c.active_mem⟩
      omega⟩,
      prevIn S' b, prevIn_mem hS'⟩

/-- Inverse of `pullbackStepFun`. -/
def pullbackStepInvFun {N L : ℕ} (c : LiftedTasepConfig N L) : LiftedTasepConfig N L :=
  let p := c.active
  let b := nextIn c.config.sites p
  let a := prevSite b
  if ha : a ∈ c.config.sites then
    c
  else
    let S := insert a (c.config.sites.erase b)
    have hbS' : b ∈ c.config.sites := nextIn_mem c.active_mem
    ⟨⟨S, by
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.erase_subset _ _ h)),
        Finset.card_erase_of_mem hbS', c.config.card_eq]
      have hpos : 0 < N := c.config.card_eq ▸ Finset.card_pos.mpr ⟨p, c.active_mem⟩
      omega⟩,
      a, Finset.mem_insert_self a _⟩

@[simp]
theorem pullbackStepFun_of_mem {N L : ℕ} {c : LiftedTasepConfig N L}
    (hb : nextSite c.active ∈ c.config.sites) :
    pullbackStepFun c = c := by
  dsimp only [pullbackStepFun]
  exact dite_eq_left hb

theorem pullbackStepFun_of_notMem {N L : ℕ} {c : LiftedTasepConfig N L}
    (hb : nextSite c.active ∉ c.config.sites) :
    (pullbackStepFun c).config.sites =
        insert (nextSite c.active) (c.config.sites.erase c.active) ∧
      (pullbackStepFun c).active =
        prevIn (insert (nextSite c.active) (c.config.sites.erase c.active))
          (nextSite c.active) := by
  dsimp only [pullbackStepFun]
  rw [dite_eq_right hb]
  exact ⟨rfl, rfl⟩

/-- Pullback move as a bijection `LiftedTasepConfig N L ≃ LiftedTasepConfig N L`. -/
def pullbackStep {N L : ℕ} : LiftedTasepConfig N L ≃ LiftedTasepConfig N L where
  toFun := pullbackStepFun
  invFun := pullbackStepInvFun
  left_inv c := by
    by_cases hb : nextSite c.active ∈ c.config.sites
    · rw [pullbackStepFun_of_mem hb]
      have hnext : nextIn c.config.sites c.active = nextSite c.active := by
        have h := prevIn_nextSite_of_mem c.config.sites c.active_mem hb
        have h2 := nextIn_prevIn c.config.sites hb
        rw [h] at h2
        exact h2
      have ha : prevSite (nextIn c.config.sites c.active) ∈ c.config.sites := by
        rw [hnext, prevSite_nextSite]
        exact c.active_mem
      dsimp only [pullbackStepInvFun]
      exact dite_eq_left ha
    · have hpb := pullbackStepFun_of_notMem hb
      set c' := pullbackStepFun c
      set S' := insert (nextSite c.active) (c.config.sites.erase c.active)
      have hS'eq : c'.config.sites = S' := hpb.1
      have haeq : c'.active = prevIn S' (nextSite c.active) := hpb.2
      have hnextS' : nextSite c.active ∈ S' := Finset.mem_insert_self _ _
      have hnext : nextIn c'.config.sites c'.active = nextSite c.active := by
        rw [hS'eq, haeq]
        exact nextIn_prevIn S' hnextS'
      have ha : prevSite (nextIn c'.config.sites c'.active) ∉ c'.config.sites := by
        rw [hnext, prevSite_nextSite, hS'eq]
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | her
        · exact hb (heq ▸ c.active_mem)
        · exact (Finset.mem_erase.mp her).1 rfl
      dsimp only [pullbackStepInvFun]
      rw [dite_eq_right ha]
      apply LiftedTasepConfig.ext
      · apply SsepConfig.ext
        change insert (prevSite (nextIn c'.config.sites c'.active))
          (c'.config.sites.erase (nextIn c'.config.sites c'.active)) = c.config.sites
        rw [hnext, prevSite_nextSite, hS'eq]
        exact insert_erase_insert_erase c.config.sites c.active_mem hb
      · simp [hnext]
  right_inv c := by
    set b := nextIn c.config.sites c.active
    have hbS : b ∈ c.config.sites := nextIn_mem c.active_mem
    by_cases ha : prevSite b ∈ c.config.sites
    · have hinv : pullbackStepInvFun c = c := by
        dsimp only [pullbackStepInvFun]
        exact dite_eq_left ha
      rw [hinv]
      have hnext : nextSite c.active = b := by
        have h1 : nextSite (prevSite b) ∈ c.config.sites := by
          simpa [nextSite_prevSite] using hbS
        have h2 := prevIn_nextSite_of_mem c.config.sites ha h1
        rw [nextSite_prevSite] at h2
        have h3 : c.active = prevSite b :=
          (prevIn_nextIn c.config.sites c.active_mem).symm.trans h2
        rw [h3, nextSite_prevSite]
      rw [pullbackStepFun_of_mem (hnext ▸ hbS)]
    · set S := insert (prevSite b) (c.config.sites.erase b)
      set c' : LiftedTasepConfig N L :=
        ⟨⟨S, by
          rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.erase_subset _ _ h)),
            Finset.card_erase_of_mem hbS, c.config.card_eq]
          have hpos : 0 < N := c.config.card_eq ▸ Finset.card_pos.mpr ⟨c.active, c.active_mem⟩
          omega⟩,
          prevSite b, Finset.mem_insert_self (prevSite b) _⟩
      have hinv : pullbackStepInvFun c = c' := by
        dsimp only [pullbackStepInvFun]
        exact dite_eq_right ha
      rw [hinv]
      have hb_not : nextSite c'.active ∉ c'.config.sites := by
        change nextSite (prevSite b) ∉ S
        rw [nextSite_prevSite]
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | her
        · exact ha (heq ▸ hbS)
        · exact (Finset.mem_erase.mp her).1 rfl
      have hpb := pullbackStepFun_of_notMem hb_not
      have hSeq : insert (nextSite c'.active) (c'.config.sites.erase c'.active) =
          c.config.sites := by
        change insert (nextSite (prevSite b)) (S.erase (prevSite b)) = c.config.sites
        rw [nextSite_prevSite]
        exact insert_erase_insert_erase c.config.sites hbS ha
      apply LiftedTasepConfig.ext
      · apply SsepConfig.ext
        rw [hpb.1, hSeq]
      · rw [hpb.2]
        have heq1 : prevIn (insert (nextSite c'.active) (c'.config.sites.erase c'.active))
            (nextSite c'.active) = prevIn c.config.sites b := by
          rw [hSeq]
          have hc' : nextSite c'.active = b := nextSite_prevSite b
          rw [hc']
        rw [heq1]
        exact prevIn_nextIn c.config.sites c.active_mem

/-- Coercion of `pullbackStep` to a function agrees with `pullbackStepFun`. -/
theorem pullbackStep_coe {N L : ℕ} (c : LiftedTasepConfig N L) :
    (pullbackStep c : LiftedTasepConfig N L) = pullbackStepFun c := rfl

/-- Transition digraph of the lifted TASEP on `LiftedTasepConfig N L` (for `0 < α < 1`,
every state has outgoing arcs to `forwardStep c` and `pullbackStep c`). -/
def liftedTasepDigraph (N L : ℕ) : Digraph (LiftedTasepConfig N L) where
  Adj c₁ c₂ := c₂ = forwardStep c₁ ∨ c₂ = pullbackStep c₁

/-- Spatial shift of a site on `Fin L` by `s` sites modulo `L`. -/
def shiftSite {L : ℕ} (s x : Fin L) : Fin L :=
  ⟨(x.val + s.val) % L, Nat.mod_lt _ x.pos⟩

@[simp]
theorem shiftSite_zero {L : ℕ} (x : Fin L) : shiftSite ⟨0, x.pos⟩ x = x := by
  ext
  simp [shiftSite, Nat.mod_eq_of_lt x.isLt]

theorem shiftSite_add {L : ℕ} (s t x : Fin L) :
    shiftSite s (shiftSite t x) = shiftSite ⟨(t.val + s.val) % L, Nat.mod_lt _ x.pos⟩ x := by
  ext
  simp [shiftSite, Nat.add_assoc]

theorem shiftSite_injective {L : ℕ} (s : Fin L) : Function.Injective (shiftSite s) := by
  intro x y hxy
  have h1 : (x.val + s.val) % L = (y.val + s.val) % L := Fin.ext_iff.mp hxy
  have h2 : ((x.val + s.val) + (L - s.val)) % L = ((y.val + s.val) + (L - s.val)) % L := by
    rw [Nat.add_mod, h1, ← Nat.add_mod]
  have hsLt : s.val < L := s.isLt
  have hx : x.val + s.val + (L - s.val) = x.val + L := by omega
  have hy : y.val + s.val + (L - s.val) = y.val + L := by omega
  rw [hx, hy, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt,
    Nat.mod_eq_of_lt y.isLt] at h2
  exact Fin.ext h2

/-- Spatial shift of a lifted TASEP configuration by `s` sites modulo `L`. -/
def shiftLiftedTasep {N L : ℕ} (s : Fin L) (c : LiftedTasepConfig N L) : LiftedTasepConfig N L where
  config := ⟨c.config.sites.image (shiftSite s), by
    rw [Finset.card_image_of_injective _ (shiftSite_injective s), c.config.card_eq]⟩
  active := shiftSite s c.active
  active_mem := Finset.mem_image_of_mem _ c.active_mem

/-- Transition matrix of the lifted TASEP with pullback probability `α : ℝ`. -/
noncomputable def liftedTasepMatrix (N L : ℕ) (α : ℝ) :
    Matrix (LiftedTasepConfig N L) (LiftedTasepConfig N L) ℝ :=
  (1 - α) • Equiv.Perm.permMatrix ℝ (forwardStep (N := N) (L := L)) +
    α • Equiv.Perm.permMatrix ℝ (pullbackStep (N := N) (L := L))

/-- For `0 ≤ α ≤ 1`, the lifted TASEP transition matrix is doubly stochastic, so the uniform
distribution on `LiftedTasepConfig N L` is stationary (`equ:LTASEPDefBlock`). -/
theorem liftedTasepMatrix_mem_doublyStochastic {N L : ℕ} {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    liftedTasepMatrix N L α ∈ doublyStochastic ℝ (LiftedTasepConfig N L) := by
  have hf : Equiv.Perm.permMatrix ℝ (forwardStep (N := N) (L := L)) ∈
      doublyStochastic ℝ (LiftedTasepConfig N L) :=
    permMatrix_mem_doublyStochastic
  have hp : Equiv.Perm.permMatrix ℝ (pullbackStep (N := N) (L := L)) ∈
      doublyStochastic ℝ (LiftedTasepConfig N L) :=
    permMatrix_mem_doublyStochastic
  exact convex_doublyStochastic hf hp (sub_nonneg.mpr h1) h0 (sub_add_cancel 1 α)

/-- Nonnegative-real transition matrix of lifted TASEP for `0 ≤ α ≤ 1`. -/
noncomputable def liftedTasepNNMatrix (N L : ℕ) (α : ℝ≥0) :
    Matrix (LiftedTasepConfig N L) (LiftedTasepConfig N L) ℝ≥0 :=
  (1 - α) • Equiv.Perm.permMatrix ℝ≥0 (forwardStep (N := N) (L := L)) +
    α • Equiv.Perm.permMatrix ℝ≥0 (pullbackStep (N := N) (L := L))

theorem liftedTasepNNMatrix_mem_rowStochastic (N L : ℕ) (α : ℝ≥0) (hα : α ≤ 1) :
    liftedTasepNNMatrix N L α ∈ Matrix.rowStochastic ℝ≥0 (LiftedTasepConfig N L) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ bot_le, fun c ↦ ?_⟩
  simp only [liftedTasepNNMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum : ∀ d : LiftedTasepConfig N L,
      ∑ x : LiftedTasepConfig N L, (if d = x then (1 : ℝ≥0) else 0) = 1 := by
    intro d
    have heq : ∑ x : LiftedTasepConfig N L, (if d = x then (1 : ℝ≥0) else 0) =
        ∑ x : LiftedTasepConfig N L, (if x = d then (1 : ℝ≥0) else 0) :=
      Finset.sum_congr rfl fun x _ ↦ by simp [eq_comm]
    rw [heq, Finset.sum_ite_eq' Finset.univ d (fun _ ↦ (1 : ℝ≥0))]
    simp
  rw [hsum (forwardStep c), hsum (pullbackStep c), mul_one, mul_one, tsub_add_cancel_of_le hα]

/-- Markov transition kernel of the lifted TASEP for `0 ≤ α ≤ 1`. -/
noncomputable def liftedTasepKernel (N L : ℕ) (α : ℝ≥0) (hα : α ≤ 1) :
    Kernel (LiftedTasepConfig N L) (LiftedTasepConfig N L) :=
  Matrix.rowStochastic.toKernel ⟨liftedTasepNNMatrix N L α,
    liftedTasepNNMatrix_mem_rowStochastic N L α hα⟩

/-- The uniform counting measure on `LiftedTasepConfig N L` is invariant for `liftedTasepKernel`
for every `0 ≤ α ≤ 1`. -/
theorem liftedTasepKernel_invariant_count (N L : ℕ) (α : ℝ≥0) (hα : α ≤ 1) :
    (liftedTasepKernel N L α hα).Invariant (Measure.count : Measure (LiftedTasepConfig N L)) := by
  rw [liftedTasepKernel, Matrix.rowStochastic.invariant_toKernel_iff_vecMul]
  ext c₂
  simp only [Matrix.vecMul, dotProduct, Measure.count_singleton, ENNReal.toNNReal_one, one_mul,
    liftedTasepNNMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum : ∀ (e : LiftedTasepConfig N L ≃ LiftedTasepConfig N L),
      ∑ x : LiftedTasepConfig N L, (if e x = c₂ then (1 : ℝ≥0) else 0) = 1 := by
    intro e
    have heq : ∑ x : LiftedTasepConfig N L, (if e x = c₂ then (1 : ℝ≥0) else 0) =
        ∑ x : LiftedTasepConfig N L, (if x = e.symm c₂ then (1 : ℝ≥0) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : e x = c₂
      · have h' : x = e.symm c₂ := (Equiv.eq_symm_apply e).mpr h
        simp [h']
      · have h' : x ≠ e.symm c₂ := fun h1 ↦ h ((Equiv.eq_symm_apply e).mp h1)
        simp [h, h']
    rw [heq, Finset.sum_ite_eq' Finset.univ (e.symm c₂) (fun _ ↦ (1 : ℝ≥0))]
    simp
  rw [hsum forwardStep, hsum pullbackStep, mul_one, mul_one, tsub_add_cancel_of_le hα]

/-- For `0 < α < 1`, the positive one-step transitions of `liftedTasepKernel` coincide with the
arcs of `liftedTasepDigraph N L`, so the diameter is independent of `α` (`sec:Diameter`). -/
theorem liftedTasepKernel_pos_iff_adj {N L : ℕ} {α : ℝ≥0} (h0 : 0 < α) (h1 : α < 1)
    (c₁ c₂ : LiftedTasepConfig N L) :
    0 < liftedTasepKernel N L α h1.le c₁ {c₂} ↔ (liftedTasepDigraph N L).Adj c₁ c₂ := by
  have hker : liftedTasepKernel N L α h1.le c₁ {c₂} =
      ((liftedTasepNNMatrix N L α c₁ c₂ : ℝ≥0) : ℝ≥0∞) := by
    rw [liftedTasepKernel, Matrix.rowStochastic.toKernel_apply_singleton]
  rw [hker, ENNReal.coe_pos]
  simp only [liftedTasepNNMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    PEquiv.toMatrix_toPEquiv_eq, Matrix.submatrix_apply, Matrix.one_apply, id_eq,
    liftedTasepDigraph]
  have hsub : 0 < 1 - α := tsub_pos_of_lt h1
  by_cases hf : forwardStep c₁ = c₂ <;> by_cases hp : pullbackStep c₁ = c₂
  · simp [hf, hp, h0]
  · simp [hf, hp, hsub]
  · simp [hf, hp, h0]
  · simp [hf, hp, Ne.symm hf, Ne.symm hp]

/-! ### 3. General lifted-chain diameter bound -/

/-- If `π : V₁ → V₂` is a surjective map between digraphs sending every arc `D₁.Adj u v` to
either `D₂.Adj (π u) (π v)` or `π u = π v`, then `D₂.ediam ≤ D₁.ediam`. -/
theorem digraph_ediam_le_of_surjective {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (π : V₁ → V₂) (hsurj : Function.Surjective π)
    (hmap : ∀ {u v : V₁}, D₁.Adj u v → D₂.Adj (π u) (π v) ∨ π u = π v) :
    D₂.ediam ≤ D₁.ediam := by
  rw [Digraph.ediam_le_iff]
  intro y₁ y₂
  obtain ⟨x₁, rfl⟩ := hsurj y₁
  obtain ⟨x₂, rfl⟩ := hsurj y₂
  have hed : D₂.edist (π x₁) (π x₂) ≤ D₁.edist x₁ x₂ := by
    rcases eq_or_ne (D₁.edist x₁ x₂) ⊤ with htop | hne
    · rw [htop]
      exact le_top
    · set n : ℕ := (D₁.edist x₁ x₂).toNat
      have hn : (n : ℕ∞) = D₁.edist x₁ x₂ := ENat.natCast_toNat hne
      obtain ⟨p, hp⟩ := Digraph.edist_le_iff_exists_arrowWalk.mp hn.symm.le
      have hwalk : ∀ {y : V₁} (q : TauCeti.ArrowWalk D₁.AdjHom x₁ y),
          D₂.edist (π x₁) (π y) ≤ q.length := by
        intro y q
        induction q with
        | nil => simp
        | @cons a b _ hab ih =>
          have hstep : D₂.edist (π a) (π b) ≤ 1 := by
            rcases hmap hab.down with hadj | heq
            · exact Digraph.edist_le_of_adj hadj
            · simp [heq]
          calc
            D₂.edist (π x₁) (π b) ≤ D₂.edist (π x₁) (π a) + D₂.edist (π a) (π b) :=
              D₂.edist_triangle _ _ _
            _ ≤ _ + 1 := add_le_add ih hstep
            _ = _ := by simp
      calc
        D₂.edist (π x₁) (π x₂) ≤ p.length := hwalk p
        _ ≤ n := Nat.cast_le.mpr hp
        _ = D₁.edist x₁ x₂ := hn
  exact hed.trans D₁.edist_le_ediam

/-- Finite-diameter version of `digraph_ediam_le_of_surjective` for strongly connected `D₁`. -/
theorem digraph_diam_le_of_surjective {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {D₁ : Digraph V₁} {D₂ : Digraph V₂} (hD₁ : D₁.IsStronglyConnected)
    (π : V₁ → V₂) (hsurj : Function.Surjective π)
    (hmap : ∀ {u v : V₁}, D₁.Adj u v → D₂.Adj (π u) (π v) ∨ π u = π v) :
    D₂.diam ≤ D₁.diam := by
  have hed : D₂.ediam ≤ D₁.ediam := digraph_ediam_le_of_surjective π hsurj hmap
  have hne₁ : D₁.ediam ≠ ⊤ := Digraph.isStronglyConnected_iff_ediam_ne_top.mp hD₁
  have hne₂ : D₂.ediam ≠ ⊤ := ne_top_of_le_ne_top hne₁ hed
  have hD₂ : D₂.IsStronglyConnected := Digraph.isStronglyConnected_iff_ediam_ne_top.mpr hne₂
  rw [← Nat.cast_le (α := ℕ∞), hD₂.natCast_diam_eq_ediam, hD₁.natCast_diam_eq_ediam]
  exact hed

/-- Projecting a lifted TASEP configuration onto its underlying particle positions maps every
lifted TASEP transition to either a TASEP transition or equality (`sec:Diameter`). -/
theorem tasep_diam_le_liftedTasep_diam {N L : ℕ} (hN : 0 < N) (hNL : N ≤ L)
    (hconn : (liftedTasepDigraph N L).IsStronglyConnected) :
    (tasepDigraph N L).diam ≤ (liftedTasepDigraph N L).diam := by
  have hL : 0 < L := lt_of_lt_of_le hN hNL
  refine digraph_diam_le_of_surjective hconn LiftedTasepConfig.config ?_ ?_
  · intro x
    have hne : x.sites.Nonempty := Finset.card_pos.mp (by rw [x.card_eq]; exact hN)
    obtain ⟨a, ha⟩ := hne
    exact ⟨⟨x, a, ha⟩, rfl⟩
  · intro c₁ c₂ hadj
    rcases hadj with rfl | rfl
    · change (tasepDigraph N L).Adj c₁.config (forwardStepFun c₁).config ∨
        c₁.config = (forwardStepFun c₁).config
      by_cases hb : nextSite c₁.active ∈ c₁.config.sites
      · rw [forwardStepFun_of_mem hb]
        exact Or.inr rfl
      · have hfb := forwardStepFun_of_notMem hb
        refine Or.inl ⟨c₁.active, nextSite c₁.active, ?_, c₁.active_mem, hb, hfb.1⟩
        simp [tasepSiteAdj, nextSite]
    · change (tasepDigraph N L).Adj c₁.config (pullbackStepFun c₁).config ∨
        c₁.config = (pullbackStepFun c₁).config
      by_cases hb : nextSite c₁.active ∈ c₁.config.sites
      · rw [pullbackStepFun_of_mem hb]
        exact Or.inr rfl
      · have hpb := pullbackStepFun_of_notMem hb
        refine Or.inl ⟨c₁.active, nextSite c₁.active, ?_, c₁.active_mem, hb, hpb.1⟩
        simp [tasepSiteAdj, nextSite]

private def alphaZeroOrbit10 : Finset (LiftedTasepConfig 3 5) :=
  { ⟨⟨{0, 1, 3}, by decide⟩, 0, by decide⟩,
    ⟨⟨{0, 1, 3}, by decide⟩, 1, by decide⟩,
    ⟨⟨{0, 2, 3}, by decide⟩, 2, by decide⟩,
    ⟨⟨{0, 2, 3}, by decide⟩, 3, by decide⟩,
    ⟨⟨{0, 2, 4}, by decide⟩, 4, by decide⟩,
    ⟨⟨{0, 2, 4}, by decide⟩, 0, by decide⟩,
    ⟨⟨{1, 2, 4}, by decide⟩, 1, by decide⟩,
    ⟨⟨{1, 2, 4}, by decide⟩, 2, by decide⟩,
    ⟨⟨{1, 3, 4}, by decide⟩, 3, by decide⟩,
    ⟨⟨{1, 3, 4}, by decide⟩, 4, by decide⟩ }

/-- For `α = 0` (e.g. `N = 3, L = 5`), the lifted TASEP forward-only transition digraph is not
strongly connected and its extended diameter is `⊤` (`sec:Diameter`). -/
theorem exists_liftedTasep_alpha_zero_not_stronglyConnected :
    ¬ (Digraph.mk (fun c₁ c₂ : LiftedTasepConfig 3 5 ↦ c₂ = forwardStep c₁)).IsStronglyConnected ∧
      (Digraph.mk (fun c₁ c₂ : LiftedTasepConfig 3 5 ↦ c₂ = forwardStep c₁)).ediam = ⊤ := by
  let D : Digraph (LiftedTasepConfig 3 5) := ⟨fun c₁ c₂ ↦ c₂ = forwardStep c₁⟩
  let c₀ : LiftedTasepConfig 3 5 :=
    ⟨⟨{0, 1, 3}, by decide⟩, 0, by decide⟩
  let c₁ : LiftedTasepConfig 3 5 :=
    ⟨⟨{0, 1, 2}, by decide⟩, 0, by decide⟩
  have hc₀ : c₀ ∈ alphaZeroOrbit10 := by decide
  have hc₁ : c₁ ∉ alphaZeroOrbit10 := by decide
  have hinv : ∀ u ∈ alphaZeroOrbit10, forwardStep u ∈ alphaZeroOrbit10 := by decide
  have hnot : ¬ ReflTransGen D.Adj c₀ c₁ := by
    intro hreach
    have hinv_reach : ∀ x : LiftedTasepConfig 3 5,
        ReflTransGen D.Adj c₀ x → x ∈ alphaZeroOrbit10 := by
      intro x hx
      induction hx with
      | refl => exact hc₀
      | @tail b d _ hbd ih =>
        change d = forwardStep b at hbd
        rw [hbd]
        exact hinv b ih
    exact hc₁ (hinv_reach c₁ hreach)
  have hsc : ¬ D.IsStronglyConnected := fun h ↦ hnot (h c₀ c₁)
  refine ⟨hsc, ?_⟩
  by_contra htop
  exact hsc (Digraph.isStronglyConnected_iff_ediam_ne_top.mpr htop)

end Papers.arxiv_2311_17346
