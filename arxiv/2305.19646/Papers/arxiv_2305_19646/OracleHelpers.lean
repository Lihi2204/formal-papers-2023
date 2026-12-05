module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Lutz, Benjamin Siskind, "Part 1 of
   Martin’s Conjecture for order-preserving and measure-preserving functions", arXiv:2305.19646,
   https://arxiv.org/abs/2305.19646, DOI: https://doi.org/10.1090/jams/1046. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.SacksTree
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames
public import PaperLib.SetTheory.Descriptive.ProjectiveUniformization
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2305_19646.Defs
public import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Oracle Computability, Perfect Trees, and Descriptive Complexity Helpers

Oracle-computability, binary-tree, and Borel/projective descriptive set theory helpers supporting
the formalization of Lutz and Siskind (`arXiv:2305.19646`):
- Oracle computability on subsets of Cantor space via `TauCeti.Oracle.Single.Code`, including the
  bridge from partial continuity to relative computability
  (`exists_isComputableInOn_of_continuousOn`).
- Perfect and pointed perfect binary trees on `Descriptive.tree Bool` (`IsSacksTree`).
- Borel and projective complexity lemmas for Turing reducibility, cones, and function graphs,
  re-exporting canonical `Descriptive.PointclassUniformization` and
  `Descriptive.ProjectiveUniformization`.

## Main declarations
* `Papers.arxiv_2305_19646.ComputesOn`, `IsComputableOn`, `IsComputableInOn`,
  `exists_isComputableInOn_of_continuousOn`.
* `Papers.arxiv_2305_19646.treeToCantor`, `IsPerfectTree`, `IsPointedPerfectTree`.
* `Papers.arxiv_2305_19646.cantorToBaire`, `countable_turingPreds`,
  `countable_totalTuringDegree_preds`, `isClopen_evaln_cantor`, `measurableSet_turingLe_prod`,
  `measurableSet_turingCone`, `measurableSet_turingEquiv_class`.
* `Papers.arxiv_2305_19646.IsProjectiveFun`, `Measurable.isProjectiveFun`.

## Source correspondence
- `main.tex` (`arXiv:2305.19646`):
  - Section 1.4 (L346): pointed perfect trees.
  - Section 4.3: continuity to oracle computability on subsets of Cantor space.
  - Section 2–6: descriptive complexity of Turing cones and uniformization (`Unif_R`).

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open Descriptive MeasureTheory PaperLib.Oracle.Single Set
open TauCeti.Oracle.Single TopologicalSpace Topology

/-! ### Oracle computability on subsets of Cantor space -/

/-- Code `c` computes `g : 2^ω → 2^ω` on the subset `S ⊆ 2^ω`. -/
def ComputesOn (c : Code) (S : Set (ℕ → Bool)) (g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∀ x ∈ S, ∀ n : ℕ, Bool.toNat (g x n) ∈ Code.eval (cantorOracle x) c n

/-- Definitional unfolding of `ComputesOn`. -/
theorem computesOn_def (c : Code) (S : Set (ℕ → Bool)) (g : (ℕ → Bool) → (ℕ → Bool)) :
    ComputesOn c S g =
      ∀ x ∈ S, ∀ n : ℕ, Bool.toNat (g x n) ∈ Code.eval (cantorOracle x) c n := rfl

/-- `g : 2^ω → 2^ω` is **computable on `S`** if some Turing functional `c : Code` computes `g` on
every `x ∈ S`. -/
def IsComputableOn (S : Set (ℕ → Bool)) (g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ c : Code, ComputesOn c S g

/-- Definitional unfolding of `IsComputableOn`. -/
theorem isComputableOn_def (S : Set (ℕ → Bool)) (g : (ℕ → Bool) → (ℕ → Bool)) :
    IsComputableOn S g = ∃ c : Code, ComputesOn c S g := rfl

/-- `g : 2^ω → 2^ω` is **computable relative to oracle `a`** on `S`. -/
def IsComputableInOn (a : ℕ → Bool) (S : Set (ℕ → Bool)) (g : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  ∃ c : Code, ∀ x ∈ S, ∀ n : ℕ,
    Bool.toNat (g x n) ∈ Code.eval (cantorOracle (turingJoin a x)) c n

/-- Definitional unfolding of `IsComputableInOn`. -/
theorem isComputableInOn_def (a : ℕ → Bool) (S : Set (ℕ → Bool))
    (g : (ℕ → Bool) → (ℕ → Bool)) :
    IsComputableInOn a S g =
      ∃ c : Code, ∀ x ∈ S, ∀ n : ℕ,
        Bool.toNat (g x n) ∈ Code.eval (cantorOracle (turingJoin a x)) c n := rfl

theorem IsComputableInOn.turingLe {a : ℕ → Bool} {S : Set (ℕ → Bool)}
    {g : (ℕ → Bool) → (ℕ → Bool)} (hg : IsComputableInOn a S g) {x : ℕ → Bool} (hx : x ∈ S) :
    turingLe (g x) (turingJoin a x) := by
  obtain ⟨c, hc⟩ := hg
  exact turingLe_iff_exists_code.mpr ⟨c, hc x hx⟩

theorem IsComputableOn.turingLe {S : Set (ℕ → Bool)} {g : (ℕ → Bool) → (ℕ → Bool)}
    (hg : IsComputableOn S g) {x : ℕ → Bool} (hx : x ∈ S) : turingLe (g x) x := by
  obtain ⟨c, hc⟩ := hg
  exact turingLe_iff_exists_code.mpr ⟨c, hc x hx⟩

theorem IsComputableOn.continuousOn {S : Set (ℕ → Bool)} {g : (ℕ → Bool) → (ℕ → Bool)}
    (hg : IsComputableOn S g) : ContinuousOn g S := by
  obtain ⟨c, hc⟩ := hg
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_pi fun n ↦ ?_
  rw [continuous_iff_continuousAt]
  intro ⟨x, hx⟩
  rw [ContinuousAt, nhds_discrete (α := Bool), Filter.tendsto_pure]
  have hmem := hc x hx n
  obtain ⟨k, d, hk, hout⟩ :=
    Code.exists_evaln_eq_some_of_mem_eval
      (σ := fun z ↦ some (Bool.toNat (x z)))
      (fun z y hy ↦ by rw [cantorOracle_apply, Part.mem_some_iff] at hy; simp [hy]) hmem
  let U : Set S := {y : S | ∀ z < d.use, y.1 z = x z}
  have hU_open : IsOpen U := by
    have hEq : U = ⋂ z ∈ Finset.range d.use, {y : S | y.1 z = x z} := by
      ext y; simp [U]
    rw [hEq]
    refine isOpen_biInter_finset fun z _ ↦ ?_
    have hcont : Continuous (fun y : S ↦ y.1 z) :=
      (continuous_apply (A := fun _ : ℕ ↦ Bool) z).comp continuous_subtype_val
    exact (isOpen_discrete ({x z} : Set Bool)).preimage hcont
  refine Filter.mem_of_superset (hU_open.mem_nhds fun _ _ ↦ rfl) fun y hy ↦ ?_
  have hy_evaln : Code.evaln (fun z ↦ some (Bool.toNat (y.1 z))) k c n = some d :=
    Code.evaln_eq_some_of_eqOn hk fun z hz ↦ by simp [hy z hz]
  have hy_mem : d.output ∈ Code.eval (cantorOracle y.1) c n :=
    Code.evaln_sound hy_evaln fun z _ v hv ↦ by
      simp only [Option.some.injEq] at hv
      rw [cantorOracle_apply, Part.mem_some_iff]; exact hv.symm
  have heq : d.output = Bool.toNat (g y.1 n) :=
    Part.mem_unique hy_mem (hc y.1 y.2 n)
  have hbn : Bool.toNat (g y.1 n) = Bool.toNat (g x n) := heq.symm.trans hout
  cases h1 : g y.1 n <;> cases h2 : g x n <;> simp_all

private def prefixNatCode (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.pair (Bool.toNat (x m)) (prefixNatCode x m) + 1

private theorem prefixNatCode_inj {x y : ℕ → Bool} :
    ∀ {m₁ m₂ : ℕ}, prefixNatCode x m₁ = prefixNatCode y m₂ →
      m₁ = m₂ ∧ ∀ i < m₁, x i = y i
  | 0, 0, _ => ⟨rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | 0, _ + 1, h => by simp [prefixNatCode] at h
  | _ + 1, 0, h => by simp [prefixNatCode] at h
  | m₁ + 1, m₂ + 1, h => by
    simp only [prefixNatCode, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    obtain ⟨hm, hi⟩ := prefixNatCode_inj h.2
    refine ⟨congrArg Nat.succ hm, fun i hilt ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | rfl
    · exact hi i hlt
    · rw [← hm] at h
      cases hx : x i <;> cases hy : y i <;> simp_all

private theorem exists_code_of_computable_nat {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : Code, ∀ O : ℕ →. ℕ, ∀ n : ℕ, Code.eval O c n = Part.some (f n) := by
  have hpart : Nat.Partrec (fun n : ℕ ↦ Part.some (f n)) := by
    simpa [Partrec, Computable] using hf
  obtain ⟨c, hc⟩ := Code.exists_forall_eval_eq_of_partrec hpart
  exact ⟨c, fun O n ↦ by rw [hc]⟩

private theorem part_bind_some_apply {α β : Type} (a : α) (f : α →. β) :
    (Part.some a >>= f) = f a := Part.bind_some a f

private theorem part_bind_part_apply {α β : Type} (a : α) (f : α → Part β) :
    (Part.some a >>= f) = f a := Part.bind_some a f

private theorem part_map_some_apply {α β : Type} (f : α → β) (a : α) :
    (f <$> Part.some a) = Part.some (f a) := rfl

private theorem part_seq_some_apply {α β : Type} (f : α → β) (a : α) :
    (Part.some f <*> Part.some a) = Part.some (f a) := by
  change Part.bind (Part.some f) (fun g ↦ Part.map g (Part.some a)) = Part.some (f a)
  rw [Part.bind_some]; rfl

private theorem primrec_natPair : Primrec₂ Nat.pair :=
  Primrec.encode

/-- Every function `g : 2^ω → 2^ω` that is continuous on `S ⊆ 2^ω` is computable on `S` relative
to some oracle `a : ℕ → Bool` (used in Kihara's proof, §4.3). -/
theorem exists_isComputableInOn_of_continuousOn {S : Set (ℕ → Bool)}
    {g : (ℕ → Bool) → (ℕ → Bool)} (hg : ContinuousOn g S) :
    ∃ a : ℕ → Bool, IsComputableInOn a S g := by
  classical
  let P (uCode n bNat : ℕ) : Prop :=
    ∃ m : ℕ, (∃ x ∈ S, prefixNatCode x m = uCode) ∧
      ∀ x ∈ S, prefixNatCode x m = uCode → Bool.toNat (g x n) = bNat
  let a : ℕ → Bool := fun p ↦
    @decide (P p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2) (Classical.propDecidable _)
  refine ⟨a, ?_⟩
  obtain ⟨cId, hcId⟩ := exists_code_of_computable_nat Computable.id
  obtain ⟨cOdd, hcOdd⟩ := exists_code_of_computable_nat
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1)).to_comp
  obtain ⟨cQuery0, hcQuery0⟩ := exists_code_of_computable_nat
    ((Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_natPair.comp Primrec.fst
        (primrec_natPair.comp Primrec.snd (Primrec.const 0)))).comp Primrec.unpair).to_comp
  obtain ⟨cQuery1, hcQuery1⟩ := exists_code_of_computable_nat
    ((Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_natPair.comp Primrec.fst
        (primrec_natPair.comp Primrec.snd (Primrec.const 1)))).comp Primrec.unpair).to_comp
  obtain ⟨cNor, hcNor⟩ := exists_code_of_computable_nat
    ((Primrec.ite
      (Primrec.eq.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 0))
      (Primrec.const 1) (Primrec.const 0)).comp Primrec.unpair).to_comp
  -- `cPref` on `Nat.pair n m` computes `prefixNatCode x m` reading `x i` at `O (2 * i + 1)`.
  let cPref : Code :=
    Code.prec Code.zero
      (Code.comp Code.succ
        (Code.pair
          (Code.comp Code.oracle (Code.comp cOdd (Code.comp Code.left Code.right)))
          (Code.comp Code.right Code.right)))
  have hPref : ∀ (x : ℕ → Bool) (n m : ℕ),
      Code.eval (cantorOracle (turingJoin a x)) cPref (Nat.pair n m) =
        Part.some (prefixNatCode x m) := by
    intro x n m
    induction m with
    | zero =>
      rw [Code.eval_prec_zero, Code.eval_zero]; rfl
    | succ m ih =>
      rw [Code.eval_prec_succ, ih, part_bind_part_apply, Code.eval_comp, Code.eval_pair,
        Code.eval_comp, Code.eval_comp, Code.eval_comp, Code.eval_right, part_bind_some_apply,
        Nat.unpair_pair, Code.eval_left, part_bind_some_apply, Nat.unpair_pair, hcOdd,
        part_bind_some_apply, Code.eval_oracle, cantorOracle_apply,
        Code.eval_comp, Code.eval_right, part_bind_some_apply, Nat.unpair_pair, Code.eval_right,
        part_map_some_apply, part_seq_some_apply, part_bind_some_apply, Code.eval_succ]
      simp [turingJoin, prefixNatCode]
  let cBit0 : Code := Code.comp Code.oracle (Code.comp cQuery0 (Code.pair cPref Code.left))
  let cBit1 : Code := Code.comp Code.oracle (Code.comp cQuery1 (Code.pair cPref Code.left))
  let cTest : Code := Code.comp cNor (Code.pair cBit0 cBit1)
  let cFind : Code := Code.comp (Code.rfind' cTest) (Code.pair cId Code.zero)
  let cMain : Code := Code.comp cBit1 (Code.pair cId cFind)
  have hEvenBit : ∀ (x : ℕ → Bool) (q : ℕ),
      cantorOracle (turingJoin a x) (2 * q) = Part.some (Bool.toNat (a q)) := by
    intro x q
    rw [cantorOracle_apply]
    have hbodd : (2 * q).bodd = false := by simp [Nat.bodd_mul]
    have hdiv : (2 * q).div2 = q := by simp [Nat.div2_val]
    simp [turingJoin, hbodd, hdiv]
  have hBit0 : ∀ (x : ℕ → Bool) (n m : ℕ),
      Code.eval (cantorOracle (turingJoin a x)) cBit0 (Nat.pair n m) =
        Part.some (Bool.toNat (a (Nat.pair (prefixNatCode x m) (Nat.pair n 0)))) := by
    intro x n m
    rw [Code.eval_comp, Code.eval_comp, Code.eval_pair, hPref, Code.eval_left, Nat.unpair_pair,
      part_map_some_apply, part_seq_some_apply, part_bind_some_apply, hcQuery0,
      part_bind_some_apply, Code.eval_oracle]
    simpa [Nat.unpair_pair] using hEvenBit x (Nat.pair (prefixNatCode x m) (Nat.pair n 0))
  have hBit1 : ∀ (x : ℕ → Bool) (n m : ℕ),
      Code.eval (cantorOracle (turingJoin a x)) cBit1 (Nat.pair n m) =
        Part.some (Bool.toNat (a (Nat.pair (prefixNatCode x m) (Nat.pair n 1)))) := by
    intro x n m
    rw [Code.eval_comp, Code.eval_comp, Code.eval_pair, hPref, Code.eval_left, Nat.unpair_pair,
      part_map_some_apply, part_seq_some_apply, part_bind_some_apply, hcQuery1,
      part_bind_some_apply, Code.eval_oracle]
    simpa [Nat.unpair_pair] using hEvenBit x (Nat.pair (prefixNatCode x m) (Nat.pair n 1))
  have hTest : ∀ (x : ℕ → Bool) (n m : ℕ),
      Code.eval (cantorOracle (turingJoin a x)) cTest (Nat.pair n m) =
        Part.some (if Bool.toNat (a (Nat.pair (prefixNatCode x m) (Nat.pair n 0))) +
            Bool.toNat (a (Nat.pair (prefixNatCode x m) (Nat.pair n 1))) = 0 then 1 else 0) := by
    intro x n m
    rw [Code.eval_comp, Code.eval_pair, hBit0, hBit1, part_map_some_apply, part_seq_some_apply,
      part_bind_some_apply, hcNor]
    simp
  refine ⟨cMain, fun x hx n ↦ ?_⟩
  -- Continuity of `g` at `x ∈ S` provides some `m` where `a` signals `g x n`.
  have hex : ∃ m : ℕ,
      a (Nat.pair (prefixNatCode x m) (Nat.pair n 0)) = true ∨
      a (Nat.pair (prefixNatCode x m) (Nat.pair n 1)) = true := by
    have hcont_n : Continuous (fun y : S ↦ g y.1 n) :=
      (continuous_apply n).comp (continuousOn_iff_continuous_domRestrict.mp hg)
    have hnhds : ∀ᶠ y : S in nhds ⟨x, hx⟩, g y.1 n = g x n := by
      have := hcont_n.continuousAt (x := ⟨x, hx⟩)
      rw [ContinuousAt, nhds_discrete (α := Bool), Filter.tendsto_pure] at this
      exact this
    rw [nhds_induced, Filter.eventually_comap] at hnhds
    obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hnhds
    obtain ⟨m, hm⟩ := exists_wordCylinder_seqPrefix_subset hV_open hxV
    refine ⟨m, ?_⟩
    have hP : P (prefixNatCode x m) n (Bool.toNat (g x n)) := by
      refine ⟨m, ⟨x, hx, rfl⟩, fun y hy hcode ↦ ?_⟩
      obtain ⟨_, hi⟩ := prefixNatCode_inj hcode
      have hy_pref : seqPrefix y m = seqPrefix x m := by
        refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
        simp only [getElem_seqPrefix]
        exact hi i (by simpa using hi₁)
      have hyV : y ∈ V := hm (mem_wordCylinder_iff_seqPrefix_eq.mpr (by simpa using hy_pref))
      rw [hVU hyV ⟨y, hy⟩ rfl]
    cases hgx : g x n
    · left
      have : a (Nat.pair (prefixNatCode x m) (Nat.pair n 0)) = true := by
        simp only [a, Nat.unpair_pair, decide_eq_true_eq]
        simpa [hgx] using hP
      exact this
    · right
      have : a (Nat.pair (prefixNatCode x m) (Nat.pair n 1)) = true := by
        simp only [a, Nat.unpair_pair, decide_eq_true_eq]
        simpa [hgx] using hP
      exact this
  have hfind_dom : (Code.eval (cantorOracle (turingJoin a x)) cFind n).Dom := by
    rw [Code.eval_comp, Code.eval_pair, hcId, Code.eval_zero, part_map_some_apply,
      part_seq_some_apply, part_bind_some_apply, Code.eval_rfind']
    refine Nat.rfind_dom.mpr ?_
    obtain ⟨m, hm⟩ := hex
    refine ⟨m, ?_, fun {k} _ ↦ by
      simp only [id_eq, Nat.add_zero, hTest, part_map_some_apply]
      trivial⟩
    simp only [id_eq, Nat.add_zero, hTest, part_map_some_apply, Part.mem_some_iff]
    rcases hm with h0 | h1
    · simp [h0]
    · simp [h1]
  obtain ⟨m₀, hm₀⟩ := Part.dom_iff_mem.mp hfind_dom
  have hm₀_or : a (Nat.pair (prefixNatCode x m₀) (Nat.pair n 0)) = true ∨
      a (Nat.pair (prefixNatCode x m₀) (Nat.pair n 1)) = true := by
    rw [Code.eval_comp, Code.eval_pair, hcId, Code.eval_zero, part_map_some_apply,
      part_seq_some_apply, part_bind_some_apply, Code.eval_rfind', Part.mem_map_iff] at hm₀
    obtain ⟨k, hk, rfl⟩ := hm₀
    have hspec := Nat.rfind_spec hk
    simp only [id_eq, Nat.add_zero, hTest, part_map_some_apply, Part.mem_some_iff] at hspec
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h0, h1⟩
    have h0f : a (Nat.pair (prefixNatCode x k) (Nat.pair n 0)) = false := Bool.eq_false_iff.mpr h0
    have h1f : a (Nat.pair (prefixNatCode x k) (Nat.pair n 1)) = false := Bool.eq_false_iff.mpr h1
    simp [h0f, h1f] at hspec
  have hP_sound : ∀ bNat : ℕ,
      a (Nat.pair (prefixNatCode x m₀) (Nat.pair n bNat)) = true →
      Bool.toNat (g x n) = bNat := by
    intro bNat ha_b
    simp only [a, Nat.unpair_pair, decide_eq_true_eq] at ha_b
    obtain ⟨m', ⟨y, _, hy⟩, hall⟩ := ha_b
    obtain ⟨hm', _⟩ := prefixNatCode_inj hy
    exact hall x hx (hm'.symm ▸ rfl)
  have hmain_eq : Code.eval (cantorOracle (turingJoin a x)) cMain n =
      Part.some (Bool.toNat (a (Nat.pair (prefixNatCode x m₀) (Nat.pair n 1)))) := by
    rw [Code.eval_comp, Code.eval_pair, hcId, Part.eq_some_iff.mpr hm₀, part_map_some_apply,
      part_seq_some_apply, part_bind_some_apply, hBit1]
    rfl
  rw [hmain_eq, Part.mem_some_iff]
  rcases hm₀_or with h0 | h1
  · have hg0 := hP_sound 0 h0
    by_cases h1' : a (Nat.pair (prefixNatCode x m₀) (Nat.pair n 1)) = true
    · exact absurd ((hP_sound 1 h1').symm.trans hg0) (by decide)
    · have h1f : a (Nat.pair (prefixNatCode x m₀) (Nat.pair n 1)) = false :=
        Bool.eq_false_iff.mpr h1'
      simp [h1f, hg0]
  · rw [hP_sound 1 h1, h1]; rfl

/-! ### Perfect and pointed perfect binary trees -/

/-- Canonical real coding a binary tree `T : Descriptive.tree Bool` via `List.ofNatBool`. -/
noncomputable def treeToCantor (T : Descriptive.tree Bool) : ℕ → Bool :=
  fun n ↦ @decide (List.ofNatBool n ∈ T) (Classical.propDecidable _)

/-- Definitional unfolding of `treeToCantor`. -/
theorem treeToCantor_def (T : Descriptive.tree Bool) :
    treeToCantor T = fun n ↦ @decide (List.ofNatBool n ∈ T) (Classical.propDecidable _) := rfl

@[simp] theorem treeToCantor_encode_eq_true_iff (T : Descriptive.tree Bool) (u : List Bool) :
    treeToCantor T (Encodable.encode u) = true ↔ u ∈ T := by
  simp [treeToCantor, List.ofNatBool_encode]

/-- A binary tree `T : Descriptive.tree Bool` is **perfect** if it is a Sacks tree (nonempty,
pruned, with a splitting node above every node). -/
def IsPerfectTree (T : Descriptive.tree Bool) : Prop := Descriptive.Tree.IsSacksTree T

/-- Definitional unfolding of `IsPerfectTree`. -/
theorem isPerfectTree_def (T : Descriptive.tree Bool) :
    IsPerfectTree T = Descriptive.Tree.IsSacksTree T := rfl

/-- A **pointed perfect tree** (Section 1.4, `main.tex:346`) is a perfect binary tree `T` such that
every branch `x ∈ [T]` computes `T`. -/
def IsPointedPerfectTree (T : Descriptive.tree Bool) : Prop :=
  IsPerfectTree T ∧ ∀ x ∈ Descriptive.Tree.body T, turingLe (treeToCantor T) x

/-- Definitional unfolding of `IsPointedPerfectTree`. -/
theorem isPointedPerfectTree_def (T : Descriptive.tree Bool) :
    IsPointedPerfectTree T =
      (IsPerfectTree T ∧ ∀ x ∈ Descriptive.Tree.body T, turingLe (treeToCantor T) x) := rfl

/-! ### Borel and projective complexity of Turing relations and functions -/

/-- Canonical embedding of Cantor space `ℕ → Bool` into Baire space `ℕ → ℕ`. -/
def cantorToBaire (x : ℕ → Bool) : ℕ → ℕ := fun n ↦ Bool.toNat (x n)

/-- Definitional unfolding of `cantorToBaire`. -/
theorem cantorToBaire_def (x : ℕ → Bool) : cantorToBaire x = fun n ↦ Bool.toNat (x n) := rfl

theorem continuous_cantorToBaire : Continuous cantorToBaire :=
  continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)

theorem cantorToBaire_injective : Function.Injective cantorToBaire := by
  intro x y h
  funext n
  have hn := congrFun h n
  cases hx : x n <;> cases hy : y n <;> simp_all [cantorToBaire]

/-- Every `x : ℕ → Bool` has only countably many Turing predecessors. -/
theorem countable_turingPreds (x : ℕ → Bool) : {y : ℕ → Bool | turingLe y x}.Countable := by
  let f : Code → Set (ℕ → Bool) :=
    fun c ↦ {y : ℕ → Bool | ∀ n, Bool.toNat (y n) ∈ Code.eval (cantorOracle x) c n}
  have hsub : {y : ℕ → Bool | turingLe y x} ⊆ ⋃ c : Code, f c := by
    intro y hy
    obtain ⟨c, hc⟩ := turingLe_iff_exists_code.mp hy
    exact Set.mem_iUnion.mpr ⟨c, hc⟩
  refine (Set.countable_iUnion fun c ↦ ?_).mono hsub
  refine Set.Subsingleton.countable fun y₁ hy₁ y₂ hy₂ ↦ ?_
  funext n
  have hEq : Bool.toNat (y₁ n) = Bool.toNat (y₂ n) := Part.mem_unique (hy₁ n) (hy₂ n)
  cases h1 : y₁ n <;> cases h2 : y₂ n <;> simp_all

/-- Every total Turing degree has only countably many predecessors in `TotalTuringDegree`. -/
theorem countable_totalTuringDegree_preds (d : TotalTuringDegree) :
    {e : TotalTuringDegree | e ≤ d}.Countable := by
  obtain ⟨x, rfl⟩ := degT_surjective d
  have hEq : {e : TotalTuringDegree | e ≤ degT x} = degT '' {y : ℕ → Bool | turingLe y x} := by
    ext e
    constructor
    · intro he
      obtain ⟨y, rfl⟩ := degT_surjective e
      exact ⟨y, he, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [hEq]
  exact (countable_turingPreds x).image degT

/-- The finite-stage evaluation event `Code.evaln (partAnswers (cantorOracle x)) k c n = some d`
is clopen on Cantor space `ℕ → Bool`. -/
theorem isClopen_evaln_cantor (k : ℕ) (c : Code) (n : ℕ) (d : Code.Halt) :
    IsClopen {x : ℕ → Bool | Code.evaln (Code.partAnswers (cantorOracle x)) k c n = some d} := by
  let f : (ℕ → Bool) → (Fin k → Bool) := fun x i ↦ x i.1
  let S : Set (Fin k → Bool) :=
    {v | Code.evaln (fun z ↦ if h : z < k then some (Bool.toNat (v ⟨z, h⟩)) else none) k c n =
      some d}
  have hEq : {x : ℕ → Bool | Code.evaln (Code.partAnswers (cantorOracle x)) k c n = some d} =
      f ⁻¹' S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, f, partAnswers_cantorOracle]
    constructor <;> intro h
    · exact Code.evaln_eq_some_of_eqOn h fun z hz ↦ by
        have hzk : z < k := hz.trans_le (Code.evaln_use_le h)
        simp [hzk]
    · exact Code.evaln_eq_some_of_eqOn h fun z hz ↦ by
        have hzk : z < k := hz.trans_le (Code.evaln_use_le h)
        simp [hzk]
  rw [hEq]
  exact (isClopen_discrete S).preimage (continuous_pi fun i ↦ continuous_apply i.1)

/-- Turing reducibility `{(x, y) | x ≤_T y}` is a Borel subset of `2^ω × 2^ω`. -/
theorem measurableSet_turingLe_prod :
    MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | turingLe p.1 p.2} := by
  have hEq : {p : (ℕ → Bool) × (ℕ → Bool) | turingLe p.1 p.2} =
      ⋃ c : Code, ⋂ n : ℕ, ⋃ k : ℕ, ⋃ d : Code.Halt,
        {p : (ℕ → Bool) × (ℕ → Bool) |
          Code.evaln (Code.partAnswers (cantorOracle p.2)) k c n = some d ∧
          d.output = Bool.toNat (p.1 n)} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, turingLe_iff_exists_code]
    refine exists_congr fun c ↦ forall_congr' fun n ↦ ?_
    rw [Code.mem_eval_iff_exists_evaln (σ := Code.partAnswers (cantorOracle y))
      (fun z w ↦ Code.partAnswers_eq_some_iff)]
  rw [hEq]
  refine MeasurableSet.iUnion fun c ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun d ↦ ?_
  have h1 : IsOpen {p : (ℕ → Bool) × (ℕ → Bool) |
      Code.evaln (Code.partAnswers (cantorOracle p.2)) k c n = some d} :=
    (isClopen_evaln_cantor k c n d).2.preimage continuous_snd
  have h2 : IsOpen {p : (ℕ → Bool) × (ℕ → Bool) | d.output = Bool.toNat (p.1 n)} := by
    have hS : {p : (ℕ → Bool) × (ℕ → Bool) | d.output = Bool.toNat (p.1 n)} =
        (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ Bool.toNat (p.1 n)) ⁻¹' {d.output} := by
      ext p; simp [eq_comm]
    rw [hS]
    have hcont : Continuous (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ Bool.toNat (p.1 n)) :=
      (continuous_of_discreteTopology (f := Bool.toNat)).comp
        ((continuous_apply (A := fun _ : ℕ ↦ Bool) n).comp continuous_fst)
    exact (isOpen_discrete ({d.output} : Set ℕ)).preimage hcont
  exact (h1.inter h2).measurableSet

/-- Every Turing cone `turingCone a` is Borel in `ℕ → Bool`. -/
theorem measurableSet_turingCone (a : ℕ → Bool) : MeasurableSet (turingCone a) := by
  have hEq : turingCone a =
      (fun x : ℕ → Bool ↦ (a, x)) ⁻¹' {p : (ℕ → Bool) × (ℕ → Bool) | turingLe p.1 p.2} := rfl
  rw [hEq]
  exact measurableSet_turingLe_prod.preimage (measurable_const.prodMk measurable_id)

/-- Every Turing equivalence class `{x | x ≡_T a}` is Borel in `ℕ → Bool`. -/
theorem measurableSet_turingEquiv_class (a : ℕ → Bool) :
    MeasurableSet {x : ℕ → Bool | turingEquiv x a} :=
  ((countable_turingPreds a).mono fun _ h ↦ (turingEquiv_iff.mp h).1).measurableSet

/-- A function `f : 2^ω → 2^ω` is **projective** if its graph is a projective subset of
`2^ω × 2^ω` (using `Descriptive.IsProjectiveSet`). -/
def IsProjectiveFun (f : (ℕ → Bool) → (ℕ → Bool)) : Prop :=
  Descriptive.IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 = p.2}

/-- Definitional unfolding of `IsProjectiveFun`. -/
theorem isProjectiveFun_def (f : (ℕ → Bool) → (ℕ → Bool)) :
    IsProjectiveFun f =
      Descriptive.IsProjectiveSet {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 = p.2} := rfl

/-- Every Borel measurable function `f : 2^ω → 2^ω` is projective. -/
theorem Measurable.isProjectiveFun {f : (ℕ → Bool) → (ℕ → Bool)} (hf : Measurable f) :
    IsProjectiveFun f := by
  have hmeas : MeasurableSet {p : (ℕ → Bool) × (ℕ → Bool) | f p.1 = p.2} :=
    measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd
  exact (Descriptive.measurableSet_iff_isProjectiveDelta_one.mp hmeas).isProjectiveSet le_rfl

end Papers.arxiv_2305_19646
