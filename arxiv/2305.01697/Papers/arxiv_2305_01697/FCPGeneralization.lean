module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennesaret Tjusila, Mathieu Besançon, Mark
   Turner, Thorsten Koch, "How Many Clues To Give? A Bilevel Formulation For The Minimum Sudoku
   Clue Problem", arXiv:2305.01697, https://arxiv.org/abs/2305.01697v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01697.Defs
public import PaperLib.Optimization.Bilevel.Classical
public import PaperLib.Optimization.Bilevel.DualReformulation
public import PaperLib.Analysis.PolyhedralBanach.Polytope

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalization of the Bilevel Model to Fewest Clue Problems (`FCP A`)

Formalization of the general Fewest Clue Problem (`FCP A`) bilevel framework from Section 6 of
Tjusila, Besançon, Turner, and Koch (`arXiv:2305.01697`):

1. **Fewest Clue Problem (`FCP A`) and polytope certificate representations**:
   `ClueString`, `clueSize`, `IsClueFor`, `IsSatisfyingCert`, `IsFCPYes`, `fcpMinClues`,
   `IsPolytopeCertRep`, and `exists_polytopeCertRep`;
2. **Repaired `FCP A` bilevel program and `ParamProgram` bridge**:
   `IsFollowerFeasibleFCP`, `followerOptSetFCP`, `IsBilevelFeasibleFCP`, `fcpParamProgram`,
   `fcp_bilevel_exactness`, `fcp_bilevel_optVal_eq`, and `exists_isBilevelFeasibleFCP_optVal`;
3. **Canonical `MixedIntBilevelProgram` bridge for polyhedra and half-spaces**:
   `fcpMixedIntBilevelProgram`, `halfspaceAffineMap`, and `fcpHalfspaceMixedIntBilevelProgram`.
-/

public section

namespace Papers.arxiv_2305_01697

open scoped BigOperators

private lemma sum_agree_le_sub_one_of_ne {l : ℕ} (cStar x : Fin l → Bool) (hne : x ≠ cStar) :
    (∑ i : Fin l, if cStar i then (if x i then (1 : ℝ) else 0)
      else 1 - (if x i then (1 : ℝ) else 0)) ≤ (l : ℝ) - 1 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin l, x i₀ ≠ cStar i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hle : ∀ i : Fin l, (if cStar i then (if x i then (1 : ℝ) else 0)
      else 1 - (if x i then (1 : ℝ) else 0)) ≤ 1 := fun i ↦ by
    cases cStar i <;> cases x i <;> norm_num
  have h0 : (if cStar i₀ then (if x i₀ then (1 : ℝ) else 0)
      else 1 - (if x i₀ then (1 : ℝ) else 0)) = 0 := by
    cases hc : cStar i₀ <;> cases hx : x i₀ <;> simp_all
  have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin l ↦ if cStar i then
    (if x i then (1 : ℝ) else 0) else 1 - (if x i then (1 : ℝ) else 0)) (Finset.mem_univ i₀)
  have herase : ∑ i ∈ Finset.univ.erase i₀, (if cStar i then (if x i then (1 : ℝ) else 0)
      else 1 - (if x i then (1 : ℝ) else 0)) ≤ ((Finset.univ.erase i₀).card : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq (by simp)
  have hcard : ((Finset.univ.erase i₀).card : ℝ) = (l : ℝ) - 1 := by
    have hc1 : (Finset.univ.erase i₀).card + 1 = l := by
      rw [Finset.card_erase_add_one (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hc2 : ((Finset.univ.erase i₀).card : ℝ) + 1 = (l : ℝ) := by exact_mod_cast hc1
    linarith
  linarith

private lemma sum_eq_card_of_binary {l : ℕ} {y : Fin l → ℝ} (hy : ∀ i, y i = 0 ∨ y i = 1) :
    ∃ m : ℕ, (∑ i : Fin l, y i) = (m : ℝ) := by
  classical
  refine ⟨(Finset.univ.filter fun i : Fin l ↦ y i = 1).card, ?_⟩
  have hterm : ∀ i : Fin l, y i = if y i = 1 then (1 : ℝ) else 0 := fun i ↦ by
    rcases hy i with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; simp [Finset.sum_boole]

/-! ### 1. Fewest Clue Problem (`FCP A`) Definitions and Polytope Representation -/

/-- A clue string of length `l` over `{0, 1, ⊥}` (`none` represents `⊥`). -/
abbrev ClueString (l : ℕ) := Fin l → Option Bool

/-- The size of a clue string `c`: the number of non-`⊥` (`isSome`) positions. -/
def clueSize {l : ℕ} (c : ClueString l) : ℕ := (Finset.univ.filter fun i ↦ (c i).isSome).card

theorem clueSize_def {l : ℕ} (c : ClueString l) :
    clueSize c = (Finset.univ.filter fun i ↦ (c i).isSome).card := by rfl

/-- The clue size of a clue string of length `l` is at most `l`. -/
theorem clueSize_le_length {l : ℕ} (c : ClueString l) : clueSize c ≤ l :=
  (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin l)

/-- `c` is a clue for instance `I` under `R_A` if some valid certificate agrees with `c`. -/
def IsClueFor {Inst : Type*} {l : ℕ} (R_A : Inst → (Fin l → Bool) → Prop) (I : Inst)
    (c : ClueString l) : Prop :=
  ∃ cStar, R_A I cStar ∧ ∀ i b, c i = some b → cStar i = b

theorem isClueFor_def {Inst : Type*} {l : ℕ} (R_A : Inst → (Fin l → Bool) → Prop) (I : Inst)
    (c : ClueString l) :
    IsClueFor R_A I c = (∃ cStar, R_A I cStar ∧ ∀ i b, c i = some b → cStar i = b) := by rfl

@[simp] theorem isClueFor_iff {Inst : Type*} {l : ℕ} {R_A : Inst → (Fin l → Bool) → Prop}
    {I : Inst} {c : ClueString l} :
    IsClueFor R_A I c ↔ ∃ cStar, R_A I cStar ∧ ∀ i b, c i = some b → cStar i = b := by rfl

/-- `x` is a satisfying certificate for clue `c` under `(R_A, I)`. -/
def IsSatisfyingCert {Inst : Type*} {l : ℕ} (R_A : Inst → (Fin l → Bool) → Prop) (I : Inst)
    (c : ClueString l) (x : Fin l → Bool) : Prop :=
  R_A I x ∧ ∀ i b, c i = some b → x i = b

theorem isSatisfyingCert_def {Inst : Type*} {l : ℕ} (R_A : Inst → (Fin l → Bool) → Prop)
    (I : Inst) (c : ClueString l) (x : Fin l → Bool) :
    IsSatisfyingCert R_A I c x = (R_A I x ∧ ∀ i b, c i = some b → x i = b) := by rfl

@[simp] theorem isSatisfyingCert_iff {Inst : Type*} {l : ℕ}
    {R_A : Inst → (Fin l → Bool) → Prop} {I : Inst} {c : ClueString l} {x : Fin l → Bool} :
    IsSatisfyingCert R_A I c x ↔ R_A I x ∧ ∀ i b, c i = some b → x i = b := by rfl

/-- `c` is a clue for `(R_A, I)` iff there exists a certificate satisfying `c`. -/
theorem isClueFor_iff_exists_isSatisfyingCert {Inst : Type*} {l : ℕ}
    (R_A : Inst → (Fin l → Bool) → Prop) (I : Inst) (c : ClueString l) :
    IsClueFor R_A I c ↔ ∃ cStar, IsSatisfyingCert R_A I c cStar := by rfl

/-- Decision predicate for `FCP A`: some clue `c` of size `≤ k` uniquely determines `cStar`. -/
def IsFCPYes {Inst : Type*} {l : ℕ} (R_A : Inst → (Fin l → Bool) → Prop) (I : Inst)
    (cStar : Fin l → Bool) (k : ℕ) : Prop :=
  ∃ c : ClueString l, clueSize c ≤ k ∧ IsSatisfyingCert R_A I c cStar ∧
    ∀ x, IsSatisfyingCert R_A I c x → x = cStar

theorem isFCPYes_def {Inst : Type*} {l : ℕ} (R_A : Inst → (Fin l → Bool) → Prop) (I : Inst)
    (cStar : Fin l → Bool) (k : ℕ) :
    IsFCPYes R_A I cStar k =
      (∃ c : ClueString l, clueSize c ≤ k ∧ IsSatisfyingCert R_A I c cStar ∧
        ∀ x, IsSatisfyingCert R_A I c x → x = cStar) := by rfl

theorem isFCPYes_iff {Inst : Type*} {l : ℕ} {R_A : Inst → (Fin l → Bool) → Prop} {I : Inst}
    {cStar : Fin l → Bool} {k : ℕ} :
    IsFCPYes R_A I cStar k ↔ ∃ c : ClueString l, clueSize c ≤ k ∧
      IsSatisfyingCert R_A I c cStar ∧ ∀ x, IsSatisfyingCert R_A I c x → x = cStar := by rfl

/-- Minimum clue size for an `FCP A` instance `(I, cStar)`. -/
noncomputable def fcpMinClues {Inst : Type*} {l : ℕ} (R_A : Inst → (Fin l → Bool) → Prop)
    (I : Inst) (cStar : Fin l → Bool) : ℕ :=
  sInf {k : ℕ | IsFCPYes R_A I cStar k}

theorem fcpMinClues_def {Inst : Type*} {l : ℕ} (R_A : Inst → (Fin l → Bool) → Prop) (I : Inst)
    (cStar : Fin l → Bool) :
    fcpMinClues R_A I cStar = sInf {k : ℕ | IsFCPYes R_A I cStar k} := by rfl

/-- Any valid clue budget `k` upper-bounds `fcpMinClues R_A I cStar`. -/
theorem fcpMinClues_le_of_isFCPYes {Inst : Type*} {l : ℕ}
    {R_A : Inst → (Fin l → Bool) → Prop} {I : Inst} {cStar : Fin l → Bool} {k : ℕ}
    (hk : IsFCPYes R_A I cStar k) : fcpMinClues R_A I cStar ≤ k := Nat.sInf_le hk

/-- Revealing all `l` bits of a valid certificate `cStar` uniquely determines `cStar`. -/
theorem isFCPYes_length_of_mem {Inst : Type*} {l : ℕ}
    {R_A : Inst → (Fin l → Bool) → Prop} {I : Inst} {cStar : Fin l → Bool}
    (hcStar : R_A I cStar) : IsFCPYes R_A I cStar l :=
  ⟨fun i ↦ some (cStar i), clueSize_le_length _, ⟨hcStar, fun _ _ h ↦ Option.some.inj h⟩,
    fun _ ⟨_, hx⟩ ↦ funext fun i ↦ hx i (cStar i) rfl⟩

/-- The minimum clue size `fcpMinClues R_A I cStar` is attained whenever `R_A I cStar` holds. -/
theorem isFCPYes_fcpMinClues {Inst : Type*} {l : ℕ}
    {R_A : Inst → (Fin l → Bool) → Prop} {I : Inst} {cStar : Fin l → Bool}
    (hcStar : R_A I cStar) : IsFCPYes R_A I cStar (fcpMinClues R_A I cStar) :=
  Nat.sInf_mem (s := {k : ℕ | IsFCPYes R_A I cStar k}) ⟨l, isFCPYes_length_of_mem hcStar⟩

/-- `Q ⊆ ℝ^l` is a polytope certificate representation of `R_A I` if `Convex.IsPolytope Q` and
`R_A I x ↔ (fun i ↦ if x i then 1 else 0) ∈ Q`. -/
def IsPolytopeCertRep {Inst : Type*} {l : ℕ} (R_A : Inst → (Fin l → Bool) → Prop) (I : Inst)
    (Q : Set (Fin l → ℝ)) : Prop :=
  Convex.IsPolytope Q ∧ ∀ x : Fin l → Bool, R_A I x ↔ (fun i ↦ if x i then (1 : ℝ) else 0) ∈ Q

theorem isPolytopeCertRep_def {Inst : Type*} {l : ℕ} (R_A : Inst → (Fin l → Bool) → Prop)
    (I : Inst) (Q : Set (Fin l → ℝ)) :
    IsPolytopeCertRep R_A I Q = (Convex.IsPolytope Q ∧
      ∀ x : Fin l → Bool, R_A I x ↔ (fun i ↦ if x i then (1 : ℝ) else 0) ∈ Q) := by rfl

@[simp] theorem isPolytopeCertRep_iff {Inst : Type*} {l : ℕ}
    {R_A : Inst → (Fin l → Bool) → Prop} {I : Inst} {Q : Set (Fin l → ℝ)} :
    IsPolytopeCertRep R_A I Q ↔ Convex.IsPolytope Q ∧
      ∀ x : Fin l → Bool, R_A I x ↔ (fun i ↦ if x i then (1 : ℝ) else 0) ∈ Q := by rfl

/-- Every binary certificate relation `R_A I` admits a polytope certificate representation via the
convex hull of its `{0, 1}` certificate vectors. -/
theorem exists_polytopeCertRep {Inst : Type*} {l : ℕ}
    (R_A : Inst → (Fin l → Bool) → Prop) (I : Inst) :
    ∃ Q : Set (Fin l → ℝ), IsPolytopeCertRep R_A I Q := by
  classical
  let embed : (Fin l → Bool) → (Fin l → ℝ) := fun b i ↦ if b i then 1 else 0
  let S : Finset (Fin l → ℝ) := (Finset.univ.filter fun b ↦ R_A I b).image embed
  refine ⟨convexHull ℝ (S : Set (Fin l → ℝ)), Convex.isPolytope_convexHull_finset S, fun x ↦ ?_⟩
  refine ⟨fun hx ↦ ?_, fun hxQ ↦ ?_⟩
  · have hmem : embed x ∈ (S : Set (Fin l → ℝ)) :=
      Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
    exact subset_convexHull ℝ (S : Set (Fin l → ℝ)) hmem
  · by_contra hnot
    let φ : (Fin l → ℝ) → ℝ := fun v ↦ ∑ i : Fin l, if x i then v i else 1 - v i
    let T : Set (Fin l → ℝ) := {v | φ v ≤ (l : ℝ) - 1}
    have hTconv : Convex ℝ T := fun u hu v hv a b ha hb hab ↦ by
      have hlin : ∀ i : Fin l,
          (if x i then (a • u + b • v) i else 1 - (a • u + b • v) i) =
            a * (if x i then u i else 1 - u i) + b * (if x i then v i else 1 - v i) := fun i ↦ by
        cases x i <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true,
          ↓reduceIte]
        calc 1 - (a * u i + b * v i) = (a + b) - (a * u i + b * v i) := by rw [hab]
          _ = a * (1 - u i) + b * (1 - v i) := by ring
      have hφ : φ (a • u + b • v) = a * φ u + b * φ v := by
        simp only [φ]; rw [Finset.sum_congr rfl fun i _ ↦ hlin i, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      change φ (a • u + b • v) ≤ (l : ℝ) - 1
      have hu' : φ u ≤ (l : ℝ) - 1 := hu; have hv' : φ v ≤ (l : ℝ) - 1 := hv; nlinarith
    have hST : (S : Set (Fin l → ℝ)) ⊆ T := by
      rintro w hwS; obtain ⟨b, hbR, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hwS)
      exact sum_agree_le_sub_one_of_ne x b fun hbx ↦ hnot (hbx ▸ (Finset.mem_filter.mp hbR).2)
    have hxT : φ (embed x) ≤ (l : ℝ) - 1 := convexHull_min hST hTconv hxQ
    have hφx : φ (embed x) = (l : ℝ) := by
      have hterm : ∀ i : Fin l, (if x i then embed x i else 1 - embed x i) = 1 := fun i ↦ by
        dsimp only [embed]; cases x i <;> norm_num
      simp [φ, hterm]
    linarith

/-! ### 2. Repaired `FCP A` Bilevel Program and `ParamProgram` Bridge -/

/-- Follower feasibility for the corrected `FCP A` binary bilevel program (`y_i ≤ x_i` when
`c^*_i = 1`, `y_i ≤ 1 - x_i` when `c^*_i = 0`, and no-good `(NG)`). -/
def IsFollowerFeasibleFCP {l : ℕ} (Q : Set (Fin l → ℝ)) (cStar : Fin l → Bool)
    (y x : Fin l → ℝ) (z : ℝ) : Prop :=
  x ∈ Q ∧ (∀ i : Fin l, cStar i = true → y i ≤ x i) ∧
  (∀ i : Fin l, cStar i = false → y i ≤ 1 - x i) ∧
  (∑ i : Fin l, if cStar i then x i else 1 - x i) - z ≤ (l : ℝ) - 1 ∧
  (∀ i : Fin l, x i = 0 ∨ x i = 1) ∧ (z = 0 ∨ z = 1)

theorem isFollowerFeasibleFCP_def {l : ℕ} (Q : Set (Fin l → ℝ)) (cStar : Fin l → Bool)
    (y x : Fin l → ℝ) (z : ℝ) :
    IsFollowerFeasibleFCP Q cStar y x z = (x ∈ Q ∧
      (∀ i : Fin l, cStar i = true → y i ≤ x i) ∧
      (∀ i : Fin l, cStar i = false → y i ≤ 1 - x i) ∧
      (∑ i : Fin l, if cStar i then x i else 1 - x i) - z ≤ (l : ℝ) - 1 ∧
      (∀ i : Fin l, x i = 0 ∨ x i = 1) ∧ (z = 0 ∨ z = 1)) := by rfl

@[simp] theorem isFollowerFeasibleFCP_iff {l : ℕ} {Q : Set (Fin l → ℝ)}
    {cStar : Fin l → Bool} {y x : Fin l → ℝ} {z : ℝ} :
    IsFollowerFeasibleFCP Q cStar y x z ↔ x ∈ Q ∧
      (∀ i : Fin l, cStar i = true → y i ≤ x i) ∧ (∀ i : Fin l, cStar i = false → y i ≤ 1 - x i) ∧
      (∑ i : Fin l, if cStar i then x i else 1 - x i) - z ≤ (l : ℝ) - 1 ∧
      (∀ i : Fin l, x i = 0 ∨ x i = 1) ∧ (z = 0 ∨ z = 1) := by rfl

/-- Optimal solution set `S(y)` of the `y`-parameterized follower program minimizing `z`. -/
def followerOptSetFCP {l : ℕ} (Q : Set (Fin l → ℝ)) (cStar : Fin l → Bool)
    (y : Fin l → ℝ) : Set ((Fin l → ℝ) × ℝ) :=
  {p | IsFollowerFeasibleFCP Q cStar y p.1 p.2 ∧
    ∀ x' z', IsFollowerFeasibleFCP Q cStar y x' z' → p.2 ≤ z'}

theorem followerOptSetFCP_def {l : ℕ} (Q : Set (Fin l → ℝ)) (cStar : Fin l → Bool)
    (y : Fin l → ℝ) :
    followerOptSetFCP Q cStar y = {p | IsFollowerFeasibleFCP Q cStar y p.1 p.2 ∧
      ∀ x' z', IsFollowerFeasibleFCP Q cStar y x' z' → p.2 ≤ z'} := by rfl

@[simp] theorem mem_followerOptSetFCP_iff {l : ℕ} {Q : Set (Fin l → ℝ)}
    {cStar : Fin l → Bool} {y : Fin l → ℝ} {p : (Fin l → ℝ) × ℝ} :
    p ∈ followerOptSetFCP Q cStar y ↔ IsFollowerFeasibleFCP Q cStar y p.1 p.2 ∧
      ∀ x' z', IsFollowerFeasibleFCP Q cStar y x' z' → p.2 ≤ z' := by rfl

/-- Bilevel feasibility for `FCP A`: binary `y`, `z = 1`, and `(x, z) ∈ S(y)`. -/
def IsBilevelFeasibleFCP {l : ℕ} (Q : Set (Fin l → ℝ)) (cStar : Fin l → Bool)
    (y x : Fin l → ℝ) (z : ℝ) : Prop :=
  z = 1 ∧ (∀ i : Fin l, y i = 0 ∨ y i = 1) ∧ (x, z) ∈ followerOptSetFCP Q cStar y

theorem isBilevelFeasibleFCP_def {l : ℕ} (Q : Set (Fin l → ℝ)) (cStar : Fin l → Bool)
    (y x : Fin l → ℝ) (z : ℝ) :
    IsBilevelFeasibleFCP Q cStar y x z =
      (z = 1 ∧ (∀ i : Fin l, y i = 0 ∨ y i = 1) ∧ (x, z) ∈ followerOptSetFCP Q cStar y) := by rfl

@[simp] theorem isBilevelFeasibleFCP_iff {l : ℕ} {Q : Set (Fin l → ℝ)}
    {cStar : Fin l → Bool} {y x : Fin l → ℝ} {z : ℝ} :
    IsBilevelFeasibleFCP Q cStar y x z ↔
      z = 1 ∧ (∀ i : Fin l, y i = 0 ∨ y i = 1) ∧ (x, z) ∈ followerOptSetFCP Q cStar y := by rfl

/-- Inequality index type for `fcpParamProgram`. -/
inductive FCPFollowerIneqIdx where
  /-- Membership of `x` in the certificate polytope `Q`. -/
  | memQ
  /-- No-good inequality excluding `cStar` when `z = 0`. -/
  | noGood

/-- Equality index type for `fcpParamProgram`. -/
inductive FCPFollowerEqIdx (l : ℕ) where
  /-- Binarity `x_i (x_i - 1) = 0`. -/
  | xBin (i : Fin l)
  /-- Clue agreement inequality encoded as a nonnegative excess equality. -/
  | clueAgree (i : Fin l)
  /-- Binarity `z (z - 1) = 0`. -/
  | zBin

/-- The `FCP A` lower-level problem packaged as an `Optimization.Bilevel.ParamProgram`. -/
noncomputable def fcpParamProgram {l : ℕ} (Q : Set (Fin l → ℝ)) (cStar : Fin l → Bool) :
    Optimization.Bilevel.ParamProgram (Fin l → ℝ) ((Fin l → ℝ) × ℝ)
      FCPFollowerIneqIdx (FCPFollowerEqIdx l) where
  upperSet := {y | ∀ i, y i = 0 ∨ y i = 1}
  obj xz := xz.2
  ineqCon idx xz := match idx with
    | .memQ => by classical exact if xz.1 ∈ Q then 0 else 1
    | .noGood => (∑ i : Fin l, if cStar i then xz.1 i else 1 - xz.1 i) - xz.2 - ((l : ℝ) - 1)
  eqCon y idx xz := match idx with
    | .xBin i => xz.1 i * (xz.1 i - 1)
    | .clueAgree i => if cStar i then max (y i - xz.1 i) 0 else max (y i - (1 - xz.1 i)) 0
    | .zBin => xz.2 * (xz.2 - 1)

theorem fcpParamProgram_def {l : ℕ} (Q : Set (Fin l → ℝ)) (cStar : Fin l → Bool) :
    fcpParamProgram Q cStar =
      { upperSet := {y | ∀ i, y i = 0 ∨ y i = 1}
        obj := fun xz ↦ xz.2
        ineqCon := fun idx xz ↦ match idx with
          | .memQ => by classical exact if xz.1 ∈ Q then 0 else 1
          | .noGood =>
            (∑ i : Fin l, if cStar i then xz.1 i else 1 - xz.1 i) - xz.2 - ((l : ℝ) - 1)
        eqCon := fun y idx xz ↦ match idx with
          | .xBin i => xz.1 i * (xz.1 i - 1)
          | .clueAgree i => if cStar i then max (y i - xz.1 i) 0 else max (y i - (1 - xz.1 i)) 0
          | .zBin => xz.2 * (xz.2 - 1) } := by rfl

/-- Follower feasibility in `fcpParamProgram Q cStar` coincides with `IsFollowerFeasibleFCP`. -/
theorem isFollowerFeasible_fcpParamProgram_iff {l : ℕ} (Q : Set (Fin l → ℝ))
    (cStar : Fin l → Bool) (y x : Fin l → ℝ) (z : ℝ) :
    (fcpParamProgram Q cStar).IsFollowerFeasible y (x, z) ↔
      IsFollowerFeasibleFCP Q cStar y x z := by
  classical
  rw [Optimization.Bilevel.ParamProgram.isFollowerFeasible_iff, isFollowerFeasibleFCP_iff]
  constructor
  · rintro ⟨heq, hineq⟩
    have hxQ : x ∈ Q := by
      have hm := hineq .memQ; dsimp only [fcpParamProgram] at hm
      by_contra hnot; simp [hnot] at hm; linarith
    have hng : (∑ i : Fin l, if cStar i then x i else 1 - x i) - z ≤ (l : ℝ) - 1 := by
      have hm := hineq .noGood; dsimp only [fcpParamProgram] at hm; linarith
    refine ⟨hxQ, fun i hci ↦ ?_, fun i hci ↦ ?_, hng, fun i ↦ ?_, ?_⟩
    · have h := heq (.clueAgree i); dsimp only [fcpParamProgram] at h
      simp only [hci, ↓reduceIte] at h; linarith [le_max_left (y i - x i) 0]
    · have h := heq (.clueAgree i); dsimp only [fcpParamProgram] at h
      simp only [hci, Bool.false_eq_true, ↓reduceIte] at h
      linarith [le_max_left (y i - (1 - x i)) 0]
    · rcases mul_eq_zero.mp (heq (.xBin i)) with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · rcases mul_eq_zero.mp (heq .zBin) with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
  · rintro ⟨hxQ, h1, h0, hng, hx01, hz01⟩
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩
    · cases idx with
      | xBin i => dsimp only [fcpParamProgram]; rcases hx01 i with hi | hi <;> simp [hi]
      | clueAgree i =>
        dsimp only [fcpParamProgram]
        cases hci : cStar i with
        | false => simp [max_eq_right (sub_nonpos.mpr (h0 i hci))]
        | true => simp [max_eq_right (sub_nonpos.mpr (h1 i hci))]
      | zBin => dsimp only [fcpParamProgram]; rcases hz01 with hz | hz <;> simp [hz]
    · cases idx with
      | memQ => dsimp only [fcpParamProgram]; simp [hxQ]
      | noGood => dsimp only [fcpParamProgram]; linarith

/-- Optimal follower responses in `fcpParamProgram Q cStar` coincide with `followerOptSetFCP`. -/
theorem mem_followerResponse_fcpParamProgram_iff {l : ℕ} (Q : Set (Fin l → ℝ))
    (cStar : Fin l → Bool) (y x : Fin l → ℝ) (z : ℝ) :
    (x, z) ∈ (fcpParamProgram Q cStar).followerResponse y ↔
      (x, z) ∈ followerOptSetFCP Q cStar y := by
  rw [Optimization.Bilevel.ParamProgram.mem_followerResponse_iff, mem_followerOptSetFCP_iff,
    isFollowerFeasible_fcpParamProgram_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x' z' hf ↦ ?_, fun h xz' hf ↦ ?_⟩
  · exact h (x', z') ((isFollowerFeasible_fcpParamProgram_iff Q cStar y x' z').mpr hf)
  · exact h xz'.1 xz'.2 ((isFollowerFeasible_fcpParamProgram_iff Q cStar y xz'.1 xz'.2).mp hf)

/-- Bilevel feasibility in `fcpParamProgram Q cStar` with `z = 1` matches
`IsBilevelFeasibleFCP`. -/
theorem mem_bilevelFeasibleSet_fcpParamProgram_iff {l : ℕ} (Q : Set (Fin l → ℝ))
    (cStar : Fin l → Bool) (y x : Fin l → ℝ) (z : ℝ) :
    (y, (x, z)) ∈ (fcpParamProgram Q cStar).bilevelFeasibleSet ∧ z = 1 ↔
      IsBilevelFeasibleFCP Q cStar y x z := by
  rw [Optimization.Bilevel.ParamProgram.mem_bilevelFeasibleSet_iff,
    mem_followerResponse_fcpParamProgram_iff, isBilevelFeasibleFCP_iff]
  have hupper : y ∈ (fcpParamProgram Q cStar).upperSet ↔ ∀ i, y i = 0 ∨ y i = 1 := Iff.rfl
  rw [hupper]; tauto

/-- Exactness of the repaired `FCP A` binary bilevel formulation: `IsFCPYes R_A I cStar k` holds
if and only if there exists a bilevel-feasible `(y, x, z)` with `∑ i, y i ≤ k`. -/
theorem fcp_bilevel_exactness {Inst : Type*} {l : ℕ}
    {R_A : Inst → (Fin l → Bool) → Prop} {I : Inst}
    {Q : Set (Fin l → ℝ)} (hQ : IsPolytopeCertRep R_A I Q)
    {cStar : Fin l → Bool} (hcStar : R_A I cStar) (k : ℕ) :
    IsFCPYes R_A I cStar k ↔
      ∃ y x z, IsBilevelFeasibleFCP Q cStar y x z ∧ (∑ i : Fin l, y i) ≤ (k : ℝ) := by
  constructor
  · rintro ⟨c, hcard, ⟨_, hccStar⟩, huniq⟩
    let y : Fin l → ℝ := fun i ↦ if (c i).isSome then 1 else 0
    let xStar : Fin l → ℝ := fun i ↦ if cStar i then 1 else 0
    have hy01 : ∀ i, y i = 0 ∨ y i = 1 := fun i ↦ by
      dsimp only [y]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hx01 : ∀ i, xStar i = 0 ∨ xStar i = 1 := fun i ↦ by
      dsimp only [xStar]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hsum_y : (∑ i : Fin l, y i) ≤ (k : ℝ) := by
      have h1 : (∑ i : Fin l, y i) = (clueSize c : ℝ) := by
        simp [y, clueSize_def, Finset.sum_boole]
      rw [h1]; exact Nat.cast_le.mpr hcard
    have hfeas : IsFollowerFeasibleFCP Q cStar y xStar 1 := by
      refine ⟨(hQ.2 cStar).mp hcStar, ?_, ?_, ?_, hx01, Or.inr rfl⟩
      · intro i hci; have hy_le : y i ≤ 1 := by dsimp only [y]; split_ifs <;> norm_num
        simpa [xStar, hci] using hy_le
      · intro i hci; have hy_le : y i ≤ 1 := by dsimp only [y]; split_ifs <;> norm_num
        simpa [xStar, hci] using hy_le
      · have hterm : ∀ i : Fin l, (if cStar i then xStar i else 1 - xStar i) = 1 := fun i ↦ by
          dsimp only [xStar]; cases cStar i <;> norm_num
        simp [hterm]
    refine ⟨y, xStar, 1, ⟨rfl, hy01, hfeas, fun x' z' hfeas' ↦ ?_⟩, hsum_y⟩
    obtain ⟨hx'Q, hle1, hle0, hNG, hx'01, hz'01⟩ := hfeas'
    rcases hz'01 with rfl | rfl
    · exfalso; let b' : Fin l → Bool := fun i ↦ decide (x' i = 1)
      have hx'_eq : (fun i ↦ if b' i then (1 : ℝ) else 0) = x' := by
        ext i; dsimp only [b']; rcases hx'01 i with h | h <;> simp [h]
      have hb'cert : IsSatisfyingCert R_A I c b' := by
        refine ⟨(hQ.2 b').mpr (hx'_eq ▸ hx'Q), fun i b hci ↦ ?_⟩
        have hyi : y i = 1 := by simp [y, hci]
        cases b
        · have hle := hle0 i (hccStar i false hci); rw [hyi] at hle
          rcases hx'01 i with h | h <;> [simp [b', h]; linarith]
        · have hle := hle1 i (hccStar i true hci); rw [hyi] at hle
          rcases hx'01 i with h | h <;> [linarith; simp [b', h]]
      have hx'eqStar : x' = xStar := by ext i; rw [← congrFun hx'_eq i, huniq b' hb'cert]
      have hterm : ∀ i : Fin l, (if cStar i then x' i else 1 - x' i) = 1 := fun i ↦ by
        rw [hx'eqStar]; dsimp only [xStar]; cases cStar i <;> norm_num
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, sub_zero] at hNG; linarith
    · exact le_rfl
  · rintro ⟨y, x, z, ⟨rfl, hy01, _, hxopt⟩, hyk⟩
    let c : ClueString l := fun i ↦ if y i = 1 then some (cStar i) else none
    have hcard : clueSize c ≤ k := by
      have hsum : (∑ i : Fin l, y i) = (clueSize c : ℝ) := by
        have hy_rw : ∀ i : Fin l, y i = if (c i).isSome then 1 else 0 := fun i ↦ by
          dsimp only [c]; rcases hy01 i with h | h <;> simp [h]
        rw [Finset.sum_congr rfl fun i _ ↦ hy_rw i]; simp [clueSize_def, Finset.sum_boole]
      rw [hsum] at hyk; exact Nat.cast_le.mp hyk
    refine ⟨c, hcard, ⟨hcStar, fun i b hci ↦ ?_⟩, fun b' ⟨hb'R, hb'c⟩ ↦ ?_⟩
    · dsimp only [c] at hci; split_ifs at hci; exact Option.some.inj hci
    · by_contra hne; let x' : Fin l → ℝ := fun i ↦ if b' i then 1 else 0
      have hx'01 : ∀ i, x' i = 0 ∨ x' i = 1 := fun i ↦ by
        dsimp only [x']; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
      have hx'feas : IsFollowerFeasibleFCP Q cStar y x' 0 := by
        refine ⟨(hQ.2 b').mp hb'R, ?_, ?_, ?_, hx'01, Or.inl rfl⟩
        · intro i hci; rcases hy01 i with h0 | h1
          · rw [h0]; dsimp only [x']; split_ifs <;> norm_num
          · simp [x', h1, hb'c i true (by simp [c, h1, hci])]
        · intro i hci; rcases hy01 i with h0 | h1
          · rw [h0]; dsimp only [x']; split_ifs <;> norm_num
          · simp [x', h1, hb'c i false (by simp [c, h1, hci])]
        · simpa [x'] using sum_agree_le_sub_one_of_ne cStar b' hne
      linarith [hxopt x' 0 hx'feas]

/-- The optimal objective value of the repaired `FCP A` bilevel program equals
`fcpMinClues R_A I cStar`. -/
theorem fcp_bilevel_optVal_eq {Inst : Type*} {l : ℕ}
    {R_A : Inst → (Fin l → Bool) → Prop} {I : Inst}
    {Q : Set (Fin l → ℝ)} (hQ : IsPolytopeCertRep R_A I Q)
    {cStar : Fin l → Bool} (hcStar : R_A I cStar) :
    sInf {k : ℕ | ∃ y x z, IsBilevelFeasibleFCP Q cStar y x z ∧ (∑ i : Fin l, y i) = (k : ℝ)} =
      fcpMinClues R_A I cStar := by
  have hle_min : ∀ y x z, IsBilevelFeasibleFCP Q cStar y x z →
      (fcpMinClues R_A I cStar : ℝ) ≤ ∑ i : Fin l, y i := fun y x z hbil ↦ by
    obtain ⟨m, hm⟩ := sum_eq_card_of_binary hbil.2.1; rw [hm]
    exact_mod_cast fcpMinClues_le_of_isFCPYes
      ((fcp_bilevel_exactness hQ hcStar m).mpr ⟨y, x, z, hbil, hm.le⟩)
  obtain ⟨yStar, xStar, zStar, hbilStar, hsumStar⟩ :=
    (fcp_bilevel_exactness hQ hcStar (fcpMinClues R_A I cStar)).mp (isFCPYes_fcpMinClues hcStar)
  have hsum_eq : (∑ i : Fin l, yStar i) = (fcpMinClues R_A I cStar : ℝ) :=
    le_antisymm hsumStar (hle_min yStar xStar zStar hbilStar)
  refine le_antisymm (Nat.sInf_le ⟨yStar, xStar, zStar, hbilStar, hsum_eq⟩)
    (le_csInf ⟨fcpMinClues R_A I cStar, yStar, xStar, zStar, hbilStar, hsum_eq⟩ ?_)
  rintro k ⟨y, x, z, hbil, hsum⟩
  have hle := hle_min y x z hbil; rw [hsum] at hle; exact_mod_cast hle

/-- Every valid instance `(I, cStar)` admits a bilevel-feasible triple `(y, x, 1)` attaining
`fcpMinClues R_A I cStar`. -/
theorem exists_isBilevelFeasibleFCP_optVal {Inst : Type*} {l : ℕ}
    {R_A : Inst → (Fin l → Bool) → Prop} {I : Inst}
    {Q : Set (Fin l → ℝ)} (hQ : IsPolytopeCertRep R_A I Q)
    {cStar : Fin l → Bool} (hcStar : R_A I cStar) :
    ∃ y x, IsBilevelFeasibleFCP Q cStar y x 1 ∧
      (∑ i : Fin l, y i) = (fcpMinClues R_A I cStar : ℝ) := by
  obtain ⟨y, x, z, hbil, hsum⟩ :=
    (fcp_bilevel_exactness hQ hcStar (fcpMinClues R_A I cStar)).mp (isFCPYes_fcpMinClues hcStar)
  obtain ⟨m, hm⟩ := sum_eq_card_of_binary hbil.2.1
  have hle : (fcpMinClues R_A I cStar : ℝ) ≤ ∑ i : Fin l, y i := by
    rw [hm]; exact_mod_cast fcpMinClues_le_of_isFCPYes
      ((fcp_bilevel_exactness hQ hcStar m).mpr ⟨y, x, z, hbil, hm.le⟩)
  have hz1 : z = 1 := hbil.1; subst hz1; exact ⟨y, x, hbil, le_antisymm hsum hle⟩

/-! ### 3. Canonical `MixedIntBilevelProgram` Bridge for Polyhedra and Half-Spaces -/

/-- Upper-level affine constraint index type for `fcpMixedIntBilevelProgram`. -/
inductive FCPUpperConIdx (l : ℕ) where
  /-- Upper bound `z - 1 ≤ 0`. -/
  | zSubOne
  /-- Lower bound `1 - z ≤ 0`. -/
  | oneSubZ
  /-- Nonnegativity `-y_i ≤ 0`. -/
  | yNeg (i : Fin l)
  /-- Upper bound `y_i - 1 ≤ 0`. -/
  | ySubOne (i : Fin l)

/-- Lower-level affine constraint index type for `fcpMixedIntBilevelProgram`. -/
inductive FCPLowerConIdx (l : ℕ) (ιQ : Type*) where
  /-- Affine polyhedron inequality `g j x ≤ 0`. -/
  | polyCon (j : ιQ)
  /-- Nonnegativity `-x_i ≤ 0`. -/
  | xNeg (i : Fin l)
  /-- Upper bound `x_i - 1 ≤ 0`. -/
  | xSubOne (i : Fin l)
  /-- Nonnegativity `-z ≤ 0`. -/
  | zNeg
  /-- Upper bound `z - 1 ≤ 0`. -/
  | zSubOne
  /-- Clue agreement inequality for coordinate `i`. -/
  | clueAgree (i : Fin l)
  /-- No-good inequality excluding `cStar` when `z = 0`. -/
  | noGood

/-- Pack `(x, z)` into a lower decision vector `(Fin l ⊕ Unit) → ℝ`. -/
def packFCPLower {l : ℕ} (x : Fin l → ℝ) (z : ℝ) : (Fin l ⊕ Unit) → ℝ := Sum.elim x (fun _ ↦ z)

@[simp] theorem packFCPLower_inl {l : ℕ} (x : Fin l → ℝ) (z : ℝ) (i : Fin l) :
    packFCPLower x z (Sum.inl i) = x i := by rfl

@[simp] theorem packFCPLower_inr {l : ℕ} (x : Fin l → ℝ) (z : ℝ) :
    packFCPLower x z (Sum.inr ()) = z := by rfl

/-- Extract `x` from a packed lower vector `(Fin l ⊕ Unit) → ℝ`. -/
def unpackFCPLowerX {l : ℕ} (xzf : (Fin l ⊕ Unit) → ℝ) : Fin l → ℝ := fun i ↦ xzf (Sum.inl i)

@[simp] theorem unpackFCPLowerX_apply {l : ℕ} (xzf : (Fin l ⊕ Unit) → ℝ) (i : Fin l) :
    unpackFCPLowerX xzf i = xzf (Sum.inl i) := by rfl

/-- Extract `z` from a packed lower vector `(Fin l ⊕ Unit) → ℝ`. -/
def unpackFCPLowerZ {l : ℕ} (xzf : (Fin l ⊕ Unit) → ℝ) : ℝ := xzf (Sum.inr ())

@[simp] theorem unpackFCPLowerZ_apply {l : ℕ} (xzf : (Fin l ⊕ Unit) → ℝ) :
    unpackFCPLowerZ xzf = xzf (Sum.inr ()) := by rfl

/-- Repacking `unpackFCPLowerX xzf` and `unpackFCPLowerZ xzf` recovers `xzf`. -/
theorem packFCPLower_unpackFCPLower {l : ℕ} (xzf : (Fin l ⊕ Unit) → ℝ) :
    packFCPLower (unpackFCPLowerX xzf) (unpackFCPLowerZ xzf) = xzf := by
  ext v; rcases v with i | ⟨⟩ <;> rfl

/-- Canonical `MixedIntBilevelProgram` encoding `FCP A` over `{x | ∀ j, g j x ≤ 0}`. -/
noncomputable def fcpMixedIntBilevelProgram {l : ℕ} {ιQ : Type*}
    (g : ιQ → ((Fin l → ℝ) →ᴬ[ℝ] ℝ)) (cStar : Fin l → Bool) :
    Optimization.Bilevel.MixedIntBilevelProgram (Fin l) (Fin l ⊕ Unit)
      (FCPUpperConIdx l) (FCPLowerConIdx l ιQ) where
  base :=
    { upperObj := fun yf _ ↦ ∑ i : Fin l, yf i
      lowerObj := fun _ xzf ↦ xzf (Sum.inr ())
      upperCon := fun idx yf xzf ↦ match idx with
        | .zSubOne => xzf (Sum.inr ()) - 1 | .oneSubZ => 1 - xzf (Sum.inr ())
        | .yNeg i => -yf i | .ySubOne i => yf i - 1
      lowerCon := fun idx yf xzf ↦ match idx with
        | .polyCon j => g j (fun i ↦ xzf (Sum.inl i))
        | .xNeg i => -xzf (Sum.inl i) | .xSubOne i => xzf (Sum.inl i) - 1
        | .zNeg => -xzf (Sum.inr ()) | .zSubOne => xzf (Sum.inr ()) - 1
        | .clueAgree i => if cStar i then yf i - xzf (Sum.inl i) else yf i + xzf (Sum.inl i) - 1
        | .noGood => (∑ i : Fin l, if cStar i then xzf (Sum.inl i) else 1 - xzf (Sum.inl i)) -
            xzf (Sum.inr ()) - ((l : ℝ) - 1) }
  upperInt := Set.univ
  lowerInt := Set.univ

theorem fcpMixedIntBilevelProgram_def {l : ℕ} {ιQ : Type*}
    (g : ιQ → ((Fin l → ℝ) →ᴬ[ℝ] ℝ)) (cStar : Fin l → Bool) :
    fcpMixedIntBilevelProgram g cStar =
      { base :=
          { upperObj := fun yf _ ↦ ∑ i : Fin l, yf i
            lowerObj := fun _ xzf ↦ xzf (Sum.inr ())
            upperCon := fun idx yf xzf ↦ match idx with
              | .zSubOne => xzf (Sum.inr ()) - 1 | .oneSubZ => 1 - xzf (Sum.inr ())
              | .yNeg i => -yf i | .ySubOne i => yf i - 1
            lowerCon := fun idx yf xzf ↦ match idx with
              | .polyCon j => g j (fun i ↦ xzf (Sum.inl i))
              | .xNeg i => -xzf (Sum.inl i) | .xSubOne i => xzf (Sum.inl i) - 1
              | .zNeg => -xzf (Sum.inr ()) | .zSubOne => xzf (Sum.inr ()) - 1
              | .clueAgree i =>
                if cStar i then yf i - xzf (Sum.inl i) else yf i + xzf (Sum.inl i) - 1
              | .noGood =>
                (∑ i : Fin l, if cStar i then xzf (Sum.inl i) else 1 - xzf (Sum.inl i)) -
                  xzf (Sum.inr ()) - ((l : ℝ) - 1) }
        upperInt := Set.univ
        lowerInt := Set.univ } := by rfl

private theorem zero_le_and_le_one_and_int_iff {r : ℝ} :
    (0 ≤ r ∧ r ≤ 1 ∧ ∃ k : ℤ, (k : ℝ) = r) ↔ r = 0 ∨ r = 1 := by
  refine ⟨fun ⟨h0, h1, k, hk⟩ ↦ ?_, ?_⟩
  · have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast hk.symm ▸ h0
    have hk1 : k ≤ (1 : ℤ) := by exact_mod_cast hk.symm ▸ h1
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp [← hk]
  · rintro (rfl | rfl) <;> [exact ⟨le_rfl, zero_le_one, 0, by simp⟩;
      exact ⟨zero_le_one, le_rfl, 1, by simp⟩]

private theorem mem_lowerFeasible_and_int_fcpMixedInt_iff {l : ℕ} {ιQ : Type*}
    (g : ιQ → ((Fin l → ℝ) →ᴬ[ℝ] ℝ)) (cStar : Fin l → Bool) (y x : Fin l → ℝ) (z : ℝ) :
    (packFCPLower x z ∈ (fcpMixedIntBilevelProgram g cStar).base.lowerFeasibleSet y ∧
        packFCPLower x z ∈ mixedIntPoints (fcpMixedIntBilevelProgram g cStar).lowerInt) ↔
      IsFollowerFeasibleFCP {v | ∀ j, g j v ≤ 0} cStar y x z := by
  rw [Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff, mem_mixedIntPoints_iff,
    isFollowerFeasibleFCP_iff]
  constructor
  · rintro ⟨hcon, hint⟩
    dsimp only [fcpMixedIntBilevelProgram] at hcon hint
    simp only [packFCPLower_inl, packFCPLower_inr] at hcon hint
    refine ⟨fun j ↦ by simpa using hcon (.polyCon j), fun i hci ↦ ?_, fun i hci ↦ ?_,
      by linarith [hcon .noGood], fun i ↦ zero_le_and_le_one_and_int_iff.mp
        ⟨by linarith [hcon (.xNeg i)], by linarith [hcon (.xSubOne i)], hint (Sum.inl i) trivial⟩,
      zero_le_and_le_one_and_int_iff.mp
        ⟨by linarith [hcon .zNeg], by linarith [hcon .zSubOne], hint (Sum.inr ()) trivial⟩⟩
    · have h := hcon (.clueAgree i); simp only [hci, ↓reduceIte] at h; linarith
    · have h := hcon (.clueAgree i); simp only [hci, Bool.false_eq_true, ↓reduceIte] at h
      linarith
  · rintro ⟨hxQ, h1, h0, hng, hx01, hz01⟩
    have hxbounds : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := fun i ↦ by rcases hx01 i with h | h <;> simp [h]
    have hzbounds : 0 ≤ z ∧ z ≤ 1 := by rcases hz01 with h | h <;> simp [h]
    refine ⟨fun q ↦ ?_, fun v _ ↦ ?_⟩
    · cases q with
      | polyCon j => simpa [fcpMixedIntBilevelProgram] using hxQ j
      | xNeg i => simpa [fcpMixedIntBilevelProgram] using (hxbounds i).1
      | xSubOne i => simpa [fcpMixedIntBilevelProgram] using (hxbounds i).2
      | zNeg => simpa [fcpMixedIntBilevelProgram] using hzbounds.1
      | zSubOne => simpa [fcpMixedIntBilevelProgram] using hzbounds.2
      | clueAgree i =>
        dsimp only [fcpMixedIntBilevelProgram]
        cases hci : cStar i with
        | false =>
          simp only [packFCPLower_inl, Bool.false_eq_true, ↓reduceIte]
          linarith [h0 i hci]
        | true =>
          simp only [packFCPLower_inl, ↓reduceIte]
          linarith [h1 i hci]
      | noGood =>
        simp only [fcpMixedIntBilevelProgram, packFCPLower_inl, packFCPLower_inr]; linarith
    · rcases v with i | ⟨⟩
      · exact (zero_le_and_le_one_and_int_iff.mpr (hx01 i)).2.2
      · exact (zero_le_and_le_one_and_int_iff.mpr hz01).2.2

/-- The mixed-integer lower reaction set of `fcpMixedIntBilevelProgram` matches
`followerOptSetFCP` on the polyhedron `{v | ∀ j, g j v ≤ 0}`. -/
theorem mem_mixedIntReactionSet_fcpMixedIntBilevelProgram_iff {l : ℕ} {ιQ : Type*}
    (g : ιQ → ((Fin l → ℝ) →ᴬ[ℝ] ℝ)) (cStar : Fin l → Bool) (y x : Fin l → ℝ) (z : ℝ) :
    packFCPLower x z ∈ Optimization.Bilevel.mixedIntReactionSet
        (fcpMixedIntBilevelProgram g cStar) y ↔
      (x, z) ∈ followerOptSetFCP {v | ∀ j, g j v ≤ 0} cStar y := by
  rw [Optimization.Bilevel.mem_mixedIntReactionSet_iff, mem_followerOptSetFCP_iff,
    ← and_assoc, mem_lowerFeasible_and_int_fcpMixedInt_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x' z' hfeas' ↦ ?_, fun h xzf' hfeas' hint' ↦ ?_⟩
  · have hp := (mem_lowerFeasible_and_int_fcpMixedInt_iff g cStar y x' z').mpr hfeas'
    exact h (packFCPLower x' z') hp.1 hp.2
  · rw [← packFCPLower_unpackFCPLower xzf'] at hfeas' hint' ⊢
    exact h _ _ ((mem_lowerFeasible_and_int_fcpMixedInt_iff g cStar y _ _).mp ⟨hfeas', hint'⟩)

/-- The mixed-integer inducible region of `fcpMixedIntBilevelProgram` matches
`IsBilevelFeasibleFCP` on the polyhedron `{v | ∀ j, g j v ≤ 0}`. -/
theorem mem_mixedIntInducibleRegion_fcpMixedIntBilevelProgram_iff {l : ℕ} {ιQ : Type*}
    (g : ιQ → ((Fin l → ℝ) →ᴬ[ℝ] ℝ)) (cStar : Fin l → Bool) (y x : Fin l → ℝ) (z : ℝ) :
    (y, packFCPLower x z) ∈ Optimization.Bilevel.mixedIntInducibleRegion
        (fcpMixedIntBilevelProgram g cStar) ↔
      IsBilevelFeasibleFCP {v | ∀ j, g j v ≤ 0} cStar y x z := by
  rw [Optimization.Bilevel.mem_mixedIntInducibleRegion_iff,
    Optimization.Bilevel.BilevelProgram.mem_constraintSet_iff,
    mem_mixedIntReactionSet_fcpMixedIntBilevelProgram_iff, isBilevelFeasibleFCP_iff]
  constructor
  · rintro ⟨⟨hup, _⟩, hyint, hopt⟩
    dsimp only [fcpMixedIntBilevelProgram] at hup hyint
    rw [mem_mixedIntPoints_iff] at hyint; simp only [packFCPLower_inr] at hup hyint
    refine ⟨by linarith [hup .zSubOne, hup .oneSubZ], fun i ↦ zero_le_and_le_one_and_int_iff.mp
      ⟨by linarith [hup (.yNeg i)], by linarith [hup (.ySubOne i)], hyint i trivial⟩, hopt⟩
  · rintro ⟨hz1, hybin, hopt⟩
    have hlow := (mem_lowerFeasible_and_int_fcpMixedInt_iff g cStar y x z).mpr hopt.1
    refine ⟨⟨fun p ↦ ?_,
      (Optimization.Bilevel.BilevelProgram.mem_lowerFeasibleSet_iff _).mp hlow.1⟩, ?_, hopt⟩
    · cases p with
      | zSubOne => simp [fcpMixedIntBilevelProgram, hz1]
      | oneSubZ => simp [fcpMixedIntBilevelProgram, hz1]
      | yNeg i => rcases hybin i with h | h <;> simp [fcpMixedIntBilevelProgram, h]
      | ySubOne i => rcases hybin i with h | h <;> simp [fcpMixedIntBilevelProgram, h]
    · rw [mem_mixedIntPoints_iff]
      exact fun i _ ↦ (zero_le_and_le_one_and_int_iff.mpr (hybin i)).2.2

/-- Optimistic mixed-integer bilevel optima of `fcpMixedIntBilevelProgram` are precisely the
bilevel-feasible triples attaining `fcpMinClues R_A I cStar`. -/
theorem isMixedIntOptimisticOptimum_fcpMixedIntBilevelProgram_iff {Inst : Type*} {l : ℕ}
    {ιQ : Type*} {R_A : Inst → (Fin l → Bool) → Prop} {I : Inst}
    (g : ιQ → ((Fin l → ℝ) →ᴬ[ℝ] ℝ)) (hQ : IsPolytopeCertRep R_A I {v | ∀ j, g j v ≤ 0})
    {cStar : Fin l → Bool} (hcStar : R_A I cStar) (y x : Fin l → ℝ) (z : ℝ) :
    Optimization.Bilevel.IsMixedIntOptimisticOptimum (fcpMixedIntBilevelProgram g cStar)
        (y, packFCPLower x z) ↔
      IsBilevelFeasibleFCP {v | ∀ j, g j v ≤ 0} cStar y x z ∧
        (∑ i : Fin l, y i) = (fcpMinClues R_A I cStar : ℝ) := by
  rw [Optimization.Bilevel.isMixedIntOptimisticOptimum_iff,
    mem_mixedIntInducibleRegion_fcpMixedIntBilevelProgram_iff]
  have hobj : ∀ y' : Fin l → ℝ, ∀ xzf',
      (fcpMixedIntBilevelProgram g cStar).base.upperObj y' xzf' = ∑ i : Fin l, y' i :=
    fun _ _ ↦ rfl
  have hle_min : ∀ y' x' z', IsBilevelFeasibleFCP {v | ∀ j, g j v ≤ 0} cStar y' x' z' →
      (fcpMinClues R_A I cStar : ℝ) ≤ ∑ i : Fin l, y' i := fun y' x' z' hbil ↦ by
    obtain ⟨m, hm⟩ := sum_eq_card_of_binary hbil.2.1; rw [hm]
    exact_mod_cast fcpMinClues_le_of_isFCPYes
      ((fcp_bilevel_exactness hQ hcStar m).mpr ⟨y', x', z', hbil, hm.le⟩)
  rw [hobj]
  constructor
  · rintro ⟨hbil, hopt⟩; refine ⟨hbil, le_antisymm ?_ (hle_min y x z hbil)⟩
    obtain ⟨yStar, xStar, hbilStar, hsumStar⟩ := exists_isBilevelFeasibleFCP_optVal hQ hcStar
    have hle := hopt _ ((mem_mixedIntInducibleRegion_fcpMixedIntBilevelProgram_iff g cStar
      yStar xStar 1).mpr hbilStar)
    rw [hobj] at hle; exact hle.trans_eq hsumStar
  · rintro ⟨hbil, hsum⟩; refine ⟨hbil, fun ⟨y', xzf'⟩ hw ↦ ?_⟩
    rw [← packFCPLower_unpackFCPLower xzf'] at hw; rw [hsum, hobj]
    exact hle_min _ _ _
      ((mem_mixedIntInducibleRegion_fcpMixedIntBilevelProgram_iff g cStar _ _ _).mp hw)

/-- Continuous affine functionals defining `A.halfspacePolyhedron b`. -/
def halfspaceAffineMap {ιQ n : Type*} [Fintype n] (A : Matrix ιQ n ℝ) (b : ιQ → ℝ) (i : ιQ) :
    (n → ℝ) →ᴬ[ℝ] ℝ where
  toFun x := A.mulVec x i - b i
  linear := LinearMap.proj i ∘ₗ A.mulVecLin
  map_vadd' p v := by
    simp only [vadd_eq_add, LinearMap.coe_comp, LinearMap.coe_proj, Function.comp_apply,
      Matrix.mulVecLin_apply, Function.eval]
    rw [Matrix.mulVec_add]; simp only [Pi.add_apply]; ring
  cont := by
    let ℓ : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, A i j • ContinuousLinearMap.proj j
    have hℓ : (fun x : n → ℝ ↦ A.mulVec x i - b i) = fun x ↦ ℓ x - b i := by
      ext x; simp [ℓ, Matrix.mulVec, dotProduct]
    rw [hℓ]; exact ℓ.continuous.sub continuous_const

@[simp] theorem halfspaceAffineMap_apply {ιQ n : Type*} [Fintype n]
    (A : Matrix ιQ n ℝ) (b : ιQ → ℝ) (i : ιQ) (x : n → ℝ) :
    halfspaceAffineMap A b i x = A.mulVec x i - b i := by rfl

/-- The affine sublevel set of `halfspaceAffineMap A b` equals `A.halfspacePolyhedron b`. -/
theorem halfspacePolyhedron_eq_setOf_halfspaceAffineMap {ιQ n : Type*} [Fintype n]
    (A : Matrix ιQ n ℝ) (b : ιQ → ℝ) :
    {x : n → ℝ | ∀ i, halfspaceAffineMap A b i x ≤ 0} = A.halfspacePolyhedron b := by
  ext x; simp [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]

/-- `MixedIntBilevelProgram` specialization for `A.halfspacePolyhedron b`. -/
noncomputable def fcpHalfspaceMixedIntBilevelProgram {l : ℕ} {ιQ : Type*}
    (A : Matrix ιQ (Fin l) ℝ) (b : ιQ → ℝ) (cStar : Fin l → Bool) :
    Optimization.Bilevel.MixedIntBilevelProgram (Fin l) (Fin l ⊕ Unit)
      (FCPUpperConIdx l) (FCPLowerConIdx l ιQ) :=
  fcpMixedIntBilevelProgram (halfspaceAffineMap A b) cStar

theorem fcpHalfspaceMixedIntBilevelProgram_def {l : ℕ} {ιQ : Type*}
    (A : Matrix ιQ (Fin l) ℝ) (b : ιQ → ℝ) (cStar : Fin l → Bool) :
    fcpHalfspaceMixedIntBilevelProgram A b cStar =
      fcpMixedIntBilevelProgram (halfspaceAffineMap A b) cStar := by rfl

/-- The mixed-integer lower reaction set of `fcpHalfspaceMixedIntBilevelProgram` coincides with
`followerOptSetFCP` on `A.halfspacePolyhedron b`. -/
theorem mem_mixedIntReactionSet_fcpHalfspaceMixedInt_iff {l : ℕ} {ιQ : Type*}
    (A : Matrix ιQ (Fin l) ℝ) (b : ιQ → ℝ) (cStar : Fin l → Bool) (y x : Fin l → ℝ) (z : ℝ) :
    packFCPLower x z ∈ Optimization.Bilevel.mixedIntReactionSet
        (fcpHalfspaceMixedIntBilevelProgram A b cStar) y ↔
      (x, z) ∈ followerOptSetFCP (A.halfspacePolyhedron b) cStar y := by
  rw [fcpHalfspaceMixedIntBilevelProgram_def,
    mem_mixedIntReactionSet_fcpMixedIntBilevelProgram_iff,
    halfspacePolyhedron_eq_setOf_halfspaceAffineMap]

/-- The mixed-integer inducible region of `fcpHalfspaceMixedIntBilevelProgram` coincides with
`IsBilevelFeasibleFCP` on `A.halfspacePolyhedron b`. -/
theorem mem_mixedIntInducibleRegion_fcpHalfspaceMixedInt_iff {l : ℕ} {ιQ : Type*}
    (A : Matrix ιQ (Fin l) ℝ) (b : ιQ → ℝ) (cStar : Fin l → Bool) (y x : Fin l → ℝ) (z : ℝ) :
    (y, packFCPLower x z) ∈ Optimization.Bilevel.mixedIntInducibleRegion
        (fcpHalfspaceMixedIntBilevelProgram A b cStar) ↔
      IsBilevelFeasibleFCP (A.halfspacePolyhedron b) cStar y x z := by
  rw [fcpHalfspaceMixedIntBilevelProgram_def,
    mem_mixedIntInducibleRegion_fcpMixedIntBilevelProgram_iff,
    halfspacePolyhedron_eq_setOf_halfspaceAffineMap]

end Papers.arxiv_2305_01697
