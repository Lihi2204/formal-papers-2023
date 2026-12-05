module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián C. Cano, Carlos A. Di Prisco,
   "Topological games in Ramsey spaces", arXiv:2305.09611 (v2),
   https://arxiv.org/abs/2305.09611v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.StrictFinitization
public import Papers.arxiv_2305_09611.AbstractKastanasGame
public import Papers.arxiv_2305_09611.TopologicalRamseyMetric

/-!
# Selective Axiomatized Topological Ramsey Spaces and the Abstract Kastanas Theorem

Formalizes diagonalizations, selective axiomatized topological Ramsey spaces, the Matet-style
game lemma, the characterization of Player II winning strategies, and the Abstract Kastanas
Theorem under standard Lean axioms. Also proves a non-vacuity witness for selective axiomatized
topological Ramsey spaces with strict finitization, together with the counterexample showing that
the canonical Ellentuck space `Descriptive.InfSubNat` is not selective under the paper's literal
diagonalization definition.

## Main declarations

- `Papers.arxiv_2305_09611.IsDiagonalization`, `isDiagonalization_iff_forall_add`,
  `IsSelective`, `isSelective_iff`
- `Papers.arxiv_2305_09611.exists_selective_topologicalRamseySpace`
- `Papers.arxiv_2305_09611.isDiagonalization_le_all`,
  `not_isSelective_of_antitone_no_lowerBound`, `not_isSelective_infSubNat`
- `Papers.arxiv_2305_09611.game_lemma`
- `Papers.arxiv_2305_09611.strategy_II_of_game_lemma`, `strategy_II`
- `Papers.arxiv_2305_09611.abstract_kastanas_of_game_lemma`, `abstract_kastanas_theorem`

## Source correspondence

- `Topological_games_in_Ramsey_spaces__final_version_.tex`
  (`arXiv:2305.09611v2`), Section 5.2 (lines 960–1199):
  - Definition 5.3: `IsDiagonalization`
  - Definition 5.4: `IsSelective`
  - Lemma 5.5: `game_lemma`
  - Proposition 5.6: `strategy_II`
  - Theorem 5.7: `abstract_kastanas_theorem`
- Non-vacuity and counterexample for Definitions 5.3–5.4:
  `exists_selective_topologicalRamseySpace`, `isDiagonalization_le_all`,
  `not_isSelective_of_antitone_no_lowerBound`, `not_isSelective_infSubNat`.
-/

public section

namespace Papers.arxiv_2305_09611

open _root_.Descriptive PaperLib.SetTheory.Ramsey
  PaperLib.SetTheory.Ramsey.TopologicalRamseySpace Set

universe u v

variable {R : Type u} {AR : Type v}

/-! ### Diagonalizations and Selective Axiomatized Topological Ramsey Spaces -/

section SelectiveDefs

variable [Preorder R] [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR]

/-- An approximation lies in `approxRestrict a B` iff it extends `a` and `[b, B]` is nonempty. -/
lemma mem_approxRestrict_iff_matSet_nonempty {a b : AR} {B : R} :
    b ∈ approxRestrict a B ↔ IsInitSegAR R a b ∧ (matSet b B).Nonempty := by
  rw [mem_approxRestrict_iff, depth_lt_top_iff_matSet_nonempty]

/-- `approxRestrict a B` is the union of the approximation images `approxImage n a B` for
`n ≥ lengthAR R a`. -/
lemma mem_approxRestrict_iff_exists_approxImage {a b : AR} {B : R} :
    b ∈ approxRestrict a B ↔ ∃ n ≥ lengthAR R a, b ∈ approxImage n a B := by
  rw [mem_approxRestrict_iff_matSet_nonempty]
  constructor
  · rintro ⟨hab, D, hD⟩
    refine ⟨lengthAR R b, hab.lengthAR_le, mem_approxImage_iff.mpr ⟨D,
      matSet_subset_matSet_of_isInitSegAR hab le_rfl hD,
      (mem_matSet_iff_le_and_approx_lengthAR.mp hD).2⟩⟩
  · rintro ⟨n, hn, hmem⟩
    obtain ⟨D, hD, rfl⟩ := mem_approxImage_iff.mp hmem
    have hDa := (mem_matSet_iff_le_and_approx_lengthAR.mp hD).2
    refine ⟨isInitSegAR_iff.mpr ⟨lengthAR R a, n, D, hn, hDa, rfl⟩, D,
      mem_matSet_iff_le_and_approx_lengthAR.mpr
        ⟨(mem_matSet_iff_le_and_approx_lengthAR.mp hD).1, by rw [lengthAR_approx]⟩⟩

/-- An object `D_inf ∈ [a, B]` is a diagonalization of a sequence `D : ℕ → R` relative to `[a, B]`
if for every `b ∈ approxRestrict a D_inf`, `[b, D_inf]` is nonempty and contained in
`[b, D n_b]` where `n_b = (depth B b - depth B a).toNat`. -/
def IsDiagonalization (a : AR) (B : R) (D : ℕ → R) (D_inf : R) : Prop :=
  D_inf ∈ matSet a B ∧
    ∀ b ∈ approxRestrict a D_inf,
      (matSet b D_inf).Nonempty ∧
      matSet b D_inf ⊆ matSet b (D (depth B b - depth B a).toNat)

/-- Definitional unfolding of `IsDiagonalization`. -/
lemma isDiagonalization_def (a : AR) (B : R) (D : ℕ → R) (D_inf : R) :
    IsDiagonalization a B D D_inf =
      (D_inf ∈ matSet a B ∧
        ∀ b ∈ approxRestrict a D_inf,
          (matSet b D_inf).Nonempty ∧
          matSet b D_inf ⊆ matSet b (D (depth B b - depth B a).toNat)) := by rfl

/-- Characterization of `IsDiagonalization`. -/
@[simp, grind =] lemma isDiagonalization_iff {a : AR} {B : R} {D : ℕ → R} {D_inf : R} :
    IsDiagonalization a B D D_inf ↔
      D_inf ∈ matSet a B ∧
        ∀ b ∈ approxRestrict a D_inf,
          (matSet b D_inf).Nonempty ∧
          matSet b D_inf ⊆ matSet b (D (depth B b - depth B a).toNat) := by rfl

/-- Equivalent formulation of `IsDiagonalization` using the natural-number depth difference `k`
with `depth B b = depth B a + k`. -/
theorem isDiagonalization_iff_forall_add {a : AR} {B : R} {D : ℕ → R} {D_inf : R} :
    IsDiagonalization a B D D_inf ↔
      D_inf ∈ matSet a B ∧
        ∀ (b : AR) (k : ℕ), b ∈ approxRestrict a D_inf →
          depth B b = depth B a + (k : ℕ∞) →
          (matSet b D_inf).Nonempty ∧ matSet b D_inf ⊆ matSet b (D k) := by
  rw [isDiagonalization_iff]
  refine and_congr_right fun hD_inf ↦ ⟨fun h b k hb hadd ↦ ?_, fun h b hb ↦ ?_⟩
  · have hda : depth B a < ⊤ := depth_lt_top_iff_matSet_nonempty.mpr ⟨D_inf, hD_inf⟩
    obtain ⟨da, hda_eq⟩ := ENat.ne_top_iff_exists.mp hda.ne
    have hsub : (depth B b - depth B a).toNat = k := by
      rw [hadd, ← hda_eq, ← Nat.cast_add, ← ENat.natCast_sub, ENat.toNat_natCast]
      omega
    simpa only [hsub] using h b hb
  · have hda : depth B a < ⊤ := depth_lt_top_iff_matSet_nonempty.mpr ⟨D_inf, hD_inf⟩
    obtain ⟨hab, X, hX⟩ := mem_approxRestrict_iff_matSet_nonempty.mp hb
    have hdb : depth B b < ⊤ := depth_lt_top_iff_matSet_nonempty.mpr
      ⟨X, matSet_mono_right b (mem_matSet_iff_le_and_approx_lengthAR.mp hD_inf).1 hX⟩
    obtain ⟨da, hda_eq⟩ := ENat.ne_top_iff_exists.mp hda.ne
    obtain ⟨db, hdb_eq⟩ := ENat.ne_top_iff_exists.mp hdb.ne
    have hle : da ≤ db := by
      have hmono := depth_mono_initSeg (B := B) hab
      rw [← hda_eq, ← hdb_eq, Nat.cast_le] at hmono
      exact hmono
    have hsub : (depth B b - depth B a).toNat = db - da := by
      rw [← hdb_eq, ← hda_eq, ← ENat.natCast_sub, ENat.toNat_natCast]
    rw [hsub]
    refine h b (db - da) hb ?_
    rw [← hdb_eq, ← hda_eq, ← Nat.cast_add, Nat.add_sub_of_le hle]

end SelectiveDefs

/-- An axiomatized topological Ramsey space is selective if every decreasing sequence in any
nonempty basic open set `[a, B]` admits a diagonalization in `[a, B]`. -/
class IsSelective (R : Type u) (AR : outParam (Type v))
    [Preorder R] [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR] : Prop where
  /-- Every antitone sequence in a nonempty `[a, B]` has a diagonalization in `[a, B]`. -/
  exists_diagonalization :
    ∀ {a : AR} {B : R} (D : ℕ → R),
      (matSet a B).Nonempty →
      (∀ n : ℕ, D n ∈ matSet a B) →
      (∀ n : ℕ, D (n + 1) ≤ D n) →
      ∃ D_inf ∈ matSet a B, IsDiagonalization a B D D_inf

/-- Characterization of `IsSelective`. -/
lemma isSelective_iff [Preorder R] [TopologicalSpace R] [Preorder AR]
    [TopologicalRamseySpace R AR] :
    IsSelective R AR ↔
      ∀ {a : AR} {B : R} (D : ℕ → R),
        (matSet a B).Nonempty →
        (∀ n : ℕ, D n ∈ matSet a B) →
        (∀ n : ℕ, D (n + 1) ≤ D n) →
        ∃ D_inf ∈ matSet a B, IsDiagonalization a B D D_inf :=
  ⟨fun h ↦ h.exists_diagonalization, fun h ↦ ⟨h⟩⟩

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness: `boolTopologicalRamseySpace` satisfies both `HasStrictFinitization` and
`IsSelective` under standard Lean axioms. -/
theorem exists_selective_topologicalRamseySpace :
    ∃ (pR : Preorder Bool) (pAR : Preorder (Option (ℕ × Bool)))
      (_ : @TopologicalRamseySpace Bool (Option (ℕ × Bool)) pR inferInstance pAR),
      HasStrictFinitization Bool (Option (ℕ × Bool)) ∧
      IsSelective Bool (Option (ℕ × Bool)) := by
  let pR : Preorder Bool := eqPreorder Bool
  let pAR : Preorder (Option (ℕ × Bool)) := eqPreorder (Option (ℕ × Bool))
  let inst : @TopologicalRamseySpace Bool (Option (ℕ × Bool)) pR inferInstance pAR :=
    boolTopologicalRamseySpace
  refine ⟨pR, pAR, inst, ?_, ?_⟩
  · refine ⟨fun {a b c} hab hbc ↦ ?_⟩
    have hEq : b = c := (eqPreorder_le_iff b c).mp hbc
    exact ⟨a, hEq ▸ hab, le_rfl⟩
  · refine ⟨fun {a B} D hne hD _ ↦ ?_⟩
    obtain ⟨X, hX⟩ := hne
    have hXB : X = B := (eqPreorder_le_iff X B).mp (mem_matSet_iff_le_and_approx_lengthAR.mp hX).1
    have hB : B ∈ matSet a B := hXB ▸ hX
    refine ⟨B, hB, isDiagonalization_iff.mpr ⟨hB, fun b hb ↦ ?_⟩⟩
    have hDn : D (depth B b - depth B a).toNat = B :=
      (eqPreorder_le_iff _ B).mp (mem_matSet_iff_le_and_approx_lengthAR.mp (hD _)).1
    refine ⟨depth_lt_top_iff_matSet_nonempty.mp (mem_approxRestrict_iff.mp hb).2, ?_⟩
    rw [hDn]

/-! ### Counterexample: Failure of Selectivity on the Ellentuck Space `InfSubNat` -/

section Disproof

variable [Preorder R] [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR]
  [HasStrictFinitization R AR]

/-- Under strict finitization, any diagonalization `D_inf` of an antitone sequence `D` is a common
lower bound of `D`. -/
theorem isDiagonalization_le_all {a : AR} {B : R} {D : ℕ → R} {D_inf : R}
    (hanti : ∀ n : ℕ, D (n + 1) ≤ D n) (hdiag : IsDiagonalization a B D D_inf) :
    ∀ n : ℕ, D_inf ≤ D n := by
  obtain ⟨hD_inf, hsub⟩ := isDiagonalization_iff.mp hdiag
  obtain ⟨hD_le_B, hD_ap⟩ := mem_matSet_iff_le_and_approx_lengthAR.mp hD_inf
  have hda_lt : depth B a < ⊤ := depth_lt_top_iff_matSet_nonempty.mpr ⟨D_inf, hD_inf⟩
  obtain ⟨d₀, hd₀⟩ := ENat.ne_top_iff_exists.mp hda_lt.ne
  have hlen_a : lengthAR R a ≤ d₀ := by
    have h := lengthAR_le_depth B a
    rw [← hd₀, Nat.cast_le] at h
    exact h
  intro n
  let b : AR := approx (d₀ + n) D_inf
  have hinit : IsInitSegAR R a b :=
    isInitSegAR_iff.mpr ⟨lengthAR R a, d₀ + n, D_inf, by omega, hD_ap, rfl⟩
  have hD_mem_b : D_inf ∈ matSet b D_inf :=
    mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_rfl, by rw [lengthAR_approx]⟩
  have hb_res : b ∈ approxRestrict a D_inf :=
    mem_approxRestrict_iff_matSet_nonempty.mpr ⟨hinit, D_inf, hD_mem_b⟩
  have hD_in_Dn : D_inf ∈ matSet b (D (depth B b - depth B a).toNat) :=
    (hsub b hb_res).2 hD_mem_b
  have hD_le_Dn : D_inf ≤ D (depth B b - depth B a).toNat :=
    (mem_matSet_iff_le_and_approx_lengthAR.mp hD_in_Dn).1
  have hdb_lt : depth B b < ⊤ := depth_lt_top_iff_matSet_nonempty.mpr
    ⟨D_inf, matSet_mono_right b hD_le_B hD_mem_b⟩
  obtain ⟨d₁, hd₁⟩ := ENat.ne_top_iff_exists.mp hdb_lt.ne
  have hlen_b : d₀ + n ≤ d₁ := by
    have h := lengthAR_le_depth B b
    rw [lengthAR_approx, ← hd₁, Nat.cast_le] at h
    exact h
  have hdiff : n ≤ (depth B b - depth B a).toNat := by
    rw [← hd₁, ← hd₀, ← ENat.natCast_sub, ENat.toNat_natCast]
    omega
  exact le_trans hD_le_Dn (antitone_nat_of_succ_le hanti hdiff)

/-- Any topological Ramsey space with strict finitization admitting an antitone sequence in some
nonempty `[a, B]` with no common lower bound in `R` is not selective. -/
theorem not_isSelective_of_antitone_no_lowerBound {a : AR} {B : R} {D : ℕ → R}
    (hne : (matSet a B).Nonempty) (hD : ∀ n : ℕ, D n ∈ matSet a B)
    (hanti : ∀ n : ℕ, D (n + 1) ≤ D n) (hno : ∀ X : R, ∃ n : ℕ, ¬ X ≤ D n) :
    ¬ IsSelective R AR := by
  intro hsel
  obtain ⟨D_inf, -, hdiag⟩ := hsel.exists_diagonalization D hne hD hanti
  obtain ⟨n, hn⟩ := hno D_inf
  exact hn (isDiagonalization_le_all hanti hdiag n)

end Disproof

/-- Disproof: the canonical Ellentuck space `Descriptive.InfSubNat` is not selective under the
literal diagonalization definition. -/
theorem not_isSelective_infSubNat : ¬ IsSelective InfSubNat (Finset ℕ) := by
  refine not_isSelective_of_antitone_no_lowerBound
    (a := (∅ : Finset ℕ)) (B := InfSubNat.univ) (D := InfSubNat.Ici) ?_ ?_ ?_ ?_
  · refine ⟨InfSubNat.univ, mem_matSet_iff.mpr ⟨le_rfl, 0, ?_⟩⟩
    rw [approx_infSubNat]
    exact Finset.card_eq_zero.mp (InfSubNat.card_initialFinset _ 0)
  · intro n
    refine mem_matSet_iff.mpr ⟨InfSubNat.le_iff_subset.mpr (Set.subset_univ _), 0, ?_⟩
    rw [approx_infSubNat]
    exact Finset.card_eq_zero.mp (InfSubNat.card_initialFinset _ 0)
  · intro n
    exact InfSubNat.le_iff_subset.mpr (Set.Ici_subset_Ici.mpr (Nat.le_succ n))
  · intro X
    obtain ⟨x, hx⟩ := X.nonempty
    refine ⟨x + 1, fun hle ↦ ?_⟩
    have hx' : x + 1 ≤ x := InfSubNat.mem_Ici.mp ((InfSubNat.le_iff_subset.mp hle) hx)
    omega

/-! ### Matet-Style Game Lemma for Selective Spaces -/

private lemma foldl_le_of_step {α : Type*} [Preorder R] (step : R → α → R)
    (hstep : ∀ D p, step D p ≤ D) (l : List α) (D : R) : l.foldl step D ≤ D := by
  induction l generalizing D with
  | nil => exact le_rfl
  | cons p l ih => exact le_trans (ih (step D p)) (hstep D p)

private lemma foldl_mem_of_step {α : Type*} (S : Set R) (step : R → α → R)
    (hstep : ∀ D ∈ S, ∀ p, step D p ∈ S) (l : List α) {D : R} (hD : D ∈ S) :
    l.foldl step D ∈ S := by
  induction l generalizing D with
  | nil => exact hD
  | cons p l ih => exact ih (hstep D hD p)

section GameLemma

variable [Preorder R] [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR]
  [HasStrictFinitization R AR]

/-- Matet-style diagonalization lemma on a selective axiomatized topological Ramsey space with
strict finitization: given `a ⊑ B` and `f, g` with `a ⊏ f A`, `|f A| = |a| + 1`, and
`g A ∈ [f A, A]` on `[a, B]`, there exists `E ∈ [a, B]` such that every `q ∈ r_{|a|+1} '' [a, E]`
admits some `A ∈ [a, B]` with `f A = q` and `∅ ≠ [q, E] ⊆ [q, g A]`. -/
theorem game_lemma [IsSelective R AR] {a : AR} {B : R}
    (haB : approx (lengthAR R a) B = a) (f : R → AR) (g : R → R)
    (hf_seg : ∀ A ∈ matSet a B, IsStrictInitSegAR R a (f A))
    (hf_len : ∀ A ∈ matSet a B, lengthAR R (f A) = lengthAR R a + 1)
    (hg : ∀ A ∈ matSet a B, g A ∈ matSet (f A) A) :
    ∃ E ∈ matSet a B, ∀ q ∈ approxImage (lengthAR R a + 1) a E,
      ∃ A ∈ matSet a B, f A = q ∧ (matSet q E).Nonempty ∧ matSet q E ⊆ matSet q (g A) := by
  classical
  have hB_mem : B ∈ matSet a B := mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_rfl, haB⟩
  have hdepth_a : depth B a = (lengthAR R a : ℕ∞) := by
    simpa only [haB] using depth_approx_self (lengthAR R a) B
  let W (p : AR) : Set R :=
    {D ∈ matSet a B | ∃ A ∈ matSet a B, g A = D ∧ f A = p}
  let Γ (n : ℕ) : Set AR :=
    {p ∈ approxImage (lengthAR R a + 1) a B | depth B p = ((lengthAR R a + n : ℕ) : ℕ∞)}
  have hΓ_fin (n : ℕ) : (Γ n).Finite :=
    (finite_depth_eq B (lengthAR R a + n)).subset fun _ hp ↦ hp.2
  let L (n : ℕ) : List AR := (hΓ_fin n).toFinset.toList
  have hL_mem (n : ℕ) (p : AR) : p ∈ L n ↔ p ∈ Γ n := by
    simp only [L, Finset.mem_toList, Set.Finite.mem_toFinset]
  let stepOne (D : R) (p : AR) : R :=
    if h : (W p ∩ matSet a D).Nonempty then Classical.choose h else D
  have hstep_le (D : R) (p : AR) : stepOne D p ≤ D := by
    dsimp only [stepOne]
    split_ifs with h
    · exact (mem_matSet_iff_le_and_approx_lengthAR.mp (Classical.choose_spec h).2).1
    · exact le_rfl
  have hstep_mem (D : R) (hD : D ∈ matSet a B) (p : AR) : stepOne D p ∈ matSet a B := by
    dsimp only [stepOne]
    split_ifs with h
    · exact (Classical.choose_spec h).1.1
    · exact hD
  have hstep_W (D : R) (p : AR) (h : (W p ∩ matSet a D).Nonempty) : stepOne D p ∈ W p := by
    simp only [stepOne, h, ↓reduceDIte]
    exact (Classical.choose_spec h).1
  let D : ℕ → R := Nat.rec B fun n prev ↦ (L (n + 1)).foldl stepOne prev
  have hD_mem (n : ℕ) : D n ∈ matSet a B := by
    induction n with
    | zero => exact hB_mem
    | succ n ih => exact foldl_mem_of_step (matSet a B) stepOne hstep_mem (L (n + 1)) ih
  have hD_anti (n : ℕ) : D (n + 1) ≤ D n :=
    foldl_le_of_step stepOne hstep_le (L (n + 1)) (D n)
  let splitL (n : ℕ) (p : AR) (hp : p ∈ Γ (n + 1)) :
      {lr : List AR × List AR // L (n + 1) = lr.1 ++ p :: lr.2} :=
    let hex := List.append_of_mem ((hL_mem (n + 1) p).mpr hp)
    let l₁ := Classical.choose hex
    let h₁ := Classical.choose_spec hex
    ⟨(l₁, Classical.choose h₁), Classical.choose_spec h₁⟩
  let predObj (n : ℕ) (p : AR) (hp : p ∈ Γ (n + 1)) : R :=
    (splitL n p hp).1.1.foldl stepOne (D n)
  let succObj (n : ℕ) (p : AR) (hp : p ∈ Γ (n + 1)) : R :=
    stepOne (predObj n p hp) p
  have hD_le_succ (n : ℕ) (p : AR) (hp : p ∈ Γ (n + 1)) :
      D (n + 1) ≤ succObj n p hp := by
    change (L (n + 1)).foldl stepOne (D n) ≤ _
    rw [(splitL n p hp).2, List.foldl_append, List.foldl_cons]
    exact foldl_le_of_step stepOne hstep_le _ _
  have hsucc_le_pred (n : ℕ) (p : AR) (hp : p ∈ Γ (n + 1)) :
      succObj n p hp ≤ predObj n p hp := hstep_le _ _
  obtain ⟨D_inf, -, hdiag⟩ :=
    IsSelective.exists_diagonalization D ⟨B, hB_mem⟩ hD_mem hD_anti
  have hD_inf_mem : D_inf ∈ matSet a B := (isDiagonalization_iff.mp hdiag).1
  have hdepth_D_inf : depth D_inf a = (lengthAR R a : ℕ∞) := by
    simpa only [(mem_matSet_iff_le_and_approx_lengthAR.mp hD_inf_mem).2] using
      depth_approx_self (lengthAR R a) D_inf
  let O : Set AR :=
    {p : AR | ∃ (n : ℕ) (hp : p ∈ Γ (n + 1)), (W p ∩ matSet a (predObj n p hp)).Nonempty}
  obtain ⟨E, hE_ap, hE_pigeon⟩ :=
    exists_mem_approxSet_pigeonhole_approx_succ (B := D_inf) (a := a) O hdepth_D_inf
  have hE_D_inf : E ∈ matSet a D_inf := by
    rw [← (mem_matSet_iff_le_and_approx_lengthAR.mp hD_inf_mem).2, ← approxSet_def]
    exact hE_ap
  have hE_B : E ∈ matSet a B :=
    matSet_mono_right a (mem_matSet_iff_le_and_approx_lengthAR.mp hD_inf_mem).1 hE_D_inf
  have hdepth_pos {q : AR} (hq : q ∈ approxImage (lengthAR R a + 1) a E) :
      ∃ n : ℕ, q ∈ Γ (n + 1) ∧ q ∈ approxRestrict a D_inf ∧
        (matSet q E).Nonempty ∧ matSet q E ⊆ matSet q (D (n + 1)) := by
    obtain ⟨C, hCE, rfl⟩ := mem_approxImage_iff.mp hq
    have hCE' := mem_matSet_iff_le_and_approx_lengthAR.mp hCE
    have hq_seg : IsStrictInitSegAR R a (approx (lengthAR R a + 1) C) :=
      isStrictInitSegAR_iff_exists_lt.mpr
        ⟨lengthAR R a, lengthAR R a + 1, C, Nat.lt_succ_self _, hCE'.2, rfl⟩
    have hC_qE : C ∈ matSet (approx (lengthAR R a + 1) C) E :=
      mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨hCE'.1, by rw [lengthAR_approx]⟩
    have hC_qD : C ∈ matSet (approx (lengthAR R a + 1) C) D_inf :=
      matSet_mono_right _ (mem_matSet_iff_le_and_approx_lengthAR.mp hE_D_inf).1 hC_qE
    have hC_qB : C ∈ matSet (approx (lengthAR R a + 1) C) B :=
      matSet_mono_right _ (mem_matSet_iff_le_and_approx_lengthAR.mp hD_inf_mem).1 hC_qD
    have hdb_lt : depth B (approx (lengthAR R a + 1) C) < ⊤ :=
      depth_lt_top_iff_matSet_nonempty.mpr ⟨C, hC_qB⟩
    have hlt : depth B a < depth B (approx (lengthAR R a + 1) C) :=
      depth_lt_depth_of_isStrictInitSegAR hq_seg hdb_lt
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hdb_lt.ne
    have hlt_nat : lengthAR R a < d := by
      rw [hdepth_a, ← hd, Nat.cast_lt] at hlt
      exact hlt
    let n : ℕ := d - lengthAR R a - 1
    have hd_eq : depth B (approx (lengthAR R a + 1) C) =
        ((lengthAR R a + (n + 1) : ℕ) : ℕ∞) := by
      rw [← hd]; congr 1; omega
    have hq_res : approx (lengthAR R a + 1) C ∈ approxRestrict a D_inf :=
      mem_approxRestrict_iff_matSet_nonempty.mpr ⟨hq_seg.isInitSegAR, C, hC_qD⟩
    have hq_sub : matSet (approx (lengthAR R a + 1) C) D_inf ⊆
        matSet (approx (lengthAR R a + 1) C) (D (n + 1)) :=
      ((isDiagonalization_iff_forall_add.mp hdiag).2 _ (n + 1) hq_res
        (by rw [hd_eq, hdepth_a, Nat.cast_add])).2
    refine ⟨n, ⟨approxImage_mono_right (mem_matSet_iff_le_and_approx_lengthAR.mp hE_B).1 hq,
      hd_eq⟩, hq_res, ⟨C, hC_qE⟩,
      Subset.trans (matSet_mono_right _ (mem_matSet_iff_le_and_approx_lengthAR.mp hE_D_inf).1)
        hq_sub⟩
  have hO_all : ∀ C ∈ matSet a E, approx (lengthAR R a + 1) C ∈ O := by
    rcases hE_pigeon with hall | hnone
    · exact hall
    · exfalso
      have hgE_fE : g E ∈ matSet (f E) E := hg E hE_B
      have hfE_seg : IsStrictInitSegAR R a (f E) := hf_seg E hE_B
      have hfE_len : lengthAR R (f E) = lengthAR R a + 1 := hf_len E hE_B
      have hgE_aE : g E ∈ matSet a E :=
        matSet_subset_matSet_of_isInitSegAR hfE_seg.isInitSegAR le_rfl hgE_fE
      have hgE_ap : approx (lengthAR R a + 1) (g E) = f E := by
        rw [← hfE_len]
        exact (mem_matSet_iff_le_and_approx_lengthAR.mp hgE_fE).2
      have hfE_img : f E ∈ approxImage (lengthAR R a + 1) a E :=
        mem_approxImage_iff.mpr ⟨g E, hgE_aE, hgE_ap⟩
      obtain ⟨n, hΓ_mem, -, -, hsub⟩ := hdepth_pos hfE_img
      have hgE_W : g E ∈ W (f E) :=
        ⟨matSet_mono_right a (mem_matSet_iff_le_and_approx_lengthAR.mp hE_B).1 hgE_aE,
          E, hE_B, rfl, rfl⟩
      have hgE_pred : g E ∈ matSet a (predObj n (f E) hΓ_mem) :=
        matSet_subset_matSet_of_isInitSegAR hfE_seg.isInitSegAR
          (le_trans (hD_le_succ n (f E) hΓ_mem) (hsucc_le_pred n (f E) hΓ_mem))
          (hsub hgE_fE)
      exact hnone (g E) hgE_aE (hgE_ap.symm ▸ ⟨n, hΓ_mem, g E, hgE_W, hgE_pred⟩)
  refine ⟨E, hE_B, fun q hq ↦ ?_⟩
  obtain ⟨n, hΓ_mem, -, hq_ne, hq_sub⟩ := hdepth_pos hq
  obtain ⟨C, hCE, rfl⟩ := mem_approxImage_iff.mp hq
  obtain ⟨m, hΓ_m, hne_m⟩ := hO_all C hCE
  have hmn : m = n := by
    have heq := hΓ_m.2.symm.trans hΓ_mem.2
    have hnat : lengthAR R a + (m + 1) = lengthAR R a + (n + 1) := Nat.cast_injective heq
    omega
  subst hmn
  obtain ⟨-, A, hAB, hAg, hAf⟩ := hstep_W (predObj m _ hΓ_mem) _ hne_m
  exact ⟨A, hAB, hAf, hq_ne,
    Subset.trans hq_sub (hAg.symm ▸ matSet_mono_right _ (hD_le_succ m _ hΓ_mem))⟩

end GameLemma

/-! ### Characterization of Player II Winning Strategies and Abstract Kastanas Theorem -/

section StrategyIIAndKastanas

variable [Preorder R] [TopologicalSpace R] [Preorder AR] [TopologicalRamseySpace R AR]
  [HasStrictFinitization R AR]

private def SimGood (a : AR) (M N : R) (τ : List (R × AR × R) → R → AR × R)
    (h h_sim : List (R × AR × R)) (E : R) : Prop :=
  IsLegalAbsHistory a M h_sim ∧
  absLastApprox a h_sim = absLastApprox a h ∧
  absLastObj N h ≤ absLastObj M h_sim ∧
  E ∈ matSet (absLastApprox a h) (absLastObj N h) ∧
  ∀ q ∈ approxImage (lengthAR R (absLastApprox a h) + 1) (absLastApprox a h) E,
    ∃ A ∈ matSet (absLastApprox a h) (absLastObj N h),
      (τ h_sim A).1 = q ∧ (matSet q E).Nonempty ∧ matSet q E ⊆ matSet q (τ h_sim A).2

private noncomputable def buildSim
    (hgame : ∀ (a : AR) (B : R), approx (lengthAR R a) B = a →
      ∀ (f : R → AR) (g : R → R),
        (∀ A ∈ matSet a B, IsStrictInitSegAR R a (f A)) →
        (∀ A ∈ matSet a B, lengthAR R (f A) = lengthAR R a + 1) →
        (∀ A ∈ matSet a B, g A ∈ matSet (f A) A) →
        ∃ E ∈ matSet a B, ∀ q ∈ approxImage (lengthAR R a + 1) a E,
          ∃ A ∈ matSet a B, f A = q ∧ (matSet q E).Nonempty ∧ matSet q E ⊆ matSet q (g A))
    {a : AR} {M N : R} {τ : List (R × AR × R) → R → AR × R}
    (hτ_leg : IsLegalAbsStrategyII a M τ) (hN : N ∈ matSet a M) :
    (h : List (R × AR × R)) →
      Option {p : List (R × AR × R) × R // SimGood a M N τ h p.1 p.2}
  | [] => by
    have hτ := isLegalAbsStrategyII_iff.mp hτ_leg
    have hN' := mem_matSet_iff_le_and_approx_lengthAR.mp hN
    have hex := hgame a N hN'.2 (fun A ↦ (τ [] A).1) (fun A ↦ (τ [] A).2)
      (fun A hA ↦ by
        have h := hτ [] A (isLegalAbsHistory_nil a M)
          (by simpa only [absLastApprox_nil, absLastObj_nil] using matSet_mono_right a hN'.1 hA)
        simpa only [absLastApprox_nil] using h.1)
      (fun A hA ↦ by
        have h := hτ [] A (isLegalAbsHistory_nil a M)
          (by simpa only [absLastApprox_nil, absLastObj_nil] using matSet_mono_right a hN'.1 hA)
        simpa only [absLastApprox_nil] using h.2.1)
      (fun A hA ↦
        (hτ [] A (isLegalAbsHistory_nil a M)
          (by simpa only [absLastApprox_nil, absLastObj_nil] using matSet_mono_right a hN'.1 hA)
          ).2.2)
    refine some ⟨([], Classical.choose hex), ?_⟩
    simp only [SimGood, absLastApprox_nil, absLastObj_nil]
    exact ⟨isLegalAbsHistory_nil a M, trivial, hN'.1, (Classical.choose_spec hex).1,
      (Classical.choose_spec hex).2⟩
  | (E_in, a', B') :: h => by
    classical
    exact match buildSim hgame hτ_leg hN h with
    | none => none
    | some ⟨(h_sim, E), hgood⟩ =>
      if hcond :
          E_in = E ∧ IsStrictInitSegAR R (absLastApprox a h) a' ∧
            lengthAR R a' = lengthAR R (absLastApprox a h) + 1 ∧ B' ∈ matSet a' E then
        let hτ := isLegalAbsStrategyII_iff.mp hτ_leg
        let hB'_ap : approx (lengthAR R a') B' = a' :=
          (mem_matSet_iff_le_and_approx_lengthAR.mp hcond.2.2.2).2
        let ha'_img : a' ∈ approxImage (lengthAR R (absLastApprox a h) + 1)
            (absLastApprox a h) E :=
          mem_approxImage_iff.mpr ⟨B',
            matSet_subset_matSet_of_isInitSegAR hcond.2.1.isInitSegAR le_rfl hcond.2.2.2,
            hcond.2.2.1 ▸ hB'_ap⟩
        let hexA := hgood.2.2.2.2 a' ha'_img
        let A_sim : R := Classical.choose hexA
        let hA_spec := Classical.choose_spec hexA
        let B_sim : R := (τ h_sim A_sim).2
        let h_sim' : List (R × AR × R) := (A_sim, a', B_sim) :: h_sim
        let hA_sim_M : A_sim ∈ matSet (absLastApprox a h_sim) (absLastObj M h_sim) :=
          hgood.2.1.symm ▸ matSet_mono_right _ hgood.2.2.1 hA_spec.1
        let hτ_step := hτ h_sim A_sim hgood.1 hA_sim_M
        let hleg' : IsLegalAbsHistory a M h_sim' :=
          (isLegalAbsHistory_cons a M _ _ _ _).mpr
            ⟨hgood.1, hA_sim_M, hA_spec.2.1 ▸ hτ_step.1, hA_spec.2.1 ▸ hτ_step.2.1,
              hA_spec.2.1 ▸ hτ_step.2.2⟩
        let hB'_le : B' ≤ B_sim :=
          (mem_matSet_iff_le_and_approx_lengthAR.mp (hA_spec.2.2.2 hcond.2.2.2)).1
        let hexE := hgame a' B' hB'_ap (fun A ↦ (τ h_sim' A).1) (fun A ↦ (τ h_sim' A).2)
          (fun A hA ↦ by
            have h' := hτ h_sim' A hleg'
              (by simpa only [h_sim', absLastApprox_cons, absLastObj_cons] using
                matSet_mono_right a' hB'_le hA)
            simpa only [h_sim', absLastApprox_cons] using h'.1)
          (fun A hA ↦ by
            have h' := hτ h_sim' A hleg'
              (by simpa only [h_sim', absLastApprox_cons, absLastObj_cons] using
                matSet_mono_right a' hB'_le hA)
            simpa only [h_sim', absLastApprox_cons] using h'.2.1)
          (fun A hA ↦
            (hτ h_sim' A hleg'
              (by simpa only [h_sim', absLastApprox_cons, absLastObj_cons] using
                matSet_mono_right a' hB'_le hA)).2.2)
        some ⟨(h_sim', Classical.choose hexE), by
          simp only [SimGood, h_sim', absLastApprox_cons, absLastObj_cons]
          exact ⟨hleg', trivial, hB'_le, (Classical.choose_spec hexE).1,
            (Classical.choose_spec hexE).2⟩⟩
      else none

omit [HasStrictFinitization R AR] in
private lemma buildSim_cons_some
    (hgame : ∀ (a : AR) (B : R), approx (lengthAR R a) B = a →
      ∀ (f : R → AR) (g : R → R),
        (∀ A ∈ matSet a B, IsStrictInitSegAR R a (f A)) →
        (∀ A ∈ matSet a B, lengthAR R (f A) = lengthAR R a + 1) →
        (∀ A ∈ matSet a B, g A ∈ matSet (f A) A) →
        ∃ E ∈ matSet a B, ∀ q ∈ approxImage (lengthAR R a + 1) a E,
          ∃ A ∈ matSet a B, f A = q ∧ (matSet q E).Nonempty ∧ matSet q E ⊆ matSet q (g A))
    {a : AR} {M N : R} {τ : List (R × AR × R) → R → AR × R}
    (hτ_leg : IsLegalAbsStrategyII a M τ) (hN : N ∈ matSet a M)
    {h h_sim : List (R × AR × R)} {E E_in B' : R} {a' : AR}
    {hgood : SimGood a M N τ h h_sim E}
    (hprev : buildSim hgame hτ_leg hN h = some ⟨(h_sim, E), hgood⟩)
    (hcond : E_in = E ∧ IsStrictInitSegAR R (absLastApprox a h) a' ∧
      lengthAR R a' = lengthAR R (absLastApprox a h) + 1 ∧ B' ∈ matSet a' E) :
    ∃ p, buildSim hgame hτ_leg hN ((E_in, a', B') :: h) = some p ∧
      ∃ A_sim, p.1.1 = (A_sim, a', (τ h_sim A_sim).2) :: h_sim ∧ (τ h_sim A_sim).1 = a' := by
  have ha'_img : a' ∈ approxImage (lengthAR R (absLastApprox a h) + 1) (absLastApprox a h) E :=
    mem_approxImage_iff.mpr ⟨B',
      matSet_subset_matSet_of_isInitSegAR hcond.2.1.isInitSegAR le_rfl hcond.2.2.2,
      hcond.2.2.1 ▸ (mem_matSet_iff_le_and_approx_lengthAR.mp hcond.2.2.2).2⟩
  simp only [buildSim, hprev, hcond, and_self, ↓reduceDIte]
  exact ⟨_, rfl, _, rfl, (Classical.choose_spec (hgood.2.2.2.2 a' ha'_img)).2.1⟩

/-- Characterization of Player II winning strategies in the abstract Kastanas game on any
topological Ramsey space with strict finitization satisfying the Matet-style game lemma. -/
theorem strategy_II_of_game_lemma
    (hgame : ∀ (a : AR) (B : R), approx (lengthAR R a) B = a →
      ∀ (f : R → AR) (g : R → R),
        (∀ A ∈ matSet a B, IsStrictInitSegAR R a (f A)) →
        (∀ A ∈ matSet a B, lengthAR R (f A) = lengthAR R a + 1) →
        (∀ A ∈ matSet a B, g A ∈ matSet (f A) A) →
        ∃ E ∈ matSet a B, ∀ q ∈ approxImage (lengthAR R a + 1) a E,
          ∃ A ∈ matSet a B, f A = q ∧ (matSet q E).Nonempty ∧ matSet q E ⊆ matSet q (g A))
    {X : Set R} {a : AR} {M : R} :
    PlayerIIHasWinningStrategyAbs a M X ↔
      ∀ N ∈ matSet a M, ∃ H ∈ matSet a N, Disjoint (matSet a H) X := by
  classical
  constructor
  · intro hII N hN
    obtain ⟨τ, hτ_leg, hτ_win⟩ := playerIIHasWinningStrategyAbs_iff.mp hII
    have hI_compl : PlayerIHasWinningStrategyAbs a N Xᶜ := by
      let σ (h : List (R × AR × R)) : R :=
        match buildSim hgame hτ_leg hN h with
        | some p => p.1.2
        | none => absLastObj N h
      refine playerIHasWinningStrategyAbs_iff.mpr ⟨σ, isLegalAbsStrategyI_iff.mpr fun h hh ↦ ?_,
        fun A aseq B hrun hfol ↦ ?_⟩
      · cases hsim : buildSim hgame hτ_leg hN h with
        | some p => simpa only [σ, hsim] using p.2.2.2.2.1
        | none =>
          simp only [σ, hsim]
          cases h with
          | nil =>
            simp only [absLastApprox_nil, absLastObj_nil]
            exact mem_matSet_iff_le_and_approx_lengthAR.mpr
              ⟨le_rfl, (mem_matSet_iff_le_and_approx_lengthAR.mp hN).2⟩
          | cons q t =>
            simp only [absLastApprox_cons_prod, absLastObj_cons_prod]
            exact mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_rfl,
              (mem_matSet_iff_le_and_approx_lengthAR.mp
                ((isLegalAbsHistory_cons_prod a N q t).mp hh).2.2.2.2).2⟩
      · obtain ⟨ha0, hB0, hstep⟩ := isLegalAbsRun_iff.mp hrun
        have hsome : ∀ k : ℕ, ∃ p, buildSim hgame hτ_leg hN (absPrefix A aseq B k) = some p ∧
            (k = 0 → p.1.1 = []) ∧
            (∀ m, k = m + 1 → ∃ pm, buildSim hgame hτ_leg hN (absPrefix A aseq B m) = some pm ∧
              ∃ A_sim, p.1.1 = (A_sim, aseq (m + 1), (τ pm.1.1 A_sim).2) :: pm.1.1 ∧
                (τ pm.1.1 A_sim).1 = aseq (m + 1)) := by
          intro k
          induction k with
          | zero =>
            rw [absPrefix_zero]
            exact ⟨_, rfl, fun _ ↦ rfl, fun _ h ↦ absurd h (by omega)⟩
          | succ m ih =>
            obtain ⟨pm, hpm, -, -⟩ := ih
            have hA_eq : A (m + 1) = pm.1.2 := by
              rw [(runFollowsAbsStrategyI_iff.mp hfol) m]
              simp only [σ, hpm]
            obtain ⟨-, hseg, hlen, hBm⟩ := hstep m
            have hcond : A (m + 1) = pm.1.2 ∧
                IsStrictInitSegAR R (absLastApprox a (absPrefix A aseq B m)) (aseq (m + 1)) ∧
                lengthAR R (aseq (m + 1)) =
                  lengthAR R (absLastApprox a (absPrefix A aseq B m)) + 1 ∧
                B (m + 1) ∈ matSet (aseq (m + 1)) pm.1.2 := by
              rw [absLastApprox_absPrefix ha0 m]
              exact ⟨hA_eq, hseg, hlen, hA_eq ▸ hBm⟩
            rcases pm with ⟨⟨h_sim, E⟩, hgood⟩
            obtain ⟨p', hp', A_sim, hp'_eq, hτ_eq⟩ :=
              buildSim_cons_some hgame hτ_leg hN hpm hcond
            rw [absPrefix_succ]
            refine ⟨p', hp', fun h ↦ absurd h (by omega), fun m' hm' ↦ ?_⟩
            obtain rfl : m' = m := by omega
            exact ⟨⟨(h_sim, E), hgood⟩, hpm, A_sim, hp'_eq, hτ_eq⟩
        let simAt (k : ℕ) := Classical.choose (hsome k)
        have hsimAt (k : ℕ) := Classical.choose_spec (hsome k)
        have hsim_nil : (simAt 0).1.1 = [] := (hsimAt 0).2.1 rfl
        have hsim_step (m : ℕ) :
            ∃ A_sim, (simAt (m + 1)).1.1 =
              (A_sim, aseq (m + 1), (τ (simAt m).1.1 A_sim).2) :: (simAt m).1.1 ∧
              (τ (simAt m).1.1 A_sim).1 = aseq (m + 1) := by
          obtain ⟨pm, hpm, hrest⟩ := (hsimAt (m + 1)).2.2 m rfl
          have hpm_eq : pm = simAt m := Option.some.inj (hpm.symm.trans (hsimAt m).1)
          exact hpm_eq ▸ hrest
        let A_sim : ℕ → R
          | 0 => M
          | m + 1 => Classical.choose (hsim_step m)
        let B_sim : ℕ → R
          | 0 => M
          | m + 1 => (τ (simAt m).1.1 (A_sim (m + 1))).2
        have hpref_sim (k : ℕ) : absPrefix A_sim aseq B_sim k = (simAt k).1.1 := by
          induction k with
          | zero => rw [absPrefix_zero]; exact hsim_nil.symm
          | succ m ih =>
            rw [absPrefix_succ, ih]
            exact (Classical.choose_spec (hsim_step m)).1.symm
        have hrun_sim : IsLegalAbsRun a M A_sim aseq B_sim :=
          isLegalAbsRun_of_absPrefix_legal ha0 rfl fun m ↦
            (hpref_sim (m + 1)).symm ▸ (simAt (m + 1)).2.1
        have hfol_sim : RunFollowsAbsStrategyII A_sim aseq B_sim τ :=
          runFollowsAbsStrategyII_iff.mpr fun m ↦ by
            rw [hpref_sim m]
            exact Prod.ext (Classical.choose_spec (hsim_step m)).2.symm rfl
        have hout_eq : absOutcome hrun_sim = absOutcome hrun :=
          absOutcome_eq_of_forall_approx hrun fun k ↦ absOutcome_mem_cyl hrun_sim k
        exact hout_eq ▸ hτ_win A_sim aseq B_sim hrun_sim hfol_sim
    obtain ⟨H, hHN, hHX⟩ := strategy_I.mp hI_compl
    exact ⟨H, hHN, Set.subset_compl_iff_disjoint_right.mp hHX⟩
  · intro hAvoid
    let τ : List (R × AR × R) → R → AR × R
      | [], A =>
        if h : A ∈ matSet a M then
          let H := Classical.choose (hAvoid A h)
          (approx (lengthAR R a + 1) H, H)
        else (a, A)
      | (_, a', _) :: _, A => (approx (lengthAR R a' + 1) A, A)
    refine playerIIHasWinningStrategyAbs_iff.mpr ⟨τ, isLegalAbsStrategyII_iff.mpr fun h A hh hA ↦
        ?_, fun A aseq B hrun hfol ↦ ?_⟩
    · cases h with
      | nil =>
        have hA' : A ∈ matSet a M := by simpa only [absLastApprox_nil, absLastObj_nil] using hA
        simp only [τ, hA', ↓reduceDIte, absLastApprox_nil]
        let H := Classical.choose (hAvoid A hA')
        have hH : H ∈ matSet a A := (Classical.choose_spec (hAvoid A hA')).1
        have hH' := mem_matSet_iff_le_and_approx_lengthAR.mp hH
        exact ⟨isStrictInitSegAR_iff_exists_lt.mpr
            ⟨lengthAR R a, lengthAR R a + 1, H, Nat.lt_succ_self _, hH'.2, rfl⟩,
          lengthAR_approx _ _,
          mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨hH'.1, by rw [lengthAR_approx]⟩⟩
      | cons q t =>
        rcases q with ⟨_, a', B₀⟩
        have hA' : A ∈ matSet a' B₀ := by
          simpa only [absLastApprox_cons, absLastObj_cons] using hA
        have hA'' := mem_matSet_iff_le_and_approx_lengthAR.mp hA'
        simp only [τ, absLastApprox_cons]
        exact ⟨isStrictInitSegAR_iff_exists_lt.mpr
            ⟨lengthAR R a', lengthAR R a' + 1, A, Nat.lt_succ_self _, hA''.2, rfl⟩,
          lengthAR_approx _ _,
          mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_rfl, by rw [lengthAR_approx]⟩⟩
    · obtain ⟨ha0, hB0, hstep⟩ := isLegalAbsRun_iff.mp hrun
      have hA1 : A 1 ∈ matSet a M := by simpa [ha0, hB0] using (hstep 0).1
      have hmove1 := (runFollowsAbsStrategyII_iff.mp hfol) 0
      simp only [absPrefix_zero, τ, hA1, ↓reduceDIte] at hmove1
      let H := Classical.choose (hAvoid (A 1) hA1)
      have hH_disj : Disjoint (matSet a H) X := (Classical.choose_spec (hAvoid (A 1) hA1)).2
      have hB1_eq : B 1 = H := congrArg Prod.snd hmove1
      have hseg1 : IsStrictInitSegAR R a (aseq 1) := ha0 ▸ (hstep 0).2.1
      have hout_mem : absOutcome hrun ∈ matSet a H :=
        hB1_eq ▸ matSet_subset_matSet_of_isInitSegAR hseg1.isInitSegAR le_rfl
          (absOutcome_mem_matSet hrun 1)
      exact Set.disjoint_left.mp hH_disj hout_mem

/-- Characterization of when Player II has a winning strategy in the abstract Kastanas game on a
selective axiomatized topological Ramsey space with strict finitization. -/
theorem strategy_II [IsSelective R AR] {X : Set R} {a : AR} {M : R} :
    PlayerIIHasWinningStrategyAbs a M X ↔
      ∀ N ∈ matSet a M, ∃ H ∈ matSet a N, Disjoint (matSet a H) X :=
  strategy_II_of_game_lemma (fun _ _ haB f g hf1 hf2 hg ↦ game_lemma haB f g hf1 hf2 hg)

/-- Equivalence between complete Ramseyness and determinacy of all nonempty abstract Kastanas
games on any topological Ramsey space with strict finitization satisfying the Matet-style game
lemma. -/
theorem abstract_kastanas_of_game_lemma
    (hgame : ∀ (a : AR) (B : R), approx (lengthAR R a) B = a →
      ∀ (f : R → AR) (g : R → R),
        (∀ A ∈ matSet a B, IsStrictInitSegAR R a (f A)) →
        (∀ A ∈ matSet a B, lengthAR R (f A) = lengthAR R a + 1) →
        (∀ A ∈ matSet a B, g A ∈ matSet (f A) A) →
        ∃ E ∈ matSet a B, ∀ q ∈ approxImage (lengthAR R a + 1) a E,
          ∃ A ∈ matSet a B, f A = q ∧ (matSet q E).Nonempty ∧ matSet q E ⊆ matSet q (g A))
    (X : Set R) :
    IsCompletelyRamsey X ↔ ∀ (a : AR) (A : R), (matSet a A).Nonempty → IsDeterminedAbs a A X := by
  constructor
  · intro hX a A _
    rw [isDeterminedAbs_iff]
    by_cases hII : PlayerIIHasWinningStrategyAbs a A X
    · exact Or.inr hII
    · left
      rw [strategy_II_of_game_lemma hgame] at hII
      push Not at hII
      obtain ⟨B, hBA, hB_hit⟩ := hII
      have hB_ne : (matSet a B).Nonempty :=
        ⟨B, mem_matSet_iff_le_and_approx_lengthAR.mpr
          ⟨le_rfl, (mem_matSet_iff_le_and_approx_lengthAR.mp hBA).2⟩⟩
      obtain ⟨C, hCB, ⟨H, hHC⟩, hAlt⟩ :=
        isCompletelyRamsey_iff_matSet_nonempty.mp hX a B hB_ne
      have hHB : H ∈ matSet a B := matSet_mono_right a hCB hHC
      have hHA : H ∈ matSet a A :=
        matSet_mono_right a (mem_matSet_iff_le_and_approx_lengthAR.mp hBA).1 hHB
      have hsub_C : matSet a H ⊆ matSet a C :=
        matSet_mono_right a (mem_matSet_iff_le_and_approx_lengthAR.mp hHC).1
      rcases hAlt with hCX | hCdisj
      · exact strategy_I.mpr ⟨H, hHA, Subset.trans hsub_C hCX⟩
      · exact absurd (hCdisj.mono_left hsub_C) (hB_hit H hHB)
  · intro hdet
    refine isCompletelyRamsey_iff_matSet_nonempty.mpr fun a A hne ↦ ?_
    rcases isDeterminedAbs_iff.mp (hdet a A hne) with hI | hII
    · obtain ⟨H, hHA, hHX⟩ := strategy_I.mp hI
      have hH' := mem_matSet_iff_le_and_approx_lengthAR.mp hHA
      exact ⟨H, hH'.1, ⟨H, mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_rfl, hH'.2⟩⟩,
        Or.inl hHX⟩
    · obtain ⟨N, hNA⟩ := hne
      obtain ⟨H, hHN, hdisj⟩ := (strategy_II_of_game_lemma hgame).mp hII N hNA
      have hHA := matSet_mono_right a (mem_matSet_iff_le_and_approx_lengthAR.mp hNA).1 hHN
      have hH' := mem_matSet_iff_le_and_approx_lengthAR.mp hHA
      exact ⟨H, hH'.1, ⟨H, mem_matSet_iff_le_and_approx_lengthAR.mpr ⟨le_rfl, hH'.2⟩⟩,
        Or.inr hdisj⟩

/-- Abstract Kastanas Theorem: on a selective axiomatized topological Ramsey space with strict
finitization, a subset `X` is completely Ramsey if and only if the abstract Kastanas game on
`[a, A]` for `X` is determined for every nonempty `[a, A]`. -/
theorem abstract_kastanas_theorem [IsSelective R AR] (X : Set R) :
    IsCompletelyRamsey X ↔ ∀ (a : AR) (A : R), (matSet a A).Nonempty → IsDeterminedAbs a A X :=
  abstract_kastanas_of_game_lemma
    (fun _ _ haB f g hf1 hf2 hg ↦ game_lemma haB f g hf1 hf2 hg) X

end StrategyIIAndKastanas

end Papers.arxiv_2305_09611
