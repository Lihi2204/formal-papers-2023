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

public import PaperLib.Logic.ReverseMathematics.TuringIdeal
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Ordinal.Basic
public import Papers.arxiv_2305_19646.Defs
public import Papers.arxiv_2305_19646.OracleHelpers
public import TauCeti.Computability.SingleOracle.Relative

/-!
# Turing Ideals, Spector's Exact Pair Theorem, and the Counterexample (under standard Lean axioms)

Formalization of Turing ideals (§6.3, `main.tex:1828–1839`), Spector's Exact Pair Theorem
(Soare Exercise 6.5.12, `main.tex:1900`), Lemma 6.7 (`lemma:gen_upperbound`, `main.tex:1894–1906`),
and Theorem 6.8 (`thm:gen_mpzfc`, `main.tex:1908–1929`) from Lutz and Siskind (`arXiv:2305.19646`).

## Main declarations
* `Papers.arxiv_2305_19646.IsTuringIdealDeg`, `Papers.arxiv_2305_19646.SpecDT`,
  `Papers.arxiv_2305_19646.isTuringIdealDeg_nonempty_iff_isTuringIdeal`,
  `Papers.arxiv_2305_19646.idealGeneratedBy`,
  `Papers.arxiv_2305_19646.cardinal_mk_totalTuringDegree`,
  `Papers.arxiv_2305_19646.cardinal_mk_idealGeneratedBy_le`.
* `Papers.arxiv_2305_19646.exists_exact_pair_of_countable_turingIdeal`.
* `Papers.arxiv_2305_19646.exists_upperBound_not_ge_of_countable_turingIdeal`.
* `Papers.arxiv_2305_19646.exists_turingInvariant_measurePreserving_not_above_id`.

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2305_19646

open PaperLib.Oracle.Single Set TauCeti.Oracle.Single
open scoped Cardinal

/-! ### Turing ideals on total Turing degrees and `SpecDT` (§6.3) -/

/-- A **Turing ideal** of total Turing degrees (Section 6.3, `main.tex:1828–1835`), explicitly
allowing the empty ideal $\emptyset$: downward closed under $\le_T$ and closed under binary
joins. -/
def IsTuringIdealDeg (I : Set TotalTuringDegree) : Prop :=
  (∀ ⦃d e : TotalTuringDegree⦄, e ∈ I → d ≤ e → d ∈ I) ∧
  (∀ ⦃d e : TotalTuringDegree⦄, d ∈ I → e ∈ I → supDeg d e ∈ I)

/-- Definitional unfolding of `IsTuringIdealDeg`. -/
theorem isTuringIdealDeg_def (I : Set TotalTuringDegree) :
    IsTuringIdealDeg I =
      ((∀ ⦃d e : TotalTuringDegree⦄, e ∈ I → d ≤ e → d ∈ I) ∧
       (∀ ⦃d e : TotalTuringDegree⦄, d ∈ I → e ∈ I → supDeg d e ∈ I)) := rfl

/-- The set $\mathrm{Spec}(\mathcal{D}_T)$ of Turing ideals of total Turing degrees
(`main.tex:1838`). -/
abbrev SpecDT : Type := {I : Set TotalTuringDegree // IsTuringIdealDeg I}

theorem IsTuringIdealDeg.downward {I : Set TotalTuringDegree} (hI : IsTuringIdealDeg I)
    {d e : TotalTuringDegree} (he : e ∈ I) (hde : d ≤ e) : d ∈ I := hI.1 he hde

theorem IsTuringIdealDeg.supDeg_mem {I : Set TotalTuringDegree} (hI : IsTuringIdealDeg I)
    {d e : TotalTuringDegree} (hd : d ∈ I) (he : e ∈ I) : supDeg d e ∈ I := hI.2 hd he

theorem IsTuringIdealDeg.botDeg_mem {I : Set TotalTuringDegree} (hI : IsTuringIdealDeg I)
    (hne : I.Nonempty) : botDeg ∈ I :=
  let ⟨d, hd⟩ := hne; hI.downward hd (botDeg_le d)

/-- Bridge between degree-level Turing ideals (when nonempty) and `IsTuringIdeal` on `Set ℕ`. -/
theorem isTuringIdealDeg_nonempty_iff_isTuringIdeal {I : Set TotalTuringDegree} (hne : I.Nonempty) :
    IsTuringIdealDeg I ↔
      IsTuringIdeal {A : Set ℕ | ⟨TuringDegree.ofSet A, TuringDegree.isTotal_ofSet A⟩ ∈ I} := by
  constructor
  · intro hI
    refine ⟨?_, fun A B hB hAB ↦ hI.1 hB (TuringDegree.ofSet_le_ofSet_iff.mpr hAB),
      fun A B hA hB ↦ ?_⟩
    · obtain ⟨d, hd⟩ := hne; obtain ⟨x, rfl⟩ := degT_surjective d; exact ⟨cantorToSet x, hd⟩
    · have hEq : (⟨TuringDegree.ofSet (A.turingJoin B), TuringDegree.isTotal_ofSet _⟩ :
          TotalTuringDegree) = supDeg ⟨TuringDegree.ofSet A, TuringDegree.isTotal_ofSet A⟩
            ⟨TuringDegree.ofSet B, TuringDegree.isTotal_ofSet B⟩ :=
        Subtype.ext (TuringDegree.ofSet_turingJoin A B)
      change ⟨TuringDegree.ofSet (A.turingJoin B), TuringDegree.isTotal_ofSet _⟩ ∈ I
      exact hEq ▸ hI.2 hA hB
  · intro hM
    refine ⟨fun d e he hde ↦ ?_, fun d e hd he ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := degT_surjective d; obtain ⟨y, rfl⟩ := degT_surjective e
      exact hM.2.1 he (TuringDegree.ofSet_le_ofSet_iff.mp hde)
    · obtain ⟨x, rfl⟩ := degT_surjective d; obtain ⟨y, rfl⟩ := degT_surjective e
      have hEq : (⟨TuringDegree.ofSet ((cantorToSet x).turingJoin (cantorToSet y)),
          TuringDegree.isTotal_ofSet _⟩ : TotalTuringDegree) = supDeg (degT x) (degT y) :=
        Subtype.ext (TuringDegree.ofSet_turingJoin _ _)
      exact hEq ▸ hM.2.2 hd he

/-- The empty set is a Turing ideal under `IsTuringIdealDeg`. -/
theorem isTuringIdealDeg_empty : IsTuringIdealDeg (∅ : Set TotalTuringDegree) :=
  ⟨fun _ _ h _ ↦ h.elim, fun _ _ h _ ↦ h.elim⟩

/-- Every principal lower cone `{e | e ≤ d}` is a Turing ideal. -/
theorem isTuringIdealDeg_principal (d : TotalTuringDegree) :
    IsTuringIdealDeg {e : TotalTuringDegree | e ≤ d} :=
  ⟨fun _ _ he hle ↦ le_trans hle he, fun _ _ hd he ↦ supDeg_le_iff.mpr ⟨hd, he⟩⟩

private theorem foldr_supDeg_le_iff (l : List TotalTuringDegree) (u : TotalTuringDegree) :
    l.foldr supDeg botDeg ≤ u ↔ ∀ e ∈ l, e ≤ u := by
  induction l with
  | nil => simp [botDeg_le]
  | cons a t ih => simp only [List.foldr_cons, supDeg_le_iff, ih, List.mem_cons, forall_eq_or_imp]

/-- The smallest Turing ideal containing a set `S` of total Turing degrees. -/
def idealGeneratedBy (S : Set TotalTuringDegree) : Set TotalTuringDegree :=
  {d : TotalTuringDegree |
    ∃ l : List TotalTuringDegree, l ≠ [] ∧ (∀ e ∈ l, e ∈ S) ∧ d ≤ l.foldr supDeg botDeg}

/-- Definitional unfolding of `idealGeneratedBy`. -/
theorem idealGeneratedBy_def (S : Set TotalTuringDegree) :
    idealGeneratedBy S =
      {d : TotalTuringDegree |
        ∃ l : List TotalTuringDegree, l ≠ [] ∧ (∀ e ∈ l, e ∈ S) ∧ d ≤ l.foldr supDeg botDeg} :=
  rfl

theorem idealGeneratedBy_empty : idealGeneratedBy (∅ : Set TotalTuringDegree) = ∅ := by
  ext d
  simp only [idealGeneratedBy, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro l hl hmem _
  cases l with
  | nil => exact hl rfl
  | cons a _ => exact hmem a (List.mem_cons_self ..)

theorem subset_idealGeneratedBy (S : Set TotalTuringDegree) : S ⊆ idealGeneratedBy S :=
  fun d hd ↦ ⟨[d], List.cons_ne_nil _ _, fun _ he ↦ List.mem_singleton.mp he ▸ hd,
    le_supDeg_left d botDeg⟩

theorem isTuringIdealDeg_idealGeneratedBy (S : Set TotalTuringDegree) :
    IsTuringIdealDeg (idealGeneratedBy S) := by
  refine ⟨fun _ _ ⟨l, hl, hmem, hle⟩ hde ↦ ⟨l, hl, hmem, le_trans hde hle⟩,
    fun _ _ ⟨l₁, hl₁, hmem₁, hle₁⟩ ⟨l₂, _, hmem₂, hle₂⟩ ↦
      ⟨l₁ ++ l₂, List.append_ne_nil_of_left_ne_nil hl₁ _, fun x hx ↦
        (List.mem_append.mp hx).elim (hmem₁ x) (hmem₂ x), supDeg_le_iff.mpr ⟨le_trans hle₁ ?_,
          le_trans hle₂ ?_⟩⟩⟩
  · exact (foldr_supDeg_le_iff l₁ _).mpr fun x hx ↦
      (foldr_supDeg_le_iff _ _).mp le_rfl x (List.mem_append_left l₂ hx)
  · exact (foldr_supDeg_le_iff l₂ _).mpr fun x hx ↦
      (foldr_supDeg_le_iff _ _).mp le_rfl x (List.mem_append_right l₁ hx)

theorem idealGeneratedBy_mono {S T : Set TotalTuringDegree} (hST : S ⊆ T) :
    idealGeneratedBy S ⊆ idealGeneratedBy T :=
  fun _ ⟨l, hl, hmem, hle⟩ ↦ ⟨l, hl, fun e he ↦ hST (hmem e he), hle⟩

theorem idealGeneratedBy_subset {S I : Set TotalTuringDegree} (hI : IsTuringIdealDeg I)
    (hSI : S ⊆ I) : idealGeneratedBy S ⊆ I := by
  rintro d ⟨l, hl, hmem, hle⟩
  have hfold : ∀ (m : List TotalTuringDegree), m ≠ [] → (∀ e ∈ m, e ∈ I) →
      m.foldr supDeg botDeg ∈ I := fun m ↦ by
    induction m with
    | nil => intro hm; exact (hm rfl).elim
    | cons a t ih =>
      intro _ hmt
      cases t with
      | nil =>
        have hEq : supDeg a botDeg = a :=
          le_antisymm (supDeg_le_iff.mpr ⟨le_rfl, botDeg_le a⟩) (le_supDeg_left a botDeg)
        simpa [hEq] using hmt a (List.mem_cons_self ..)
      | cons _ _ =>
        exact hI.2 (hmt a (List.mem_cons_self ..))
          (ih (List.cons_ne_nil _ _) fun e he ↦ hmt e (List.mem_cons_of_mem _ he))
  exact hI.1 (hfold l hl fun e he ↦ hSI (hmem e he)) hle

/-- The cardinality of `TotalTuringDegree` equals the continuum `𝔠`. -/
theorem cardinal_mk_totalTuringDegree : Cardinal.mk TotalTuringDegree = 𝔠 := by
  have hcantor : Cardinal.mk (ℕ → Bool) = 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_ofNat,
      Cardinal.lift_aleph0, Cardinal.two_power_aleph0]
  have hle : Cardinal.mk TotalTuringDegree ≤ 𝔠 :=
    hcantor ▸ Cardinal.mk_le_of_surjective degT_surjective
  have hcov : (Set.univ : Set (ℕ → Bool)) = ⋃ d : TotalTuringDegree, degT ⁻¹' {d} := by
    ext x; simp
  have hfib : ∀ d : TotalTuringDegree, Cardinal.mk (degT ⁻¹' {d} : Set (ℕ → Bool)) ≤ ℵ₀ := by
    intro d; obtain ⟨x, rfl⟩ := degT_surjective d
    exact Cardinal.le_aleph0_iff_set_countable.mpr
      ((countable_turingPreds x).mono fun _ hy ↦ (turingEquiv_iff.mp hy).1)
  have hprod : 𝔠 ≤ Cardinal.mk TotalTuringDegree * ℵ₀ := by
    calc 𝔠 = Cardinal.mk (Set.univ : Set (ℕ → Bool)) := by rw [Cardinal.mk_univ, hcantor]
      _ = Cardinal.mk (⋃ d : TotalTuringDegree, degT ⁻¹' {d}) := by rw [hcov]
      _ ≤ Cardinal.mk TotalTuringDegree *
            ⨆ d : TotalTuringDegree, Cardinal.mk (degT ⁻¹' {d} : Set (ℕ → Bool)) :=
          Cardinal.mk_iUnion_le _
      _ ≤ Cardinal.mk TotalTuringDegree * ℵ₀ := mul_le_mul_right (ciSup_le' hfib) _
  have haleph : ℵ₀ ≤ Cardinal.mk TotalTuringDegree := by
    by_contra hlt
    have hmul : Cardinal.mk TotalTuringDegree * ℵ₀ ≤ ℵ₀ :=
      le_trans (mul_le_mul_left (lt_of_not_ge hlt).le _) (Cardinal.mul_eq_self le_rfl).le
    exact Cardinal.aleph0_lt_continuum.not_ge (le_trans hprod hmul)
  rw [Cardinal.mul_eq_left haleph haleph Cardinal.aleph0_ne_zero] at hprod
  exact le_antisymm hle hprod

/-- Cardinality bound for the Turing ideal generated by `S`: `#(idealGeneratedBy S) ≤ max ℵ₀ #S`. -/
theorem cardinal_mk_idealGeneratedBy_le (S : Set TotalTuringDegree) :
    Cardinal.mk (idealGeneratedBy S) ≤ max ℵ₀ (Cardinal.mk S) := by
  have hsub : idealGeneratedBy S ⊆
      ⋃ l : List S, {d : TotalTuringDegree | d ≤ (l.map Subtype.val).foldr supDeg botDeg} := by
    rintro d ⟨l, _, hmem, hle⟩
    refine mem_iUnion.mpr ⟨l.pmap Subtype.mk hmem, ?_⟩
    have hmap : (l.pmap Subtype.mk hmem).map Subtype.val = l := by rw [List.map_pmap]; simp
    simpa [hmap] using hle
  calc Cardinal.mk (idealGeneratedBy S)
      ≤ Cardinal.mk (⋃ l : List S,
          {d : TotalTuringDegree | d ≤ (l.map Subtype.val).foldr supDeg botDeg}) :=
        Cardinal.mk_le_mk_of_subset hsub
    _ ≤ Cardinal.mk (List S) *
          ⨆ l : List S, Cardinal.mk ({d : TotalTuringDegree |
            d ≤ (l.map Subtype.val).foldr supDeg botDeg} : Set TotalTuringDegree) :=
        Cardinal.mk_iUnion_le _
    _ ≤ max ℵ₀ (Cardinal.mk S) * ℵ₀ :=
        mul_le_mul' (Cardinal.mk_list_le_max S) (ciSup_le' fun _ ↦
          Cardinal.le_aleph0_iff_set_countable.mpr (countable_totalTuringDegree_preds _))
    _ = max ℵ₀ (Cardinal.mk S) :=
        Cardinal.mul_eq_left (le_max_left _ _) (le_max_left _ _) Cardinal.aleph0_ne_zero

/-- Any subset `S ⊆ TotalTuringDegree` of cardinality strictly less than `𝔠` generates a proper
Turing ideal. -/
theorem idealGeneratedBy_ne_univ_of_mk_lt_continuum {S : Set TotalTuringDegree}
    (hS : Cardinal.mk S < 𝔠) : idealGeneratedBy S ≠ Set.univ := fun huniv ↦ by
  have hle : 𝔠 ≤ max ℵ₀ (Cardinal.mk S) := by
    calc 𝔠 = Cardinal.mk (Set.univ : Set TotalTuringDegree) := by
            rw [Cardinal.mk_univ, cardinal_mk_totalTuringDegree]
      _ = Cardinal.mk (idealGeneratedBy S) := by rw [huniv]
      _ ≤ max ℵ₀ (Cardinal.mk S) := cardinal_mk_idealGeneratedBy_le S
  exact (max_lt Cardinal.aleph0_lt_continuum hS).not_ge hle

/-! ### Spector's Exact Pair Theorem (Soare Exercise 6.5.12, `main.tex:1900`) -/

private structure SpecState where
  N : ℕ
  u : Bool → ℕ → Bool

private def evalCol (C : ℕ → ℕ → Bool) (s N : ℕ) (u raw : ℕ → Bool) (n : ℕ) : Bool :=
  if n < N then u n else if n.unpair.1 < s then C n.unpair.1 n.unpair.2 else raw n

private structure SpecSplitWitness (C : ℕ → ℕ → Bool) (s : ℕ) (st : SpecState) where
  raw : Bool → ℕ → Bool
  n : ℕ
  K₁ : ℕ
  K₂ : ℕ
  d₁ : Code.Halt
  d₂ : Code.Halt
  hevalA : Code.evaln
    (Code.partAnswers (cantorOracle (evalCol C s st.N (st.u false) (raw false))))
    K₁ (Denumerable.ofNat Code s.unpair.1) n = some d₁
  hevalB : Code.evaln
    (Code.partAnswers (cantorOracle (evalCol C s st.N (st.u true) (raw true))))
    K₂ (Denumerable.ofNat Code s.unpair.2) n = some d₂
  hne : d₁.output ≠ d₂.output

private noncomputable def specStep (C : ℕ → ℕ → Bool) (s : ℕ) (st : SpecState) : SpecState := by
  classical
  exact if h : Nonempty (SpecSplitWitness C s st) then
    let w := Classical.choice h
    ⟨max (st.N + 1) (max w.d₁.use w.d₂.use), fun b ↦ evalCol C s st.N (st.u b) (w.raw b)⟩
  else
    ⟨st.N + 1, fun b ↦ evalCol C s st.N (st.u b) zeroReal⟩

private noncomputable def specSeq (C : ℕ → ℕ → Bool) : ℕ → SpecState
  | 0 => ⟨0, fun _ ↦ zeroReal⟩
  | s + 1 => specStep C s (specSeq C s)

private noncomputable def specReal (C : ℕ → ℕ → Bool) (b : Bool) (n : ℕ) : Bool :=
  (specSeq C (n + 1)).u b n

private theorem specStep_N_ge (C : ℕ → ℕ → Bool) (s : ℕ) (st : SpecState) :
    st.N + 1 ≤ (specStep C s st).N := by
  unfold specStep; split_ifs; exacts [le_max_left _ _, le_rfl]

private theorem specSeq_N_mono (C : ℕ → ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    (specSeq C s).N ≤ (specSeq C t).N := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact le_trans ih (le_trans (Nat.le_succ _) (specStep_N_ge C k (specSeq C k)))

private theorem le_specSeq_N (C : ℕ → ℕ → Bool) (s : ℕ) : s ≤ (specSeq C s).N := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih => exact le_trans (Nat.succ_le_succ ih) (specStep_N_ge C s (specSeq C s))

private theorem specStep_u_eq_evalCol (C : ℕ → ℕ → Bool) (s : ℕ) (st : SpecState) (b : Bool) :
    ∃ raw : ℕ → Bool, (specStep C s st).u b = evalCol C s st.N (st.u b) raw := by
  unfold specStep; split_ifs with h
  · exact ⟨(Classical.choice h).raw b, rfl⟩
  · exact ⟨zeroReal, rfl⟩

private theorem specSeq_u_prefix (C : ℕ → ℕ → Bool) (b : Bool) {s t n : ℕ}
    (hst : s ≤ t) (hn : n < (specSeq C s).N) : (specSeq C t).u b n = (specSeq C s).u b n := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ k hsk ih =>
    obtain ⟨raw, hraw⟩ := specStep_u_eq_evalCol C k (specSeq C k) b
    have hnk : n < (specSeq C k).N := lt_of_lt_of_le hn (specSeq_N_mono C hsk)
    change (specStep C k (specSeq C k)).u b n = _
    simp [hraw, evalCol, hnk, ih]

private theorem specSeq_u_col (C : ℕ → ℕ → Bool) (b : Bool) {s t n : ℕ}
    (hst : s < t) (hN : (specSeq C s).N ≤ n) (hk : n.unpair.1 < s) :
    (specSeq C t).u b n = C n.unpair.1 n.unpair.2 := by
  induction t, hst using Nat.le_induction with
  | base =>
    obtain ⟨raw, hraw⟩ := specStep_u_eq_evalCol C s (specSeq C s) b
    change (specStep C s (specSeq C s)).u b n = _
    simp [hraw, evalCol, not_lt.mpr hN, hk]
  | succ k hsk ih =>
    obtain ⟨raw, hraw⟩ := specStep_u_eq_evalCol C k (specSeq C k) b
    change (specStep C k (specSeq C k)).u b n = _
    rw [hraw, evalCol]; split_ifs with _ h2
    · exact ih
    · rfl
    · exact absurd (lt_trans hk hsk) h2

private theorem specReal_eq_u_of_lt (C : ℕ → ℕ → Bool) (b : Bool) {s n : ℕ}
    (hn : n < (specSeq C s).N) : specReal C b n = (specSeq C s).u b n :=
  (specSeq_u_prefix C b (le_max_right s (n + 1))
    (lt_of_lt_of_le (Nat.lt_succ_self n) (le_specSeq_N C (n + 1)))).symm.trans
    (specSeq_u_prefix C b (le_max_left s (n + 1)) hn)

private theorem specReal_eq_evalCol (C : ℕ → ℕ → Bool) (b : Bool) (s : ℕ) :
    specReal C b = evalCol C s (specSeq C s).N ((specSeq C s).u b) (specReal C b) := by
  funext n; unfold evalCol; split_ifs with h1 h2
  · exact specReal_eq_u_of_lt C b h1
  · exact (specSeq_u_prefix C b (le_max_right (s + 1) (n + 1))
        (lt_of_lt_of_le (Nat.lt_succ_self n) (le_specSeq_N C (n + 1)))).symm.trans
      (specSeq_u_col C b (lt_of_lt_of_le (Nat.lt_succ_self s) (le_max_left _ _))
        (not_lt.mp h1) h2)
  · rfl

private theorem computableIn_cond {α β : Type*} [Primcodable α] [Primcodable β] {O : Set (ℕ →. ℕ)}
    {c : α → Bool} {f g : α → β} (hc : ComputableIn O c) (hf : ComputableIn O f)
    (hg : ComputableIn O g) : ComputableIn O (fun a ↦ cond (c a) (f a) (g a)) :=
  (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).computableIn.comp (hc.pair (hf.pair hg))

private theorem computableIn₂_evaln_fixed {O : Set (ℕ →. ℕ)} {σ : ℕ → ℕ → ℕ}
    (hσ : ComputableIn₂ O σ) (c : Code) :
    ComputableIn₂ O
      (fun (n m : ℕ) ↦ Code.evaln (fun z ↦ some (σ m.unpair.1 z)) m.unpair.2 c n) := by
  have h1 : Primrec (fun p : ℕ × ℕ ↦ p.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have h2 : Primrec (fun p : ℕ × ℕ ↦ p.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hc : Primrec (fun _ : ℕ × ℕ ↦ c) := Primrec.const c
  have hargs : Primrec (fun p : ℕ × ℕ ↦ (p.2.unpair.1, p.2.unpair.2, c, p.1)) :=
    h1.pair (h2.pair (hc.pair Primrec.fst))
  exact (Code.computableIn_evaln hσ).comp hargs.computableIn

private theorem turingLe_of_eventually_col_eq {X Y : ℕ → Bool} {k N : ℕ}
    (hEq : ∀ m, N ≤ m → X m = Y (Nat.pair k m)) : turingLe X Y := by
  let Z : ℕ → Bool := fun m ↦ Y (Nat.pair k m)
  have hfin : (symmDiff (cantorToSet X) (cantorToSet Z)).Finite := by
    refine (Finset.finite_toSet (Finset.range N)).subset fun m hm ↦ ?_
    by_contra hnot
    have hXZ : X m = Z m := hEq m (by simpa [Finset.mem_range] using hnot)
    rcases hm with ⟨hX, hZ⟩ | ⟨hZ, hX⟩
    · exact hZ (by simpa [mem_cantorToSet_iff, hXZ] using hX)
    · exact hX (by simpa [mem_cantorToSet_iff, hXZ] using hZ)
  have hdeg : degT X = degT Z :=
    Subtype.ext (TuringDegree.ofSet_eq_ofSet_of_symmDiff_finite hfin)
  rw [turingLe_def, hdeg]
  exact turingLe_iff_computableIn.mpr <|
    (turingLe_iff_computableIn.mp (turingLe_refl Y)).comp
      (Primrec₂.natPair.comp (Primrec.const k) Primrec.id).computableIn

private def finiteColJoin (C : ℕ → ℕ → Bool) (s : ℕ) (p : ℕ) : Bool :=
  if p.unpair.1 < s then C p.unpair.1 p.unpair.2 else false

private theorem degT_finiteColJoin_mem {I : Set TotalTuringDegree} (hI : IsTuringIdealDeg I)
    (hne : I.Nonempty) {C : ℕ → ℕ → Bool} (hC : ∀ k, degT (C k) ∈ I) (s : ℕ) :
    degT (finiteColJoin C s) ∈ I := by
  induction s with
  | zero =>
    have hEq : finiteColJoin C 0 = zeroReal :=
      funext fun _ ↦ by simp [finiteColJoin, zeroReal_def]
    rw [hEq, degT_zeroReal]; exact hI.botDeg_mem hne
  | succ s ih =>
    let J := turingJoin (finiteColJoin C s) (C s)
    have hJ : ComputableIn {cantorOracle J} J := turingLe_iff_computableIn.mp (turingLe_refl J)
    have hfst : Primrec (fun p : ℕ ↦ p.unpair.1) := Primrec.fst.comp Primrec.unpair
    have hlt : ComputableIn {cantorOracle J} (fun p : ℕ ↦ decide (p.unpair.1 < s)) :=
      (PrimrecPred.decide (PrimrecRel.comp Primrec.nat_lt hfst (Primrec.const s))).computableIn
    have heq : ComputableIn {cantorOracle J} (fun p : ℕ ↦ decide (p.unpair.1 = s)) :=
      (PrimrecPred.decide (PrimrecRel.comp Primrec.eq hfst (Primrec.const s))).computableIn
    have hEven : ComputableIn {cantorOracle J} (fun p : ℕ ↦ J (2 * p)) :=
      hJ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).computableIn
    have hOdd : ComputableIn {cantorOracle J} (fun p : ℕ ↦ J (2 * p.unpair.2 + 1)) :=
      hJ.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.unpair))
        (Primrec.const 1)).computableIn
    have hcond : ComputableIn {cantorOracle J} (finiteColJoin C (s + 1)) := by
      refine (computableIn_cond hlt hEven
        (computableIn_cond heq hOdd (ComputableIn.const false))).of_eq fun p ↦ congrArg Part.some ?_
      dsimp only
      have hJ2 : J (2 * p) = finiteColJoin C s p := by
        simp [J, turingJoin, Nat.bodd_mul, Nat.div2_val]
      have hJ21 : J (2 * p.unpair.2 + 1) = C s p.unpair.2 := by
        simp [J, turingJoin, Nat.bodd_mul, Nat.div2_val]
      rw [hJ2, hJ21]; unfold finiteColJoin
      by_cases h1 : p.unpair.1 < s
      · simp [h1, Nat.lt_succ_of_lt h1]
      · by_cases h2 : p.unpair.1 = s
        · simp [h2]
        · have h3 : ¬ p.unpair.1 < s + 1 := by omega
          simp [h1, h2, h3]
    have hle : degT (finiteColJoin C (s + 1)) ≤ supDeg (degT (finiteColJoin C s)) (degT (C s)) := by
      rw [← degT_turingJoin]; exact turingLe_iff_computableIn.mpr hcond
    exact hI.downward (hI.supDeg_mem ih (hC s)) hle

private theorem turingLe_of_rfind_spec {W Y : ℕ → Bool} {test : ℕ → ℕ → Option Code.Halt}
    (htest : ComputableIn₂ {cantorOracle W} test)
    (hex : ∀ n : ℕ, ∃ m : ℕ, (test n m).isSome = true)
    (hval : ∀ n m : ℕ, ∀ d : Code.Halt, test n m = some d → d.output = Bool.toNat (Y n)) :
    turingLe Y W := by
  let flag : ℕ → ℕ → ℕ := fun n m ↦ if (test n m).isSome then 0 else 1
  have hisSomeP : Primrec (fun o : Option Code.Halt ↦ if o.isSome then 0 else 1) :=
    (Primrec.cond Primrec.option_isSome (Primrec.const 0) (Primrec.const 1)).of_eq fun o ↦ by
      cases o <;> rfl
  have hflag : ComputableIn₂ {cantorOracle W} flag := hisSomeP.computableIn.comp htest
  let extract : ℕ → ℕ → ℕ := fun n m ↦ ((test n m).map Code.Halt.output).getD 0
  have houtP : Primrec (fun o : Option Code.Halt ↦ (o.map Code.Halt.output).getD 0) := by
    have hsome : Primrec₂ (fun (_ : Option Code.Halt) (d : Code.Halt) ↦ some d.output) :=
      Primrec.option_some.comp (Code.Halt.primrec_output.comp Primrec.snd)
    exact (Primrec.option_getD.comp
      (Primrec.option_casesOn Primrec.id (Primrec.const none) hsome)
      (Primrec.const 0)).of_eq fun o ↦ by cases o <;> rfl
  have hextract : ComputableIn₂ {cantorOracle W} extract := houtP.computableIn.comp htest
  have hsearch : Nat.RecursiveIn {cantorOracle W}
      (fun n ↦ Nat.rfind fun m ↦
        (fun k ↦ decide (k = 0)) <$> Part.some (flag (Nat.pair n m).unpair.1
          (Nat.pair n m).unpair.2)) :=
    Nat.RecursiveIn.rfind (ComputableIn₂.iff_nat.mp hflag)
  have hcomb : Nat.RecursiveIn {cantorOracle W}
      (fun n ↦ (Nat.pair <$> Part.some n <*>
        Nat.rfind fun m ↦ (fun k ↦ decide (k = 0)) <$>
          Part.some (flag (Nat.pair n m).unpair.1 (Nat.pair n m).unpair.2)) >>=
        fun q ↦ Part.some (extract q.unpair.1 q.unpair.2)) :=
    Nat.RecursiveIn.comp (ComputableIn₂.iff_nat.mp hextract)
      (Nat.RecursiveIn.pair Nat.Primrec.id.recursiveIn hsearch)
  refine turingLe_iff_oracle.mpr (RecursiveIn.iff_nat.mpr (hcomb.of_eq fun n ↦ ?_))
  obtain ⟨mWit, hmWit⟩ := hex n
  have hdom : (Nat.rfind fun m ↦ (fun k ↦ decide (k = 0)) <$>
      Part.some (flag (Nat.pair n m).unpair.1 (Nat.pair n m).unpair.2)).Dom :=
    Nat.rfind_dom.mpr ⟨mWit, by simp [flag, hmWit], fun _ ↦ trivial⟩
  obtain ⟨m₀, hm₀⟩ := Part.dom_iff_mem.mp hdom
  have hspec := Nat.rfind_spec hm₀
  simp only [Nat.unpair_pair, Part.map_eq_map, Part.map_some, Part.mem_some_iff] at hspec
  have hisSome : (test n m₀).isSome = true := by
    by_contra hnot; simp [flag, hnot] at hspec
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hisSome
  rw [Part.eq_some_iff.mpr hm₀]
  simp only [Seq.seq, Part.map_eq_map, Part.bind_eq_bind, Part.map_some, Part.bind_some,
    Nat.unpair_pair, extract, hd, Option.map_some, Option.getD_some, hval n m₀ d hd,
    cantorOracle_apply]

/-- **Spector's Exact Pair Theorem** (Soare Exercise 6.5.12; `main.tex:1900`): every nonempty
countable Turing ideal has an exact pair of total Turing degrees. -/
theorem exists_exact_pair_of_countable_turingIdeal {I : Set TotalTuringDegree}
    (hI : IsTuringIdealDeg I) (hcnt : I.Countable) (hne : I.Nonempty) :
    ∃ a b : TotalTuringDegree,
      (∀ d ∈ I, d ≤ a ∧ d ≤ b) ∧ ∀ y : TotalTuringDegree, y ≤ a → y ≤ b → y ∈ I := by
  obtain ⟨g, hg⟩ := hcnt.exists_eq_range hne
  let C : ℕ → ℕ → Bool := fun k ↦ (degT_surjective (g k)).choose
  have hC_deg : ∀ k, degT (C k) = g k := fun k ↦ (degT_surjective (g k)).choose_spec
  have hC_mem : ∀ k, degT (C k) ∈ I := fun k ↦ by rw [hC_deg k, hg]; exact mem_range_self k
  let A : ℕ → Bool := specReal C false
  let B : ℕ → Bool := specReal C true
  refine ⟨degT A, degT B, ?_, ?_⟩
  · intro d hd
    obtain ⟨k, rfl⟩ := hg ▸ hd
    rw [← hC_deg k]
    have hcol : ∀ b : Bool, turingLe (C k) (specReal C b) := fun b ↦
      turingLe_of_eventually_col_eq (k := k) (N := (specSeq C (k + 1)).N) fun m hm ↦ by
        rw [specReal_eq_evalCol C b (k + 1), evalCol]
        have hge : (specSeq C (k + 1)).N ≤ Nat.pair k m := le_trans hm (Nat.right_le_pair k m)
        simp [not_lt.mpr hge]
    exact ⟨hcol false, hcol true⟩
  · intro y hyA hyB
    obtain ⟨Y, rfl⟩ := degT_surjective y
    obtain ⟨c₁, hc₁⟩ := turingLe_iff_exists_code.mp hyA
    obtain ⟨c₂, hc₂⟩ := turingLe_iff_exists_code.mp hyB
    let s : ℕ := Nat.pair (Encodable.encode c₁) (Encodable.encode c₂)
    have hs₁ : Denumerable.ofNat Code s.unpair.1 = c₁ := by simp [s, Denumerable.ofNat_encode]
    have hs₂ : Denumerable.ofNat Code s.unpair.2 = c₂ := by simp [s, Denumerable.ofNat_encode]
    let st := specSeq C s
    have hnoSplit : ¬ Nonempty (SpecSplitWitness C s st) := by
      intro hsplit
      let w := Classical.choice hsplit
      have hstep : specSeq C (s + 1) =
          ⟨max (st.N + 1) (max w.d₁.use w.d₂.use),
            fun b ↦ evalCol C s st.N (st.u b) (w.raw b)⟩ := by
        change specStep C s st = _; unfold specStep; simp [hsplit, w]
      have hEval : ∀ (b : Bool) (c : Code) (K : ℕ) (d : Code.Halt),
          d.use ≤ (specSeq C (s + 1)).N →
          Code.evaln (Code.partAnswers (cantorOracle (evalCol C s st.N (st.u b) (w.raw b))))
            K c w.n = some d → d.output ∈ Code.eval (cantorOracle (specReal C b)) c w.n := by
        intro b c K d hduse hev
        refine Code.evaln_sound (Code.evaln_eq_some_of_eqOn hev fun z hz ↦ ?_)
          fun _ _ _ hv ↦ Code.partAnswers_eq_some_iff.mp hv
        have hzN : z < (specSeq C (s + 1)).N := lt_of_lt_of_le (Set.mem_Iio.mp hz) hduse
        have hEq : specReal C b z = evalCol C s st.N (st.u b) (w.raw b) z := by
          have := specReal_eq_u_of_lt C b hzN; rwa [hstep] at this
        simp [partAnswers_cantorOracle, hEq]
      have hmem₁ := hEval false c₁ w.K₁ w.d₁
        (by rw [hstep]; exact le_trans (le_max_left _ _) (le_max_right _ _)) (hs₁ ▸ w.hevalA)
      have hmem₂ := hEval true c₂ w.K₂ w.d₂
        (by rw [hstep]; exact le_trans (le_max_right _ _) (le_max_right _ _)) (hs₂ ▸ w.hevalB)
      exact w.hne ((Part.mem_unique hmem₁ (hc₁ w.n)).trans (Part.mem_unique hmem₂ (hc₂ w.n)).symm)
    have huniq : ∀ (rawA : ℕ → Bool) (n K₁ : ℕ) (d₁ : Code.Halt),
        Code.evaln (Code.partAnswers (cantorOracle (evalCol C s st.N (st.u false) rawA)))
          K₁ c₁ n = some d₁ → d₁.output = Bool.toNat (Y n) := by
      intro rawA n K₁ d₁ hd₁
      obtain ⟨K₂, d₂, hK₂, hout₂⟩ :=
        (Code.mem_eval_iff_exists_evaln (σ := Code.partAnswers (cantorOracle B))
          (fun _ _ ↦ Code.partAnswers_eq_some_iff)).mp (hc₂ n)
      by_contra hne
      have hBcol : B = evalCol C s st.N (st.u true) B := specReal_eq_evalCol C true s
      refine hnoSplit ⟨⟨fun b ↦ if b then B else rawA, n, K₁, K₂, d₁, d₂, ?_, ?_, by rwa [hout₂]⟩⟩
      · simpa [hs₁] using hd₁
      · simpa [hs₂, ← hBcol] using hK₂
    let W : ℕ → Bool := finiteColJoin C s
    let pref : List Bool := (List.range st.N).map (st.u false)
    let σ : ℕ → ℕ → ℕ := fun code z ↦
      Bool.toNat (if z < st.N then pref.getD z false
        else if z.unpair.1 < s then W z else (List.ofNatBool code).getD z false)
    have hσ_eq : ∀ code z : ℕ, σ code z = Bool.toNat (evalCol C s st.N (st.u false)
        (fun m ↦ (List.ofNatBool code).getD m false) z) := by
      intro code z; unfold σ evalCol
      by_cases h1 : z < st.N
      · have hget : pref.getD z false = st.u false z := by
          simp [pref, List.getD_eq_getElem?_getD, h1]
        simp only [h1, ↓reduceIte, hget]
      · by_cases h2 : z.unpair.1 < s <;> simp [h1, h2, W, finiteColJoin]
    have hσ_comp : ComputableIn₂ {cantorOracle W} σ := by
      have hW_comp : ComputableIn {cantorOracle W} W :=
        turingLe_iff_computableIn.mp (turingLe_refl W)
      have hc1 : ComputableIn {cantorOracle W} (fun p : ℕ × ℕ ↦ decide (p.2 < st.N)) :=
        (PrimrecPred.decide (PrimrecRel.comp Primrec.nat_lt Primrec.snd
          (Primrec.const st.N))).computableIn
      have hc2 : ComputableIn {cantorOracle W} (fun p : ℕ × ℕ ↦ decide (p.2.unpair.1 < s)) :=
        (PrimrecPred.decide (PrimrecRel.comp Primrec.nat_lt
          (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const s))).computableIn
      have houter := computableIn_cond hc1
        ((Primrec.list_getD false).comp (Primrec.const pref) Primrec.snd).computableIn
        (computableIn_cond hc2 (hW_comp.comp ComputableIn.snd)
          ((Primrec.list_getD false).comp (Primrec.list_ofNatBool.comp Primrec.fst)
            Primrec.snd).computableIn)
      have htoNat : Primrec Bool.toNat :=
        (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun b ↦ by
          cases b <;> rfl
      refine (htoNat.computableIn.comp houter).of_eq fun p ↦ congrArg Part.some ?_
      dsimp only [σ]; by_cases h1 : p.2 < st.N
      · simp [h1]
      · by_cases h2 : p.2.unpair.1 < s <;> simp [h1, h2]
    have hYW : turingLe Y W := by
      refine turingLe_of_rfind_spec (computableIn₂_evaln_fixed hσ_comp c₁) (fun n ↦ ?_)
        (fun n m d hd ↦ ?_)
      · obtain ⟨K₁, d₁, hK₁, _⟩ :=
          (Code.mem_eval_iff_exists_evaln (σ := Code.partAnswers (cantorOracle A))
            (fun _ _ ↦ Code.partAnswers_eq_some_iff)).mp (hc₁ n)
        let v : List Bool := (List.range K₁).map A
        refine ⟨Nat.pair (Encodable.encode v) K₁, ?_⟩
        have hmWit : Code.evaln (fun z ↦ some (σ (Encodable.encode v) z)) K₁ c₁ n = some d₁ := by
          refine Code.evaln_eq_some_of_eqOn hK₁ fun z hz ↦ ?_
          have huse : z < K₁ := lt_of_lt_of_le (Set.mem_Iio.mp hz) (Code.evaln_use_le hK₁)
          have hAcol : A = evalCol C s st.N (st.u false) A := specReal_eq_evalCol C false s
          rw [partAnswers_cantorOracle, hσ_eq, List.ofNatBool_encode]
          dsimp only; congr 2; conv_lhs => rw [hAcol]
          unfold evalCol; split_ifs
          · rfl
          · rfl
          · simp [v, List.getD_eq_getElem?_getD, huse]
        simp [hmWit]
      · refine huniq (fun z ↦ (List.ofNatBool m.unpair.1).getD z false) n m.unpair.2 d ?_
        convert hd using 2; funext z; rw [partAnswers_cantorOracle, hσ_eq]
    exact hI.downward (degT_finiteColJoin_mem hI hne hC_mem s) hYW

/-! ### Lemma 6.7 (`lemma:gen_upperbound`, `main.tex:1894–1906`) -/

/-- **Lemma 6.7** (`lemma:gen_upperbound`, `main.tex:1894–1906`): if `I` is a countable Turing
ideal and `d` is a noncomputable total Turing degree not in `I`, then `I` has an upper bound `u`
that does not compute `d`. -/
theorem exists_upperBound_not_ge_of_countable_turingIdeal {I : Set TotalTuringDegree}
    (hI : IsTuringIdealDeg I) (hcnt : I.Countable) {d : TotalTuringDegree}
    (hd_nc : d ≠ botDeg) (hd_not : d ∉ I) :
    ∃ u : TotalTuringDegree, (∀ e ∈ I, e ≤ u) ∧ ¬ (d ≤ u) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact ⟨botDeg, fun _ he ↦ he.elim, fun hle ↦ hd_nc (le_antisymm hle (botDeg_le d))⟩
  · obtain ⟨a, b, hub, hexact⟩ := exists_exact_pair_of_countable_turingIdeal hI hcnt hne
    by_cases hda : d ≤ a
    · exact ⟨b, fun e he ↦ (hub e he).2, fun hdb ↦ hd_not (hexact d hda hdb)⟩
    · exact ⟨a, fun e he ↦ (hub e he).1, hda⟩

/-! ### Theorem 6.8 (`thm:gen_mpzfc`, `main.tex:1908–1929`) -/

/-- **Theorem 6.8** (`thm:gen_mpzfc`, `main.tex:1908–1929`): under standard Lean axioms, there
  exists a
Turing-invariant, measure-preserving function `f : 2^ω → 2^ω` such that `x ≰_T f(x)` for every
noncomputable `x : ℕ → Bool`. -/
theorem exists_turingInvariant_measurePreserving_not_above_id :
    ∃ f : (ℕ → Bool) → (ℕ → Bool),
      IsTuringInvariant f ∧ IsMeasurePreserving f ∧
        ∀ x : ℕ → Bool, degT x ≠ botDeg → ¬ turingLe x (f x) := by
  classical
  obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq TotalTuringDegree
  have : IsWellOrder TotalTuringDegree r := hr
  let initSeg : TotalTuringDegree → Set TotalTuringDegree := fun t ↦ insert t {e | r e t}
  let J : TotalTuringDegree → Set TotalTuringDegree := fun t ↦ idealGeneratedBy (initSeg t)
  have hJ_ideal : ∀ t, IsTuringIdealDeg (J t) := fun _ ↦ isTuringIdealDeg_idealGeneratedBy _
  have hJ_self : ∀ t, t ∈ J t := fun t ↦ subset_idealGeneratedBy _ (mem_insert t _)
  have hJ_mono : ∀ {t₁ t₂}, (r t₁ t₂ ∨ t₁ = t₂) → J t₁ ⊆ J t₂ := fun {t₁ t₂} h ↦
    idealGeneratedBy_mono fun e he ↦ by
      rcases h with hlt | rfl
      · rcases mem_insert_iff.mp he with rfl | her
        · exact mem_insert_of_mem _ hlt
        · exact mem_insert_of_mem _ (trans_of r her hlt)
      · exact he
  have hJ_proper : ∀ t, J t ≠ Set.univ := fun t ↦ by
    have hlt_seg : Cardinal.mk ({e : TotalTuringDegree | r e t} : Set TotalTuringDegree) < 𝔠 := by
      have h := Cardinal.card_typein_lt (r := r) t hord
      rwa [cardinal_mk_totalTuringDegree] at h
    refine idealGeneratedBy_ne_univ_of_mk_lt_continuum (lt_of_le_of_lt Cardinal.mk_insert_le ?_)
    exact Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hlt_seg
      (lt_of_lt_of_le (Cardinal.natCast_lt_aleph0 (n := 1)) Cardinal.aleph0_le_continuum)
  let α : TotalTuringDegree → TotalTuringDegree :=
    fun d ↦ hr.wf.min {t : TotalTuringDegree | d ∈ J t} ⟨d, hJ_self d⟩
  have hα_mem : ∀ d, d ∈ J (α d) := fun d ↦
    hr.wf.min_mem {t : TotalTuringDegree | d ∈ J t} ⟨d, hJ_self d⟩
  have hα_min : ∀ d {β}, r β (α d) → d ∉ J β := fun d _ hlt hmem ↦
    hr.wf.not_lt_min {t : TotalTuringDegree | d ∈ J t} hmem hlt
  let I : TotalTuringDegree → Set TotalTuringDegree :=
    fun d ↦ {e | e ≤ d ∧ ∃ β, r β (α d) ∧ e ∈ J β}
  have hI_ideal : ∀ d, IsTuringIdealDeg (I d) := fun d ↦
    ⟨fun _ _ ⟨he₂d, β, hβ, he₂J⟩ hle ↦
        ⟨le_trans hle he₂d, β, hβ, (hJ_ideal β).downward he₂J hle⟩,
     fun _ _ ⟨he₁d, β₁, hβ₁, he₁J⟩ ⟨he₂d, β₂, hβ₂, he₂J⟩ ↦ ⟨supDeg_le_iff.mpr ⟨he₁d, he₂d⟩, by
        rcases trichotomous_of r β₁ β₂ with hlt | rfl | hgt
        · exact ⟨β₂, hβ₂, (hJ_ideal β₂).supDeg_mem (hJ_mono (Or.inl hlt) he₁J) he₂J⟩
        · exact ⟨β₁, hβ₁, (hJ_ideal β₁).supDeg_mem he₁J he₂J⟩
        · exact ⟨β₁, hβ₁, (hJ_ideal β₁).supDeg_mem he₁J (hJ_mono (Or.inl hgt) he₂J)⟩⟩⟩
  have hI_cnt : ∀ d, (I d).Countable := fun d ↦
    (countable_totalTuringDegree_preds d).mono fun _ he ↦ he.1
  have hI_notMem : ∀ d, d ∉ I d := fun d ⟨_, β, hβ, hdJ⟩ ↦ hα_min d hβ hdJ
  let F : TotalTuringDegree → TotalTuringDegree := fun d ↦
    if hd : d = botDeg then botDeg
    else (exists_upperBound_not_ge_of_countable_turingIdeal
      (hI_ideal d) (hI_cnt d) hd (hI_notMem d)).choose
  have hF_spec : ∀ d, d ≠ botDeg → (∀ e ∈ I d, e ≤ F d) ∧ ¬ (d ≤ F d) := fun d hd ↦ by
    simpa [F, hd] using (exists_upperBound_not_ge_of_countable_turingIdeal
      (hI_ideal d) (hI_cnt d) hd (hI_notMem d)).choose_spec
  let f : (ℕ → Bool) → (ℕ → Bool) := fun x ↦ (degT_surjective (F (degT x))).choose
  have hf_deg : ∀ x : ℕ → Bool, degT (f x) = F (degT x) :=
    fun x ↦ (degT_surjective (F (degT x))).choose_spec
  refine ⟨f, fun x y hxy ↦ by rw [turingEquiv_def, hf_deg, hf_deg, hxy], ?_,
    fun x hx ↦ by rw [turingLe_def, hf_deg]; exact (hF_spec (degT x) hx).2⟩
  intro a
  let d₀ := degT a
  have ⟨bDeg, hbNot⟩ : ∃ b : TotalTuringDegree, b ∉ J (α d₀) := by
    by_contra hall; push Not at hall; exact hJ_proper (α d₀) (eq_univ_iff_forall.mpr hall)
  obtain ⟨cReal, hcReal⟩ := degT_surjective (supDeg d₀ bDeg)
  refine ⟨cReal, fun x hx ↦ ?_⟩
  have hc_le : supDeg d₀ bDeg ≤ degT x := hcReal ▸ hx
  have ha_le : d₀ ≤ degT x := le_trans (le_supDeg_left d₀ bDeg) hc_le
  have hb_le : bDeg ≤ degT x := le_trans (le_supDeg_right d₀ bDeg) hc_le
  have hx_nc : degT x ≠ botDeg := fun hbot ↦
    hbNot ((hJ_ideal (α d₀)).downward (hα_mem d₀) (le_trans hb_le (hbot.symm ▸ botDeg_le d₀)))
  have hα_lt : r (α d₀) (α (degT x)) := by
    rcases trichotomous_of r (α d₀) (α (degT x)) with hlt | heq | hgt
    · exact hlt
    · exact (hbNot ((hJ_ideal (α d₀)).downward (heq ▸ hα_mem (degT x)) hb_le)).elim
    · exact (hbNot ((hJ_ideal (α d₀)).downward
        (hJ_mono (Or.inl hgt) (hα_mem (degT x))) hb_le)).elim
  rw [turingLe_def, hf_deg]
  exact (hF_spec (degT x) hx_nc).1 d₀ ⟨ha_le, α d₀, hα_lt, hα_mem d₀⟩

end Papers.arxiv_2305_19646
