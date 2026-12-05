module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Brinke, Erich Grädel, Lovro
   Mrkonjić, "Ehrenfeucht-Fra\"iss\'e Games in Semiring Semantics", arXiv:2308.04910 (v1),
   https://arxiv.org/abs/2308.04910v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2308_04910.Games
public import Papers.arxiv_2308_04910.Semirings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# One-Sided Ehrenfeucht–Fraïssé Games, Homomorphism Games, and Incompleteness on `𝔹`

Formalization of Section 5.1 (`G_m^≤`, soundness on fully idempotent semirings, characteristic
formulas `χ^m_{π_A, ā}`, completeness on `BoolSemiring`-interpretations without `IsModelDefining`,
separating homomorphism sets, `lem-sepHom`, and `HG_m`) and Appendix A (incompleteness of `G` and
`G_m` on non-model-defining `BoolSemiring`-interpretations) from Brinke, Grädel, and Mrkonjić
(`arXiv:2308.04910v1`), proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2308_04910
open FirstOrder
universe u v w w' s t

private lemma ite_prop_congr {α : Type*} {p q : Prop} (hpq : p ↔ q) (x y : α) :
    @ite _ p (Classical.propDecidable p) x y = @ite _ q (Classical.propDecidable q) x y := by
  cases propext hpq; rfl

/-! ### One-sided Ehrenfeucht–Fraïssé game `G_m^≤` and soundness -/
section OneSidedGame
variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}

/-- Restricting a local one-sided inequality `(π_A, ā, x) ≤ (π_B, b̄, y)` drops the last entry. -/
theorem Interp.LocalLE.of_snoc [LE S] {k : ℕ} {πA : Interp L A S} {a : Fin k → A} {x : A}
    {πB : Interp L B S} {b : Fin k → B} {y : B}
    (h : Interp.LocalLE πA (Fin.snoc a x) πB (Fin.snoc b y)) : Interp.LocalLE πA a πB b :=
  let ⟨he, hl⟩ := Interp.localLE_iff.mp h; Interp.localLE_iff.mpr
    ⟨fun i j ↦ by simpa using he i.castSucc j.castSucc,
     fun l ↦ by simpa [InstLiteral.map_comp, Function.comp_def] using hl (l.map Fin.castSucc)⟩
/-- Reflexivity of `Interp.LocalLE` under a reflexive order. -/
theorem Interp.LocalLE.refl [LE S] (hrefl : ∀ x : S, x ≤ x) {k : ℕ} (πA : Interp L A S)
    (a : Fin k → A) : Interp.LocalLE πA a πA a :=
  Interp.localLE_iff.mpr ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ hrefl _⟩
/-- Every local isomorphism induces a local one-sided inequality under a reflexive order. -/
theorem Interp.LocalIso.localLE [Preorder S] {k : ℕ} {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} (h : Interp.LocalIso πA a πB b) :
    Interp.LocalLE πA a πB b :=
  let ⟨he, hl⟩ := Interp.localIso_iff.mp h; Interp.localLE_iff.mpr ⟨he, fun l ↦ (hl l).le⟩

/-- Duplicator winning strategy predicate for the `m`-turn one-sided game `G_m^≤`. -/
def OneSidedEFWin [LE S] :
    ℕ → {k : ℕ} → Interp L A S → (Fin k → A) → Interp L B S → (Fin k → B) → Prop
  | 0, _, πA, a, πB, b => Interp.LocalLE πA a πB b
  | m + 1, _, πA, a, πB, b => Interp.LocalLE πA a πB b ∧
      (∀ x : A, ∃ y : B, OneSidedEFWin m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
      (∀ y : B, ∃ x : A, OneSidedEFWin m πA (Fin.snoc a x) πB (Fin.snoc b y))
@[simp] theorem oneSidedEFWin_zero [LE S] {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) :
    OneSidedEFWin 0 πA a πB b ↔ Interp.LocalLE πA a πB b := Iff.rfl
@[simp] theorem oneSidedEFWin_succ [LE S] (m : ℕ) {k : ℕ} (πA : Interp L A S) (a : Fin k → A)
    (πB : Interp L B S) (b : Fin k → B) :
    OneSidedEFWin (m + 1) πA a πB b ↔ Interp.LocalLE πA a πB b ∧
      (∀ x : A, ∃ y : B, OneSidedEFWin m πA (Fin.snoc a x) πB (Fin.snoc b y)) ∧
      (∀ y : B, ∃ x : A, OneSidedEFWin m πA (Fin.snoc a x) πB (Fin.snoc b y)) := Iff.rfl
/-- Extracting the initial local one-sided inequality from a winning strategy in `G_m^≤`. -/
theorem OneSidedEFWin.localLE [LE S] {m k : ℕ} {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} : OneSidedEFWin m πA a πB b → Interp.LocalLE πA a πB b :=
  match m with | 0 => id | _ + 1 => fun h ↦ h.1
/-- Reflexivity of `OneSidedEFWin` under a reflexive order. -/
theorem OneSidedEFWin.refl [LE S] (hrefl : ∀ x : S, x ≤ x) :
    ∀ (m : ℕ) {k : ℕ} (πA : Interp L A S) (a : Fin k → A), OneSidedEFWin m πA a πA a
  | 0, _, πA, a => Interp.LocalLE.refl hrefl πA a
  | m + 1, _, πA, a => ⟨Interp.LocalLE.refl hrefl πA a,
      fun x ↦ ⟨x, refl hrefl m πA _⟩, fun x ↦ ⟨x, refl hrefl m πA _⟩⟩
/-- Downward monotonicity of `OneSidedEFWin` in the turn bound `m`. -/
theorem OneSidedEFWin.mono [LE S] : ∀ {m₁ m₂ k : ℕ}, m₁ ≤ m₂ → ∀ {πA : Interp L A S}
    {a : Fin k → A} {πB : Interp L B S} {b : Fin k → B},
    OneSidedEFWin m₂ πA a πB b → OneSidedEFWin m₁ πA a πB b
  | 0, _, _, _, _, _, _, _, h => h.localLE
  | _ + 1, 0, _, hle, _, _, _, _, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _, hle, _, _, _, _, h => ⟨h.1,
      fun x ↦ let ⟨y, hy⟩ := h.2.1 x; ⟨y, mono (Nat.le_of_succ_le_succ hle) hy⟩,
      fun y ↦ let ⟨x, hx⟩ := h.2.2 y; ⟨x, mono (Nat.le_of_succ_le_succ hle) hx⟩⟩
/-- A winning strategy in `G_m` yields a winning strategy in the one-sided game `G_m^≤`. -/
theorem EFWin.oneSidedEFWin [Preorder S] {m k : ℕ} {πA : Interp L A S} {a : Fin k → A}
    {πB : Interp L B S} {b : Fin k → B} : EFWin m πA a πB b → OneSidedEFWin m πA a πB b :=
  match m with
  | 0 => fun h ↦ ((efWin_zero πA a πB b).mp h).localLE
  | _ + 1 => fun h ↦ let h := (efWin_succ _ πA a πB b).mp h; ⟨h.1.localLE,
      fun x ↦ let ⟨y, hy⟩ := h.2.1 x; ⟨y, hy.oneSidedEFWin⟩,
      fun y ↦ let ⟨x, hx⟩ := h.2.2 y; ⟨x, hx.oneSidedEFWin⟩⟩
private lemma prod_mul_prod_eq_of_subset {ι₁ ι₂ : Type*} [Fintype ι₁] [CommSemiring S]
    (hm : ∀ v : S, v * v = v) (f : ι₁ → S) (g : ι₂ → S) (t : Finset ι₂)
    (h : ∀ j ∈ t, ∃ i, f i = g j) : (∏ i, f i) * ∏ j ∈ t, g j = ∏ i, f i := by
  classical induction t using Finset.induction_on with | empty => simp | insert b s hb ih =>
    obtain ⟨i, hi⟩ := h b (by simp)
    rw [Finset.prod_insert hb, ← hi, ← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
      show ∀ x y z : S, (x * y) * (x * z) = ((x * x) * y) * z from fun _ _ _ ↦ by ac_rfl,
      hm (f i), Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
    exact ih fun j hj ↦ h j (by simp [hj])
private lemma min_fiberMult_one {ι : Type*} {S : Type*} (p : ι → S) (v : S) :
    min (fiberMult p v) 1 = @ite _ (∃ i, p i = v) (Classical.propDecidable _) 1 0 := by
  rw [fiberMult_def]; split_ifs with hv
  · exact min_eq_right (Order.one_le_iff_ne_zero.mpr fun h0 ↦
      ((ENat.card_eq_zero_iff_empty _).mp h0).false ⟨hv.choose, hv.choose_spec⟩)
  · simp [(ENat.card_eq_zero_iff_empty {i // p i = v}).mpr ⟨fun ⟨i, hi⟩ ↦ hv ⟨i, hi⟩⟩]
/-- Finitary soundness of `G_m^≤` for `⪯_m` on every fully idempotent semiring. -/
theorem OneSidedEFWin.rankLEFin [Fintype A] [Fintype B] [CommSemiring S] [PartialOrder S]
    [CanonicallyOrderedAdd S] (hidem : IsFullyIdempotent S) {m k : ℕ} {πA : Interp L A S}
    {a : Fin k → A} {πB : Interp L B S} {b : Fin k → B}
    (hwin : OneSidedEFWin m πA a πB b) : Interp.RankLEFin m πA a πB b := by
  rw [Interp.rankLEFin_def]; intro φ hqr; induction φ generalizing m with
  | verum | falsum => simp
  | eq i j | ne i j => have he := (Interp.localLE_iff.mp hwin.localLE).1 i j; first
    | simpa using (ite_prop_congr he (1 : S) 0).le
    | simpa using (ite_prop_congr (not_congr he) (1 : S) 0).le
  | lit l => simpa using (Interp.localLE_iff.mp hwin.localLE).2 l
  | disj _ _ ih₁ ih₂ | conj _ _ ih₁ ih₂ =>
    simp only [NNFFormula.qr_disj, NNFFormula.qr_conj, max_le_iff] at hqr; first
    | simpa using add_le_add (ih₁ hwin hqr.1) (ih₂ hwin hqr.2)
    | simpa using mul_le_mul' (ih₁ hwin hqr.1) (ih₂ hwin hqr.2)
  | ex φ ih => cases m with | zero => simp at hqr | succ m =>
    simp only [NNFFormula.qr_ex, Nat.add_le_add_iff_right, Interp.evalFin_ex] at hqr ⊢
    classical induction (Finset.univ : Finset A) using Finset.induction_on with
    | empty => simp | insert a s ha ihs =>
      obtain ⟨y, hy⟩ := hwin.2.1 a; rw [Finset.sum_insert ha, ← isAddIdempotent_iff.mp
        (isFullyIdempotent_iff.mp hidem).1 (∑ x : B, πB.evalFin φ (Fin.snoc b x))]
      exact add_le_add ((ih hy hqr).trans (Finset.single_le_sum (f := fun x ↦
        πB.evalFin φ (Fin.snoc b x)) (fun _ _ ↦ zero_le) (Finset.mem_univ y))) ihs
  | all φ ih => cases m with | zero => simp at hqr | succ m =>
    simp only [NNFFormula.qr_all, Nat.add_le_add_iff_right, Interp.evalFin_all] at hqr ⊢
    let fA u := πA.evalFin φ (Fin.snoc a u); let fB v := πB.evalFin φ (Fin.snoc b v)
    choose y hy using fun u ↦ hwin.2.1 u; choose x hx using fun v ↦ hwin.2.2 v
    have hm := isMulIdempotent_iff.mp (isFullyIdempotent_iff.mp hidem).2
    rw [← prod_mul_prod_eq_of_subset hm fA (fA ∘ x) Finset.univ (fun v _ ↦ ⟨x v, rfl⟩),
      ← prod_mul_prod_eq_of_subset hm fB (fB ∘ y) Finset.univ (fun u _ ↦ ⟨y u, rfl⟩), mul_comm]
    exact mul_le_mul' (Finset.prod_le_prod fun v _ ↦ ih (hx v) hqr)
      (Finset.prod_le_prod fun u _ ↦ ih (hy u) hqr)
/-- Infinitary soundness of `G_m^≤` for `⪯_m` on every `1`-idempotent infinitary semiring. -/
theorem OneSidedEFWin.rankLE [InfinitarySemiring S] (hidem : IsInfNIdempotent S 1) {m k : ℕ}
    {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S} {b : Fin k → B}
    (hwin : OneSidedEFWin m πA a πB b) : Interp.RankLE m πA a πB b := by
  rw [Interp.rankLE_def]; intro φ hqr; induction φ generalizing m with
  | verum | falsum => simp
  | eq i j | ne i j => have he := (Interp.localLE_iff.mp hwin.localLE).1 i j; first
    | simpa using (ite_prop_congr he (1 : S) 0).le
    | simpa using (ite_prop_congr (not_congr he) (1 : S) 0).le
  | lit l => simpa using (Interp.localLE_iff.mp hwin.localLE).2 l
  | disj _ _ ih₁ ih₂ | conj _ _ ih₁ ih₂ =>
    simp only [NNFFormula.qr_disj, NNFFormula.qr_conj, max_le_iff] at hqr; first
    | simpa using add_le_add (ih₁ hwin hqr.1) (ih₂ hwin hqr.2)
    | simpa using mul_le_mul' (ih₁ hwin hqr.1) (ih₂ hwin hqr.2)
  | ex φ ih | all φ ih => cases m with | zero => simp at hqr | succ m =>
    simp only [NNFFormula.qr_ex, NNFFormula.qr_all, Nat.add_le_add_iff_right,
      Interp.eval_ex, Interp.eval_all] at hqr ⊢
    let fA u := πA.eval φ (Fin.snoc a u); let fB v := πB.eval φ (Fin.snoc b v)
    choose y hy using fun u ↦ hwin.2.1 u; choose x hx using fun v ↦ hwin.2.2 v
    have hm v := (min_fiberMult_one fA v).trans <| (ite_prop_congr ⟨fun ⟨u, h⟩ ↦ ⟨.inl u, h⟩,
      fun | ⟨.inl u, h⟩ => ⟨u, h⟩ | ⟨.inr v, h⟩ => ⟨x v, h⟩⟩ 1 0).trans
      (min_fiberMult_one (Sum.elim fA (fA ∘ x)) v).symm
    have hn v := (min_fiberMult_one fB v).trans <| (ite_prop_congr ⟨fun ⟨v, h⟩ ↦ ⟨.inr v, h⟩,
      fun | ⟨.inl u, h⟩ => ⟨y u, h⟩ | ⟨.inr v, h⟩ => ⟨v, h⟩⟩ 1 0).trans
      (min_fiberMult_one (Sum.elim (fB ∘ y) fB) v).symm
    have hle : ∀ s : A ⊕ B, Sum.elim fA (fA ∘ x) s ≤ Sum.elim (fB ∘ y) fB s :=
      fun | .inl u => ih (hy u) hqr | .inr v => ih (hx v) hqr
    first | exact (hidem.isum_eq_of_min_fiberMult_eq fA _ hm).symm ▸
              (hidem.isum_eq_of_min_fiberMult_eq fB _ hn).symm ▸ isum_mono hle
          | exact (hidem.iprod_eq_of_min_fiberMult_eq fA _ hm).symm ▸
              (hidem.iprod_eq_of_min_fiberMult_eq fB _ hn).symm ▸ iprod_mono hle
end OneSidedGame

/-! ### Characteristic formulas and completeness of `G_m^≤` on `BoolSemiring` -/
section BoolCompleteness
variable {L : Language.{u, v}}

private lemma boolSemiring_le_iff {x y : BoolSemiring} : x ≤ y ↔ (x = 1 → y = 1) := by
  rcases eq_zero_or_eq_one_boolSemiring x with rfl | rfl <;>
    rcases eq_zero_or_eq_one_boolSemiring y with rfl | rfl <;> simp
private lemma boolSemiring_isum_eq_one_iff {ι : Type w} (f : ι → BoolSemiring) :
    isum f = 1 ↔ ∃ i : ι, f i = 1 := by
  rw [isum_latticeSemiring, LatticeSemiring.ext_iff, LatticeSemiring.one_val]
  exact ⟨fun h ↦ by_contra fun hno ↦ bot_ne_top <| (iSup_eq_bot.mpr fun i ↦ by
      rw [BoolSemiring.ne_one_iff_eq_zero.mp (not_exists.mp hno i),
        LatticeSemiring.zero_val]).symm.trans h,
    fun ⟨i, hi⟩ ↦ top_unique (by simpa [hi] using le_iSup (fun j ↦ (f j).val) i)⟩
private lemma boolSemiring_iprod_eq_one_iff {ι : Type w} (f : ι → BoolSemiring) :
    iprod f = 1 ↔ ∀ i : ι, f i = 1 := by
  rw [iprod_latticeSemiring, LatticeSemiring.ext_iff, LatticeSemiring.one_val, iInf_eq_top]
  simp [LatticeSemiring.ext_iff, LatticeSemiring.one_val]
private lemma boolSemiring_iprod_eq_zero_iff {ι : Type w} (f : ι → BoolSemiring) :
    iprod f = 0 ↔ ∃ i : ι, f i = 0 := by
  simp only [← BoolSemiring.ne_one_iff_eq_zero, Ne, boolSemiring_iprod_eq_one_iff, not_forall]
private def foldNNF {n : ℕ} (op : NNFFormula L n → NNFFormula L n → NNFFormula L n)
    (b : NNFFormula L n) : List (NNFFormula L n) → NNFFormula L n
  | [] => b | φ :: ψs => op φ (foldNNF op b ψs)
private lemma qr_fold_le {n m : ℕ} {op : NNFFormula L n → NNFFormula L n → NNFFormula L n}
    {b : NNFFormula L n} (hb : b.qr ≤ m) (hop : ∀ φ ψ, (op φ ψ).qr = max φ.qr ψ.qr) :
    ∀ {ls : List (NNFFormula L n)}, (∀ φ ∈ ls, φ.qr ≤ m) → (foldNNF op b ls).qr ≤ m
  | [], _ => hb | φ :: _, h => by
    simpa [foldNNF, hop] using ⟨h φ (by simp), qr_fold_le hb hop fun ψ hψ ↦ h ψ (by simp [hψ])⟩
private lemma eval_fold_eq_one_iff {A : Type w} (π : Interp L A BoolSemiring) {n : ℕ}
    (ls : List (NNFFormula L n)) (a : Fin n → A) :
    (π.eval (foldNNF .conj .verum ls) a = 1 ↔ ∀ φ ∈ ls, π.eval φ a = 1) ∧
    (π.eval (foldNNF .disj .falsum ls) a = 1 ↔ ∃ φ ∈ ls, π.eval φ a = 1) := by
  induction ls <;> simp [foldNNF, *]

/-- Formula `φ^=_{ā}` defining all equalities and inequalities among the components of `ā`. -/
noncomputable def eqTypeFormula {A : Type w} {n : ℕ} (a : Fin n → A) : NNFFormula L n := by
  classical exact foldNNF .conj .verum ((List.finRange n).flatMap fun i ↦
    (List.finRange n).map fun j ↦ if a i = a j then .eq i j else .ne i j)
/-- The equality-type formula `eqTypeFormula` is quantifier-free (`qr ≤ 0`). -/
theorem qr_eqTypeFormula {A : Type w} {n : ℕ} (a : Fin n → A) :
    (eqTypeFormula (L := L) a).qr ≤ 0 := by
  classical refine qr_fold_le (by simp) (fun _ _ ↦ by simp) fun φ hφ ↦ ?_
  obtain ⟨_, _, hφ⟩ := List.mem_flatMap.mp hφ; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
  split_ifs <;> simp
/-- `eqTypeFormula a` holds on `b` over `BoolSemiring` iff `a` and `b` share equality type. -/
theorem evalFin_eqTypeFormula_eq_one_iff {A : Type w} {B : Type w'} [Fintype B]
    (πB : Interp L B BoolSemiring) {n : ℕ} (a : Fin n → A) (b : Fin n → B) :
    πB.evalFin (eqTypeFormula a) b = 1 ↔ ∀ i j : Fin n, a i = a j ↔ b i = b j := by
  classical rw [eqTypeFormula, ← Interp.eval_eq_evalFin, (eval_fold_eq_one_iff πB _ _).1]
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun h i j ↦ ?_, fun h _ ⟨i, j, hφ⟩ ↦ hφ ▸ ?_⟩
  · have hij := h _ ⟨i, j, rfl⟩
    by_cases he : a i = a j <;> by_cases hb : b i = b j <;> simp [he, hb] at hij ⊢
  · by_cases he : a i = a j <;> simp [he, ← h i j]

section FiniteRel
variable [Finite (Σ k, L.Relations k)]
private noncomputable def litList {A : Type w} (πA : Interp L A BoolSemiring) {n : ℕ}
    (a : Fin n → A) : List (NNFFormula L n) := by
  classical let _ := Fintype.ofFinite (InstLiteral L (Fin n))
  exact ((Finset.univ : Finset (InstLiteral L (Fin n))).filter
    fun l ↦ πA (l.map a) = 1).toList.map NNFFormula.lit
private lemma mem_litList_iff {A : Type w} (πA : Interp L A BoolSemiring) {n : ℕ}
    (a : Fin n → A) (φ : NNFFormula L n) :
    φ ∈ litList πA a ↔ ∃ l : InstLiteral L (Fin n), πA (l.map a) = 1 ∧ φ = .lit l := by
  classical let _ := Fintype.ofFinite (InstLiteral L (Fin n)); simp [litList, and_comm, eq_comm]

/-- One-sided characteristic formula `χ^m_{π_A, ā}` omitting false literals. -/
noncomputable def charFormulaOneSided {A : Type w} [Fintype A] (πA : Interp L A BoolSemiring) :
    ℕ → {n : ℕ} → (Fin n → A) → NNFFormula L n
  | 0, _, a => (eqTypeFormula a).conj (foldNNF .conj .verum (litList πA a))
  | m + 1, _, a => let xs := (Finset.univ : Finset A).toList
    (charFormulaOneSided πA 0 a).conj
      ((foldNNF .conj .verum (xs.map fun x ↦ .ex (charFormulaOneSided πA m (Fin.snoc a x)))).conj
        (.all (foldNNF .disj .falsum (xs.map fun x ↦ charFormulaOneSided πA m (Fin.snoc a x)))))
/-- Quantifier rank of `charFormulaOneSided πA m a` is at most `m`. -/
theorem qr_charFormulaOneSided_le {A : Type w} [Fintype A] (πA : Interp L A BoolSemiring) :
    ∀ (m : ℕ) {n : ℕ} (a : Fin n → A), (charFormulaOneSided πA m a).qr ≤ m
  | 0, _, a => by simp only [charFormulaOneSided, NNFFormula.qr_conj, max_le_iff]; exact
    ⟨qr_eqTypeFormula a, qr_fold_le (by simp) (fun _ _ ↦ by simp) fun φ hφ ↦
      let ⟨_, _, e⟩ := (mem_litList_iff πA a φ).mp hφ; e ▸ by simp⟩
  | m + 1, _, a => by
    simp only [charFormulaOneSided, NNFFormula.qr_conj, NNFFormula.qr_all, max_le_iff]
    refine ⟨⟨(qr_eqTypeFormula a).trans (Nat.zero_le _),
        qr_fold_le (by simp) (fun _ _ ↦ by simp) fun φ hφ ↦
          let ⟨_, _, e⟩ := (mem_litList_iff πA a φ).mp hφ; e ▸ by simp⟩,
      qr_fold_le (by simp) (fun _ _ ↦ by simp) fun _ hφ ↦ let ⟨_, _, e⟩ := List.mem_map.mp hφ
        e ▸ by simpa using qr_charFormulaOneSided_le πA m _,
      Nat.add_le_add_right (qr_fold_le (by simp) (fun _ _ ↦ by simp) fun _ hφ ↦
        let ⟨_, _, e⟩ := List.mem_map.mp hφ; e ▸ qr_charFormulaOneSided_le πA m _) 1⟩

private lemma oneSidedEFWin_iff_evalFin_charFormulaOneSided_eq_one {A : Type w} {B : Type w'}
    [Fintype A] [Fintype B] (πA : Interp L A BoolSemiring) (πB : Interp L B BoolSemiring) :
    ∀ (m : ℕ) {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      OneSidedEFWin m πA a πB b ↔ πB.evalFin (charFormulaOneSided πA m a) b = 1
  | 0, _, a, b => by
    rw [oneSidedEFWin_zero, charFormulaOneSided, Interp.evalFin_conj, BoolSemiring.mul_eq_one_iff,
      evalFin_eqTypeFormula_eq_one_iff, ← Interp.eval_eq_evalFin, (eval_fold_eq_one_iff πB _ _).1,
      Interp.localLE_iff]
    refine (and_congr Iff.rfl ⟨fun h l ↦ boolSemiring_le_iff.mpr fun ha ↦ by
        simpa [Interp.eval_lit] using h (.lit l) ((mem_litList_iff πA a (.lit l)).mpr ⟨l, ha, rfl⟩),
      fun h φ hφ ↦ let ⟨l, ha, e⟩ := (mem_litList_iff πA a φ).mp hφ
        e ▸ by simpa [Interp.eval_lit] using boolSemiring_le_iff.mp (h l) ha⟩).symm
  | m + 1, _, a, b => by
    have ih0 := oneSidedEFWin_iff_evalFin_charFormulaOneSided_eq_one πA πB 0 a b
    have ih x y := oneSidedEFWin_iff_evalFin_charFormulaOneSided_eq_one πA πB m
      (Fin.snoc a x) (Fin.snoc b y)
    rw [oneSidedEFWin_succ, charFormulaOneSided.eq_2, Interp.evalFin_conj,
      BoolSemiring.mul_eq_one_iff, ← ih0, oneSidedEFWin_zero]
    simp only [← Interp.eval_eq_evalFin] at ih ⊢
    simp only [Interp.eval_conj, BoolSemiring.mul_eq_one_iff, Interp.eval_all,
      (eval_fold_eq_one_iff πB _ _).1, (eval_fold_eq_one_iff πB _ _).2, List.mem_map,
      Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
      exists_exists_eq_and, boolSemiring_iprod_eq_one_iff, Interp.eval_ex,
      boolSemiring_isum_eq_one_iff, ih]

/-- A finite `BoolSemiring`-interpretation satisfies its own one-sided characteristic formula. -/
theorem evalFin_charFormulaOneSided_self {A : Type w} [Fintype A] (πA : Interp L A BoolSemiring)
    (m : ℕ) {n : ℕ} (a : Fin n → A) : πA.evalFin (charFormulaOneSided πA m a) a = 1 :=
  (oneSidedEFWin_iff_evalFin_charFormulaOneSided_eq_one πA πA m a a).mp
    (OneSidedEFWin.refl (fun _ ↦ le_rfl) m πA a)
/-- Three-way TFAE characterization of `G_m^≤`, characteristic formulas, and `⪯_m` on arbitrary
finite `BoolSemiring`-interpretations (`thm-modEF`). -/
theorem oneSidedEFWin_tfae_bool {A : Type w} {B : Type w'} [Fintype A] [Fintype B] (m : ℕ)
    {n : ℕ} (πA : Interp L A BoolSemiring) (a : Fin n → A) (πB : Interp L B BoolSemiring)
    (b : Fin n → B) : [OneSidedEFWin m πA a πB b,
      πB.evalFin (charFormulaOneSided πA m a) b = 1, Interp.RankLEFin m πA a πB b].TFAE := by
  tfae_have 1 → 3 := fun h ↦ h.rankLEFin isFullyIdempotent_latticeSemiring
  tfae_have 3 → 2 := fun h ↦ boolSemiring_le_iff.mp ((Interp.rankLEFin_def m πA a πB b).mp h
    (charFormulaOneSided πA m a) (qr_charFormulaOneSided_le πA m a))
    (evalFin_charFormulaOneSided_self πA m a)
  tfae_have 2 → 1 := (oneSidedEFWin_iff_evalFin_charFormulaOneSided_eq_one πA πB m a b).mpr
  tfae_finish
/-- Equivalence between `G_m^≤` and `⪯_m` on finite `BoolSemiring`-interpretations. -/
theorem oneSidedEFWin_iff_rankLEFin_bool {A : Type w} {B : Type w'} [Fintype A] [Fintype B]
    (m : ℕ) {n : ℕ} (πA : Interp L A BoolSemiring) (a : Fin n → A) (πB : Interp L B BoolSemiring)
    (b : Fin n → B) : OneSidedEFWin m πA a πB b ↔ Interp.RankLEFin m πA a πB b :=
  (oneSidedEFWin_tfae_bool m πA a πB b).out 1 3
end FiniteRel

private def SameEvalPair {A : Type w} {B : Type w'} (πA : Interp L A BoolSemiring)
    (πB : Interp L B BoolSemiring) {n : ℕ} (φ ψ : NNFFormula L n) : Prop :=
  (∀ c : Fin n → A, πA.eval φ c = πA.eval ψ c) ∧ (∀ d : Fin n → B, πB.eval φ d = πB.eval ψ d)
private noncomputable def sigOf {A : Type w} {B : Type w'} (πA : Interp L A BoolSemiring)
    (πB : Interp L B BoolSemiring) {n : ℕ} (Base : Finset (NNFFormula L n)) :
    NNFFormula L n → (Base → Bool) → Bool
  | .verum => fun _ ↦ true | .falsum => fun _ ↦ false
  | .disj φ₁ φ₂ => fun v ↦ sigOf πA πB Base φ₁ v || sigOf πA πB Base φ₂ v
  | .conj φ₁ φ₂ => fun v ↦ sigOf πA πB Base φ₁ v && sigOf πA πB Base φ₂ v
  | ψ => fun v ↦ by classical exact
      if h : ∃ α ∈ Base, SameEvalPair πA πB ψ α then v ⟨h.choose, h.choose_spec.1⟩ else false
private lemma eval_sigOf_iff {A : Type w} {B : Type w'} (πA : Interp L A BoolSemiring)
    (πB : Interp L B BoolSemiring) {n m : ℕ} (Base : Finset (NNFFormula L n))
    (hBase : ∀ ψ : NNFFormula L n, ψ.qr ≤ m → match ψ with
      | .verum | .falsum | .disj _ _ | .conj _ _ => True
      | _ => ∃ α ∈ Base, SameEvalPair πA πB ψ α) : ∀ φ : NNFFormula L n, φ.qr ≤ m →
      (∀ c, πA.eval φ c = 1 ↔ sigOf πA πB Base φ (fun α ↦ decide (πA.eval α.1 c = 1)) = true) ∧
      (∀ d, πB.eval φ d = 1 ↔ sigOf πA πB Base φ (fun α ↦ decide (πB.eval α.1 d = 1)) = true)
  | .verum, _ | .falsum, _ => ⟨fun _ ↦ by simp [sigOf], fun _ ↦ by simp [sigOf]⟩
  | .eq _ _, hφ | .ne _ _, hφ | .lit _, hφ | .ex _, hφ | .all _, hφ => by
    classical have h := hBase _ hφ; exact ⟨fun c ↦ by simp [sigOf, h, h.choose_spec.2.1],
      fun d ↦ by simp [sigOf, h, h.choose_spec.2.2]⟩
  | .disj φ₁ φ₂, hφ | .conj φ₁ φ₂, hφ => by
    simp only [NNFFormula.qr_disj, NNFFormula.qr_conj, max_le_iff] at hφ
    have h1 := eval_sigOf_iff πA πB Base hBase φ₁ hφ.1
    have h2 := eval_sigOf_iff πA πB Base hBase φ₂ hφ.2
    exact ⟨fun c ↦ by simp [sigOf, h1.1 c, h2.1 c], fun d ↦ by simp [sigOf, h1.2 d, h2.2 d]⟩
private lemma exists_finset_sameEvalPair [Finite (Σ k, L.Relations k)] {A : Type w} {B : Type w'}
    (πA : Interp L A BoolSemiring) (πB : Interp L B BoolSemiring) (m n : ℕ) :
    ∃ S : Finset (NNFFormula L n), (∀ ψ ∈ S, ψ.qr ≤ m) ∧
      ∀ φ : NNFFormula L n, φ.qr ≤ m → ∃ ψ ∈ S, SameEvalPair πA πB φ ψ := by
  classical
  obtain ⟨extra, hxa⟩ : ∃ extra : Finset (NNFFormula L n), ∀ ψ : NNFFormula L (n + 1),
      ψ.qr + 1 ≤ m → (∃ α ∈ extra, SameEvalPair πA πB (.ex ψ) α) ∧
        (∃ α ∈ extra, SameEvalPair πA πB (.all ψ) α) := by
    cases m with | zero => exact ⟨∅, by omega⟩ | succ m =>
      obtain ⟨S₁, _, hS₁⟩ := exists_finset_sameEvalPair πA πB m (n + 1)
      refine ⟨S₁.image .ex ∪ S₁.image .all, fun ψ hψ ↦ ?_⟩
      obtain ⟨ψ', hψ', h1, h2⟩ := hS₁ ψ (Nat.succ_le_succ_iff.mp hψ); exact
        ⟨⟨.ex ψ', Finset.mem_union_left _ (Finset.mem_image_of_mem _ hψ'),
          fun _ ↦ by simp only [Interp.eval_ex, funext h1],
          fun _ ↦ by simp only [Interp.eval_ex, funext h2]⟩,
         ⟨.all ψ', Finset.mem_union_right _ (Finset.mem_image_of_mem _ hψ'),
          fun _ ↦ by simp only [Interp.eval_all, funext h1],
          fun _ ↦ by simp only [Interp.eval_all, funext h2]⟩⟩
  let _ := Fintype.ofFinite (InstLiteral L (Fin n))
  let Base : Finset (NNFFormula L n) := (Finset.univ.image fun p : Fin n × Fin n ↦ .eq p.1 p.2) ∪
    (Finset.univ.image fun p : Fin n × Fin n ↦ .ne p.1 p.2) ∪ (Finset.univ.image .lit) ∪ extra
  have hsig := eval_sigOf_iff πA πB Base fun ψ hψ ↦ by cases ψ with
    | verum | falsum | disj _ _ | conj _ _ => trivial
    | eq _ _ | ne _ _ | lit _ => exact ⟨_, by simp [Base], fun _ ↦ rfl, fun _ ↦ rfl⟩
    | ex ψ => exact let ⟨α, hα, hs⟩ := (hxa ψ (by simpa using hψ)).1; ⟨α, by simp [Base, hα], hs⟩
    | all ψ => exact let ⟨α, hα, hs⟩ := (hxa ψ (by simpa using hψ)).2; ⟨α, by simp [Base, hα], hs⟩
  have hfin : (sigOf πA πB Base '' {φ : NNFFormula L n | φ.qr ≤ m}).Finite := Set.toFinite _
  have eq1 {x y : BoolSemiring} : x = y ↔ (x = 1 ↔ y = 1) := by
    rcases eq_zero_or_eq_one_boolSemiring x with rfl | rfl <;>
      rcases eq_zero_or_eq_one_boolSemiring y with rfl | rfl <;> simp
  refine ⟨hfin.toFinset.attach.image fun f ↦ (hfin.mem_toFinset.mp f.2).choose,
    fun _ hψ ↦ let ⟨f, _, e⟩ := Finset.mem_image.mp hψ
      e ▸ (hfin.mem_toFinset.mp f.2).choose_spec.1,
    fun φ hφ ↦ let hf := hfin.mem_toFinset.mpr ⟨φ, hφ, rfl⟩
      let hψ := (hfin.mem_toFinset.mp hf).choose_spec
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨_, hf⟩),
        fun c ↦ eq1.mpr (by rw [(hsig φ hφ).1 c, (hsig _ hψ.1).1 c, hψ.2]),
        fun d ↦ eq1.mpr (by rw [(hsig φ hφ).2 d, (hsig _ hψ.1).2 d, hψ.2])⟩⟩

/-- Characterization of `G_m^≤` on arbitrary (possibly infinite, not necessarily model-defining)
`BoolSemiring`-interpretations over a finite relational vocabulary. -/
theorem oneSidedEFWin_iff_rankLE_bool [Finite (Σ k, L.Relations k)] {A : Type w} {B : Type w'}
    (m : ℕ) {n : ℕ} (πA : Interp L A BoolSemiring) (a : Fin n → A)
    (πB : Interp L B BoolSemiring) (b : Fin n → B) :
    OneSidedEFWin m πA a πB b ↔ Interp.RankLE m πA a πB b := by
  classical refine ⟨fun h ↦ h.rankLE isInfNIdempotent_one_latticeSemiring, fun h ↦ ?_⟩
  have loc0 {k} {u : Fin k → A} {v : Fin k → B} (h0 : Interp.RankLE 0 πA u πB v) :
      Interp.LocalLE πA u πB v := by
    rw [Interp.rankLE_def] at h0; refine Interp.localLE_iff.mpr ⟨fun i j ↦ ⟨fun hij ↦ by_contra
      fun hne ↦ ?_, fun hij ↦ by_contra fun hne ↦ ?_⟩,
      fun l ↦ by simpa [Interp.eval_lit] using h0 (.lit l) (by simp)⟩
    · have h1 := boolSemiring_le_iff.mp (h0 (.eq i j) (by simp)); simp [hij, hne] at h1
    · have h1 := boolSemiring_le_iff.mp (h0 (.ne i j) (by simp)); simp [hij, hne] at h1
  induction m generalizing n with | zero => exact loc0 h | succ m ih =>
    have hrank := (Interp.rankLE_def (m + 1) πA a πB b).mp h
    obtain ⟨S, hSqr, hS⟩ := exists_finset_sameEvalPair πA πB m (n + 1)
    refine ⟨loc0 ((Interp.rankLE_def 0 πA a πB b).mpr fun φ hφ ↦ hrank φ (by omega)),
      fun x ↦ ?_, fun y ↦ ?_⟩
    · let T := (S.filter fun ψ ↦ πA.eval ψ (Fin.snoc a x) = 1).toList
      have hΦB := boolSemiring_le_iff.mp (hrank (.ex (foldNNF .conj .verum T)) (by
        simpa using qr_fold_le (by simp) (fun _ _ ↦ by simp) fun ψ hψ ↦ hSqr ψ (by simp_all [T])))
        (by rw [Interp.eval_ex, boolSemiring_isum_eq_one_iff]
            exact ⟨x, ((eval_fold_eq_one_iff πA _ _).1).mpr fun ψ hψ ↦ by simp_all [T]⟩)
      obtain ⟨y, hy⟩ := (boolSemiring_isum_eq_one_iff _).mp (by simpa [Interp.eval_ex] using hΦB)
      exact ⟨y, ih _ _ ((Interp.rankLE_def _ _ _ _ _).mpr fun φ hφ ↦
        let ⟨ψ, hψS, h1, h2⟩ := hS φ hφ; boolSemiring_le_iff.mpr fun hA1 ↦ (h2 _).trans
          (((eval_fold_eq_one_iff πB _ _).1).mp hy ψ (by simp [T, hψS, (h1 _).symm.trans hA1])))⟩
    · let F := (S.filter fun ψ ↦ πB.eval ψ (Fin.snoc b y) = 0).toList
      have hΨA := nonpos_iff_eq_zero.mp ((hrank (.all (foldNNF .disj .falsum F)) (by
        simpa using qr_fold_le (by simp) (fun _ _ ↦ by simp) fun ψ hψ ↦
          hSqr ψ (by simp_all [F]))).trans (le_of_eq <| by
        rw [Interp.eval_all, boolSemiring_iprod_eq_zero_iff]
        exact ⟨y, BoolSemiring.ne_one_iff_eq_zero.mp fun h1 ↦ by
          obtain ⟨ψ, hψ, hψ1⟩ := ((eval_fold_eq_one_iff πB _ _).2).mp h1; simp_all [F]⟩))
      obtain ⟨x, hx⟩ := (boolSemiring_iprod_eq_zero_iff _).mp (by simpa [Interp.eval_all] using hΨA)
      refine ⟨x, ih _ _ ((Interp.rankLE_def _ _ _ _ _).mpr fun φ hφ ↦
        let ⟨ψ, hψS, h1, h2⟩ := hS φ hφ; boolSemiring_le_iff.mpr fun hA1 ↦ by_contra fun hB1 ↦ ?_)⟩
      have hd1 : πA.eval (foldNNF .disj .falsum F) (Fin.snoc a x) = 1 :=
        ((eval_fold_eq_one_iff πA _ _).2).mpr ⟨ψ, by
          simp [F, hψS, ← h2, BoolSemiring.ne_one_iff_eq_zero.mp hB1], (h1 _).symm.trans hA1⟩
      simp [hx] at hd1
end BoolCompleteness

/-! ### Separating homomorphism sets, `lem-sepHom`, and homomorphism game `HG_m` -/
section HomomorphismGame
section
variable {S : Type s} {T : Type t}

/-- A set `H` of semiring homomorphisms `S →+* T` is separating if separated elements differ. -/
def IsSeparatingHomSet [Semiring S] [Semiring T] (H : Set (S →+* T)) : Prop :=
  ∀ x y : S, x ≠ y → ∃ h ∈ H, h x ≠ h y
theorem isSeparatingHomSet_def [Semiring S] [Semiring T] (H : Set (S →+* T)) :
    IsSeparatingHomSet H = ∀ x y : S, x ≠ y → ∃ h ∈ H, h x ≠ h y := by rfl
@[simp] theorem isSeparatingHomSet_iff [Semiring S] [Semiring T] {H : Set (S →+* T)} :
    IsSeparatingHomSet H ↔ ∀ x y : S, x ≠ y → ∃ h ∈ H, h x ≠ h y := by rfl
/-- Elements agreeing under every homomorphism in a separating set are equal. -/
theorem IsSeparatingHomSet.eq_of_forall [Semiring S] [Semiring T] {H : Set (S →+* T)}
    (hH : IsSeparatingHomSet H) {x y : S} (heq : ∀ h ∈ H, h x = h y) : x = y :=
  by_contra fun hne ↦ let ⟨h, hh, hne'⟩ := hH x y hne; hne' (heq h hh)
/-- A set `H` of `InfinitaryHom S T` is separating if distinct elements differ on some `h ∈ H`. -/
def IsSeparatingInfHomSet [InfinitarySemiring S] [InfinitarySemiring T]
    (H : Set (InfinitaryHom S T)) : Prop := ∀ x y : S, x ≠ y → ∃ h ∈ H, h x ≠ h y
theorem isSeparatingInfHomSet_def [InfinitarySemiring S] [InfinitarySemiring T]
    (H : Set (InfinitaryHom S T)) :
    IsSeparatingInfHomSet H = ∀ x y : S, x ≠ y → ∃ h ∈ H, h x ≠ h y := by rfl
@[simp] theorem isSeparatingInfHomSet_iff [InfinitarySemiring S] [InfinitarySemiring T]
    {H : Set (InfinitaryHom S T)} :
    IsSeparatingInfHomSet H ↔ ∀ x y : S, x ≠ y → ∃ h ∈ H, h x ≠ h y := by rfl
/-- Elements agreeing under every homomorphism in a separating infinitary set are equal. -/
theorem IsSeparatingInfHomSet.eq_of_forall [InfinitarySemiring S] [InfinitarySemiring T]
    {H : Set (InfinitaryHom S T)} (hH : IsSeparatingInfHomSet H) {x y : S}
    (heq : ∀ h ∈ H, h x = h y) : x = y :=
  by_contra fun hne ↦ let ⟨h, hh, hne'⟩ := hH x y hne; hne' (heq h hh)
end

section
variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}

/-- Finitary separating-homomorphism reduction (`lem-sepHom`). -/
theorem rankEquivFin_iff_forall_mapVal_of_isSeparatingHomSet [Fintype A] [Fintype B] {T : Type t}
    [CommSemiring S] [CommSemiring T] {H : Set (S →+* T)} (hH : IsSeparatingHomSet H)
    (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    (∀ h ∈ H, Interp.RankEquivFin m (πA.mapVal h) a (πB.mapVal h) b) ↔
      Interp.RankEquivFin m πA a πB b := by
  simp only [Interp.rankEquivFin_def, ← Interp.evalFin_comp]
  exact ⟨fun heq φ hφ ↦ hH.eq_of_forall fun h hh ↦ heq h hh φ hφ, fun h _ _ φ hφ ↦ by rw [h φ hφ]⟩
/-- Infinitary separating-homomorphism reduction (`lem-sepHom`). -/
theorem rankEquiv_iff_forall_mapVal_of_isSeparatingInfHomSet {T : Type t} [InfinitarySemiring S]
    [InfinitarySemiring T] {H : Set (InfinitaryHom S T)} (hH : IsSeparatingInfHomSet H)
    (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    (∀ h ∈ H, Interp.RankEquiv m (πA.mapVal h) a (πB.mapVal h) b) ↔
      Interp.RankEquiv m πA a πB b := by
  simp only [Interp.rankEquiv_def, ← Interp.eval_comp]
  exact ⟨fun heq φ hφ ↦ hH.eq_of_forall fun h hh ↦ heq h hh φ hφ, fun h _ _ φ hφ ↦ by rw [h φ hφ]⟩

/-- Duplicator winning strategy predicate for the `m`-turn homomorphism game `HG_m(H, π_A, π_B)`. -/
def HGWin (H : Set (S → BoolSemiring)) (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) : Prop := ∀ h ∈ H,
  OneSidedEFWin m (πA.mapVal h) a (πB.mapVal h) b ∧ OneSidedEFWin m (πB.mapVal h) b (πA.mapVal h) a
theorem hgWin_def (H : Set (S → BoolSemiring)) (m : ℕ) {n : ℕ} (πA : Interp L A S) (a : Fin n → A)
    (πB : Interp L B S) (b : Fin n → B) : HGWin H m πA a πB b = ∀ h ∈ H,
      OneSidedEFWin m (πA.mapVal h) a (πB.mapVal h) b ∧
      OneSidedEFWin m (πB.mapVal h) b (πA.mapVal h) a := by rfl
@[simp] theorem hgWin_iff {H : Set (S → BoolSemiring)} {m n : ℕ} {πA : Interp L A S}
    {a : Fin n → A} {πB : Interp L B S} {b : Fin n → B} : HGWin H m πA a πB b ↔ ∀ h ∈ H,
      OneSidedEFWin m (πA.mapVal h) a (πB.mapVal h) b ∧
      OneSidedEFWin m (πB.mapVal h) b (πA.mapVal h) a := by rfl
private lemma le_antisymm_forall_iff {α β : Type*} [PartialOrder β] {P : α → Prop} {f g : α → β} :
    ((∀ x, P x → f x ≤ g x) ∧ (∀ x, P x → g x ≤ f x)) ↔ ∀ x, P x → f x = g x :=
  ⟨fun ⟨h1, h2⟩ x hx ↦ le_antisymm (h1 x hx) (h2 x hx),
    fun h ↦ ⟨fun _ hx ↦ (h _ hx).le, fun _ hx ↦ (h _ hx).symm.le⟩⟩

/-- Three-way TFAE characterization of `HG_m` on finite interpretations over a semiring with a
separating set of homomorphisms into `BoolSemiring`. -/
theorem hgWin_tfae_fin [Finite (Σ k, L.Relations k)] [Fintype A] [Fintype B] [CommSemiring S]
    {H : Set (S →+* BoolSemiring)} (hH : IsSeparatingHomSet H) (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    [HGWin (DFunLike.coe '' H) m πA a πB b,
     ∀ h ∈ H, h (πB.evalFin (charFormulaOneSided (πA.mapVal h) m a) b) = 1 ∧
       h (πA.evalFin (charFormulaOneSided (πB.mapVal h) m b) a) = 1,
     Interp.RankEquivFin m πA a πB b].TFAE := by
  tfae_have 1 ↔ 2 := by
    simp only [hgWin_iff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      Interp.evalFin_comp]
    exact forall₂_congr fun _ _ ↦ and_congr ((oneSidedEFWin_tfae_bool m _ a _ b).out 1 2)
      ((oneSidedEFWin_tfae_bool m _ b _ a).out 1 2)
  tfae_have 1 ↔ 3 := by
    simp only [hgWin_iff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      oneSidedEFWin_iff_rankLEFin_bool, ← rankEquivFin_iff_forall_mapVal_of_isSeparatingHomSet hH,
      Interp.rankLEFin_def, Interp.rankEquivFin_def]
    exact forall₂_congr fun _ _ ↦ le_antisymm_forall_iff
  tfae_finish
/-- Equivalence between `HG_m` and `≡_m` on finite interpretations via separating homomorphisms. -/
theorem hgWin_iff_rankEquivFin [Finite (Σ k, L.Relations k)] [Fintype A] [Fintype B]
    [CommSemiring S] {H : Set (S →+* BoolSemiring)} (hH : IsSeparatingHomSet H) (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    HGWin (DFunLike.coe '' H) m πA a πB b ↔ Interp.RankEquivFin m πA a πB b :=
  (hgWin_tfae_fin hH m πA a πB b).out 1 3
/-- Infinitary characterization of `HG_m` via separating infinitary homs into `BoolSemiring`. -/
theorem hgWin_iff_rankEquiv [Finite (Σ k, L.Relations k)] [InfinitarySemiring S]
    {H : Set (InfinitaryHom S BoolSemiring)} (hH : IsSeparatingInfHomSet H) (m : ℕ) {n : ℕ}
    (πA : Interp L A S) (a : Fin n → A) (πB : Interp L B S) (b : Fin n → B) :
    HGWin (DFunLike.coe '' H) m πA a πB b ↔ Interp.RankEquiv m πA a πB b := by
  simp only [hgWin_iff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    oneSidedEFWin_iff_rankLE_bool, ← rankEquiv_iff_forall_mapVal_of_isSeparatingInfHomSet hH,
    Interp.rankLE_def, Interp.rankEquiv_def]
  exact forall₂_congr fun _ _ ↦ le_antisymm_forall_iff
end
end HomomorphismGame

/-! ### Appendix A: Incompleteness of `G` and `G_m` on non-model-defining `𝔹`-interpretations -/
section AppendixA

/-- Exposed relational vocabulary `{R₁, R₂}` (`false` for `R₁`, `true` for `R₂`). -/
abbrev pairUnaryLang : Language.{0, 0} where
  Functions _ := Empty; Relations | 1 => Bool | _ => Empty
instance instIsRelationalPairUnaryLang : pairUnaryLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)
instance instFiniteRelationsPairUnaryLang : Finite (Σ k, pairUnaryLang.Relations k) :=
  Finite.of_equiv Bool ⟨fun b ↦ ⟨1, b⟩, fun ⟨1, b⟩ ↦ b, fun _ ↦ rfl, fun ⟨1, _⟩ ↦ rfl⟩

/-- First Appendix A `BoolSemiring`-interpretation over `ℕ`. -/
noncomputable def appAInterpA : Interp pairUnaryLang ℕ BoolSemiring where
  val l := match l.arity, l.rel, l.args with
    | 1, r, args => if !l.pos then 0 else
      if args 0 = 0 then (if !r then 1 else 0) else if args 0 % 2 = 0 then 1 else 0
/-- Second Appendix A `BoolSemiring`-interpretation over `Option ℕ`. -/
noncomputable def appAInterpB : Interp pairUnaryLang (Option ℕ) BoolSemiring where
  val l := match l.arity, l.rel, l.args with
    | 1, _, args => if !l.pos then 0 else
      match args 0 with | none => 1 | some i => if i = 0 then 0 else if i % 2 = 0 then 1 else 0
@[simp] theorem appAInterpA_false (r : Bool) (args : Fin 1 → ℕ) :
    appAInterpA ⟨1, r, false, args⟩ = 0 := by rfl
@[simp] theorem appAInterpA_true (r : Bool) (args : Fin 1 → ℕ) : appAInterpA ⟨1, r, true, args⟩ =
    if args 0 = 0 then (if !r then 1 else 0) else if args 0 % 2 = 0 then 1 else 0 := by rfl
@[simp] theorem appAInterpB_false (r : Bool) (args : Fin 1 → Option ℕ) :
    appAInterpB ⟨1, r, false, args⟩ = 0 := by rfl
@[simp] theorem appAInterpB_true (r : Bool) (args : Fin 1 → Option ℕ) :
    appAInterpB ⟨1, r, true, args⟩ = match args 0 with
      | none => 1 | some i => if i = 0 then 0 else if i % 2 = 0 then 1 else 0 := by rfl
/-- `appAInterpA` is not model-defining. -/
theorem not_isModelDefining_appAInterpA : ¬ appAInterpA.IsModelDefining := fun h ↦
  ((Interp.isModelDefining_iff.mp h ⟨1, true, true, fun _ ↦ 0⟩).mp (by simp))
    (show appAInterpA ⟨1, true, false, fun _ ↦ 0⟩ = 0 by simp)
/-- `appAInterpB` is not model-defining. -/
theorem not_isModelDefining_appAInterpB : ¬ appAInterpB.IsModelDefining := fun h ↦
  ((Interp.isModelDefining_iff.mp h ⟨1, false, true, fun _ ↦ some 0⟩).mp (by simp))
    (show appAInterpB ⟨1, false, false, fun _ ↦ some 0⟩ = 0 by simp)

private lemma pairUnary_map_lit {A B : Type*} (f : A → B) (r pos : Bool) (args : Fin 1 → A) :
    (⟨1, r, pos, args⟩ : InstLiteral pairUnaryLang A).map f = ⟨1, r, pos, f ∘ args⟩ := rfl
private lemma pairUnary_oneSidedEFWin {X Y : Type*} (πX : Interp pairUnaryLang X BoolSemiring)
    (πY : Interp pairUnaryLang Y BoolSemiring)
    (hX0 : ∀ (x : X) (r : Bool), πX ⟨1, r, false, fun _ ↦ x⟩ = 0)
    (hY0 : ∀ (y : Y) (r : Bool), πY ⟨1, r, false, fun _ ↦ y⟩ = 0) {m : ℕ}
    (hf : ∀ {k}, k < m → ∀ v : Fin k → Y,
      ∃ y, (∀ i, v i ≠ y) ∧ ∀ r, πY ⟨1, r, true, fun _ ↦ y⟩ = 1)
    (hb : ∀ {k}, k < m → ∀ u : Fin k → X,
      ∃ x, (∀ i, u i ≠ x) ∧ ∀ r, πX ⟨1, r, true, fun _ ↦ x⟩ = 0) :
    ∀ (r k : ℕ), k + r ≤ m → ∀ {u : Fin k → X} {v : Fin k → Y}, (∀ i j, u i = u j ↔ v i = v j) →
      (∀ i rl, πX ⟨1, rl, true, fun _ ↦ u i⟩ ≤ πY ⟨1, rl, true, fun _ ↦ v i⟩) →
      OneSidedEFWin r πX u πY v
  | r, k, hkr, u, v, heq, hle => by
    have hloc : Interp.LocalLE πX u πY v := Interp.localLE_iff.mpr ⟨heq, fun ⟨1, rl, p, ag⟩ ↦ by
      rw [show ag = fun _ ↦ ag 0 from funext fun i ↦ congrArg ag (Fin.eq_zero i),
        pairUnary_map_lit, pairUnary_map_lit]; simp only [Function.comp_def]
      cases p with | false => rw [hX0, hY0] | true => exact hle (ag 0) rl⟩
    cases r with | zero => exact hloc | succ r =>
      have step x y (h : ∀ i, u i = x ↔ v i = y)
          (hxy : ∀ rl, πX ⟨1, rl, true, fun _ ↦ x⟩ ≤ πY ⟨1, rl, true, fun _ ↦ y⟩) :=
        pairUnary_oneSidedEFWin πX πY hX0 hY0 hf hb r (k + 1) (by omega)
          (u := Fin.snoc u x) (v := Fin.snoc v y)
          (fun a b ↦ a.lastCases (b.lastCases (by simp) fun j ↦ by
            simpa using (eq_comm.trans (h j)).trans eq_comm)
            fun i ↦ b.lastCases (by simpa using h i) fun j ↦ by simpa using heq i j)
          (fun a rl ↦ a.lastCases (by simpa using hxy rl) fun i ↦ by simpa using hle i rl)
      refine ⟨hloc, fun x ↦ ?_, fun y ↦ ?_⟩
      · by_cases hx : ∃ i, u i = x
        · obtain ⟨i, rfl⟩ := hx; exact ⟨v i, step _ _ (fun j ↦ heq j i) (hle i)⟩
        · obtain ⟨y, hyv, hy1⟩ := hf (by omega) v; exact ⟨y, step _ _
            (fun i ↦ iff_of_false (not_exists.mp hx i) (hyv i)) fun rl ↦ by simp [hy1 rl]⟩
      · by_cases hy : ∃ i, v i = y
        · obtain ⟨i, rfl⟩ := hy; exact ⟨u i, step _ _ (fun j ↦ heq j i) (hle i)⟩
        · obtain ⟨x, hxu, hx0⟩ := hb (by omega) u; exact ⟨x, step _ _
            (fun i ↦ iff_of_false (hxu i) (not_exists.mp hy i)) fun rl ↦ by simp [hx0 rl]⟩
private lemma pairUnary_elem_rankEquiv {X Y : Type*} (πX : Interp pairUnaryLang X BoolSemiring)
    (πY : Interp pairUnaryLang Y BoolSemiring) (m : ℕ)
    (hX0 : ∀ (x : X) (r : Bool), πX ⟨1, r, false, fun _ ↦ x⟩ = 0)
    (hY0 : ∀ (y : Y) (r : Bool), πY ⟨1, r, false, fun _ ↦ y⟩ = 0)
    (hX : ∀ ev : Bool, ∀ {k}, k < m → ∀ u : Fin k → X,
      ∃ x, (∀ i, u i ≠ x) ∧ ∀ r, πX ⟨1, r, true, fun _ ↦ x⟩ = if ev then 1 else 0)
    (hY : ∀ ev : Bool, ∀ {k}, k < m → ∀ v : Fin k → Y,
      ∃ y, (∀ i, v i ≠ y) ∧ ∀ r, πY ⟨1, r, true, fun _ ↦ y⟩ = if ev then 1 else 0)
    (φ : NNFFormula pairUnaryLang 0) (hqr : φ.qr ≤ m) :
    πX.eval φ Fin.elim0 = πY.eval φ Fin.elim0 :=
  le_antisymm ((Interp.rankLE_def _ _ _ _ _).mp ((pairUnary_oneSidedEFWin πX πY hX0 hY0
      (fun hk v ↦ by simpa using hY true hk v) (fun hk u ↦ by simpa using hX false hk u) m 0
      (by omega) (fun i ↦ i.elim0) (fun i ↦ i.elim0)).rankLE
      isInfNIdempotent_one_latticeSemiring) φ hqr)
    ((Interp.rankLE_def _ _ _ _ _).mp ((pairUnary_oneSidedEFWin πY πX hY0 hX0
      (fun hk u ↦ by simpa using hX true hk u) (fun hk v ↦ by simpa using hY false hk v) m 0
      (by omega) (fun i ↦ i.elim0) (fun i ↦ i.elim0)).rankLE
      isInfNIdempotent_one_latticeSemiring) φ hqr)
private lemma not_efWin_one_of_diff {A : Type w} {B : Type w'}
    (πA : Interp pairUnaryLang A BoolSemiring) (πB : Interp pairUnaryLang B BoolSemiring)
    (x₀ : A) (h0 : πA ⟨1, false, true, fun _ ↦ x₀⟩ ≠ πA ⟨1, true, true, fun _ ↦ x₀⟩)
    (hB : ∀ y : B, πB ⟨1, false, true, fun _ ↦ y⟩ = πB ⟨1, true, true, fun _ ↦ y⟩) :
    ¬ EFWin 1 πA Fin.elim0 πB Fin.elim0 := fun hwin ↦ by
  obtain ⟨y, hy⟩ := ((efWin_succ 0 _ _ _ _).mp hwin).2.1 x₀; rw [efWin_zero] at hy
  have h1 := (Interp.localIso_iff.mp hy).2 ⟨1, false, true, fun _ ↦ 0⟩
  have h2 := (Interp.localIso_iff.mp hy).2 ⟨1, true, true, fun _ ↦ 0⟩
  simp only [pairUnary_map_lit, Function.comp_def, show (0 : Fin 1) = Fin.last 0 from rfl,
    Fin.snoc_last] at h1 h2; exact h0 ((h1.trans (hB y)).trans h2.symm)
/-- Appendix A Proposition (part 1): `appAInterpA` and `appAInterpB` are elementarily
equivalent (`π_A ≡ π_B`). -/
theorem appAInterp_elemEquiv : Interp.ElemEquiv appAInterpA Fin.elim0 appAInterpB Fin.elim0 := by
  rw [Interp.elemEquiv_def]; intro φ
  have fn {n : ℕ} (a : Fin n → ℕ) (ev : Bool) :=
    let z := 2 * (Finset.univ.sup a + 1) + if ev then 2 else 1
    show 0 < z ∧ (z % 2 = 0 ↔ ev = true) ∧ ∀ j, a j ≠ z from
      ⟨by omega, by cases ev <;> simp [z, Nat.mul_add_mod_self_left], fun j ↦ by
        have hj := Finset.le_sup (f := a) (Finset.mem_univ j); cases ev <;> dsimp [z] <;> omega⟩
  exact pairUnary_elem_rankEquiv appAInterpA appAInterpB φ.qr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun ev {_} _ u ↦ let ⟨hz, hev, hne⟩ := fn u ev; ⟨_, hne, fun _ ↦ by
      rw [appAInterpA_true, ite_eq_right_iff.mpr (absurd · hz.ne')]; cases ev <;> simp_all⟩)
    (fun ev {_} _ v ↦ let ⟨hz, hev, hne⟩ := fn (fun i ↦ (v i).getD 0) ev
      ⟨some _, fun j hj ↦ hne j (by rw [hj]; rfl), fun _ ↦ by
        rw [appAInterpB_true]; dsimp; rw [ite_eq_right_iff.mpr (absurd · hz.ne')]
        cases ev <;> simp_all⟩) φ le_rfl
/-- Appendix A Proposition (part 2): Spoiler wins `G_1(appAInterpA, appAInterpB)` by picking `0`. -/
theorem not_efWin_one_appAInterp : ¬ EFWin 1 appAInterpA Fin.elim0 appAInterpB Fin.elim0 :=
  not_efWin_one_of_diff appAInterpA appAInterpB 0 (by simp) fun _ ↦ rfl
/-- Finite restriction `π_A^m` of `appAInterpA` to `{0, ..., 2m}` (Appendix A Corollary). -/
noncomputable def appAFinA (m : ℕ) : Interp pairUnaryLang (Fin (2 * m + 1)) BoolSemiring where
  val l := appAInterpA (l.map Fin.val)
/-- Finite restriction `π_B^m` of `appAInterpB` to `{b_1, ..., b_{2m}}` (Appendix A Corollary). -/
noncomputable def appAFinB (m : ℕ) :
    Interp pairUnaryLang {k : Fin (2 * m + 1) // 0 < k.val} BoolSemiring where
  val l := appAInterpB (l.map fun k ↦ some k.1.val)
@[simp] theorem appAFinA_apply (m : ℕ) (l : InstLiteral pairUnaryLang (Fin (2 * m + 1))) :
    appAFinA m l = appAInterpA (l.map Fin.val) := by rfl
@[simp] theorem appAFinB_apply (m : ℕ)
    (l : InstLiteral pairUnaryLang {k : Fin (2 * m + 1) // 0 < k.val}) :
    appAFinB m l = appAInterpB (l.map fun k ↦ some k.1.val) := by rfl
/-- `appAFinA m` is not model-defining. -/
theorem not_isModelDefining_appAFinA (m : ℕ) : ¬ (appAFinA m).IsModelDefining := fun h ↦
  ((Interp.isModelDefining_iff.mp h ⟨1, true, true, fun _ ↦ 0⟩).mp
    (by simp [appAFinA_apply, pairUnary_map_lit, Function.comp_def]))
    (show (appAFinA m) ⟨1, true, false, fun _ ↦ 0⟩ = 0 by simp [appAFinA_apply, pairUnary_map_lit])
/-- `appAFinB m` is not model-defining for `m > 0`. -/
theorem not_isModelDefining_appAFinB {m : ℕ} (hm : 0 < m) : ¬ (appAFinB m).IsModelDefining := by
  intro h; let z : {k : Fin (2 * m + 1) // 0 < k.val} := ⟨⟨1, by omega⟩, Nat.zero_lt_one⟩
  exact ((Interp.isModelDefining_iff.mp h ⟨1, false, true, fun _ ↦ z⟩).mp
    (by simp [appAFinB_apply, pairUnary_map_lit, Function.comp_def, z]))
    (show (appAFinB m) ⟨1, false, false, fun _ ↦ z⟩ = 0 by simp [appAFinB_apply, pairUnary_map_lit])
/-- Appendix A Corollary: for every `m`, `appAFinA m` and `appAFinB m` are `m`-equivalent. -/
theorem appAFin_rankEquivFin (m : ℕ) :
    Interp.RankEquivFin m (appAFinA m) Fin.elim0 (appAFinB m) Fin.elim0 := by
  have ex {k : ℕ} (hk : k < m) (ev : Bool) (u : Fin k → Fin (2 * m + 1)) :
      ∃ x : Fin (2 * m + 1), 0 < x.val ∧ (x.val % 2 = 0 ↔ ev = true) ∧ ∀ i, u i ≠ x := by
    let f : Fin m → Fin (2 * m + 1) := fun j ↦ ⟨2 * j.val + if ev then 2 else 1,
      by cases ev <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
    have hinj : Function.Injective f := fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
    obtain ⟨x, hxF, hxU⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          exact Finset.card_image_le.trans_lt (by simpa using hk) :
        (Finset.univ.image u).card < (Finset.univ.image f).card)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxF
    exact ⟨f j, by cases ev <;> simp [f], by cases ev <;> simp [f, Nat.mul_add_mod_self_left],
      fun i h ↦ hxU (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)⟩
  rw [Interp.rankEquivFin_def]; intro φ hqr; simp only [← Interp.eval_eq_evalFin]
  exact pairUnary_elem_rankEquiv (appAFinA m) (appAFinB m) m (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun ev {_} hk u ↦ let ⟨x, hxpos, hxev, hxu⟩ := ex hk ev u; ⟨x, hxu, fun _ ↦ by
      cases ev <;> simp [appAFinA_apply, pairUnary_map_lit, Function.comp_def, hxpos.ne', hxev]⟩)
    (fun ev {_} hk v ↦ let ⟨x, hxpos, hxev, hxv⟩ := ex hk ev (fun i ↦ (v i).1)
      ⟨⟨x, hxpos⟩, fun i h ↦ hxv i (congrArg Subtype.val h), fun _ ↦ by
        cases ev <;> simp [appAFinB_apply, pairUnary_map_lit, Function.comp_def, hxpos.ne', hxev]⟩)
    φ hqr
/-- Appendix A Corollary: for every `m`, Spoiler wins `G_1(appAFinA m, appAFinB m)`. -/
theorem not_efWin_one_appAFin (m : ℕ) : ¬ EFWin 1 (appAFinA m) Fin.elim0 (appAFinB m) Fin.elim0 :=
  not_efWin_one_of_diff (appAFinA m) (appAFinB m) 0
    (by simp [appAFinA_apply, pairUnary_map_lit, Function.comp_def]) fun _ ↦ rfl
/-- Appendix A Corollary: for every `m > 0`, Spoiler wins `G_m(appAFinA m, appAFinB m)`, so
`G_m` is incomplete for `≡_m` on non-model-defining finite `BoolSemiring`-interpretations. -/
theorem not_efWin_appAFin {m : ℕ} (hm : 0 < m) :
    ¬ EFWin m (appAFinA m) Fin.elim0 (appAFinB m) Fin.elim0 :=
  fun hwin ↦ not_efWin_one_appAFin m (hwin.mono hm)
end AppendixA

end Papers.arxiv_2308_04910
