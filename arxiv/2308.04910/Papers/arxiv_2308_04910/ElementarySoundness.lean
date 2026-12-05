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

public import Papers.arxiv_2308_04910.Games
public import Papers.arxiv_2308_04910.ProvenanceSemirings
public import Papers.arxiv_2308_04910.Semirings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ENat.BigOperators

/-!
# Soundness of the Unrestricted Ehrenfeucht–Fraïssé Game `G`

Soundness of `G` for `≡` on `n`-idempotent semirings, `ℕ∞`, and `𝕊^∞[X]`, and unboundedness of
`t(m)` on `ℕ∞`, from Section 4.1 (`subsec:soundG`, `BrinkeGraedelMrkonjic.tex` L1134–1356) of
Brinke, Grädel, and Mrkonjić (`arXiv:2308.04910v1`), proved under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2308_04910
open FirstOrder
universe u u' v w w' s

/-! ### Proposition `thm-soundWXG`: `n`-idempotent semirings and `𝕎[X]` -/

section SoundWXG
private lemma localIso_comp_map {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {k k' : ℕ} {πA : Interp L A S} {a : Fin k' → A} {πB : Interp L B S} {b : Fin k' → B}
    (σ : Fin k → Fin k') (h : Interp.LocalIso πA a πB b) :
    Interp.LocalIso πA (a ∘ σ) πB (b ∘ σ) :=
  let ⟨heq, hlit⟩ := Interp.localIso_iff.mp h
  Interp.localIso_iff.mpr ⟨fun i j ↦ heq (σ i) (σ j),
    fun l ↦ by simpa [InstLiteral.map_comp] using hlit (l.map σ)⟩

/-- Reindexing tuples along `σ : Fin k → Fin k'` preserves `EFWin r`. -/
theorem EFWin.comp_map {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {k k' r : ℕ} {πA : Interp L A S} {a : Fin k' → A} {πB : Interp L B S} {b : Fin k' → B}
    (σ : Fin k → Fin k') (h : EFWin r πA a πB b) : EFWin r πA (a ∘ σ) πB (b ∘ σ) := by
  induction r generalizing k k' with
  | zero => rw [efWin_zero] at h ⊢; exact localIso_comp_map σ h
  | succ r ih =>
    rw [efWin_succ] at h ⊢
    let σ' : Fin (k + 1) → Fin (k' + 1) := Fin.lastCases (Fin.last k') fun i ↦ (σ i).castSucc
    have hA (x : A) : Fin.snoc a x ∘ σ' = Fin.snoc (a ∘ σ) x :=
      funext fun i ↦ Fin.lastCases (by simp [σ']) (fun j ↦ by simp [σ']) i
    have hB (y : B) : Fin.snoc b y ∘ σ' = Fin.snoc (b ∘ σ) y :=
      funext fun i ↦ Fin.lastCases (by simp [σ']) (fun j ↦ by simp [σ']) i
    exact ⟨localIso_comp_map σ h.1,
      fun x ↦ let ⟨y, hy⟩ := h.2.1 x; ⟨y, by simpa [hA x, hB y] using ih σ' hy⟩,
      fun y ↦ let ⟨x, hx⟩ := h.2.2 y; ⟨x, by simpa [hA x, hB y] using ih σ' hx⟩⟩

private lemma efWin_append {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {πA : Interp L A S} {πB : Interp L B S} :
    ∀ {k c r : ℕ} {a : Fin k → A} {b : Fin k → B} (xs : Fin c → A),
      EFWin (c + r) πA a πB b → ∃ ys : Fin c → B, EFWin r πA (Fin.append a xs) πB (Fin.append b ys)
  | _, 0, r, a, b, xs, h => ⟨Fin.elim0, by
      have hA : Fin.append a xs = a := funext fun i ↦ Fin.append_left a xs i
      have hB : Fin.append b Fin.elim0 = b := funext fun i ↦ Fin.append_left b Fin.elim0 i
      rw [hA, hB]; rwa [Nat.zero_add] at h⟩
  | _, c + 1, r, a, b, xs, h => by
    obtain ⟨ys₀, hys₀⟩ := efWin_append (Fin.init xs)
      (by rwa [show c + (r + 1) = (c + 1) + r by omega])
    rw [efWin_succ] at hys₀; obtain ⟨y, hy⟩ := hys₀.2.1 (xs (Fin.last c))
    refine ⟨Fin.snoc ys₀ y, ?_⟩; simp only [← Fin.append_snoc, Fin.snoc_init_self] at hy; exact hy

private lemma efWin_snoc_of_append {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {k c r : ℕ} {πA : Interp L A S} {a : Fin k → A} {xs : Fin c → A}
    {πB : Interp L B S} {b : Fin k → B} {ys : Fin c → B}
    (h : EFWin r πA (Fin.append a xs) πB (Fin.append b ys)) (i : Fin c) :
    EFWin r πA (Fin.snoc a (xs i)) πB (Fin.snoc b (ys i)) := by
  let σ : Fin (k + 1) → Fin (k + c) := Fin.lastCases (Fin.natAdd k i) (Fin.castAdd c)
  have hA : Fin.append a xs ∘ σ = Fin.snoc a (xs i) :=
    funext fun j ↦ Fin.lastCases (by simp [σ]) (fun l ↦ by simp [σ]) j
  have hB : Fin.append b ys ∘ σ = Fin.snoc b (ys i) :=
    funext fun j ↦ Fin.lastCases (by simp [σ]) (fun l ↦ by simp [σ]) j
  simpa [hA, hB] using h.comp_map σ

private lemma injective_of_localIso_append {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {S : Type s} {k c : ℕ} {πA : Interp L A S} {a : Fin k → A} {xs : Fin c → A}
    {πB : Interp L B S} {b : Fin k → B} {ys : Fin c → B} (hxs : Function.Injective xs)
    (hloc : Interp.LocalIso πA (Fin.append a xs) πB (Fin.append b ys)) :
    Function.Injective ys := fun i j hij ↦ by
  have heq := (Interp.localIso_iff.mp hloc).1 (Fin.natAdd k i) (Fin.natAdd k j)
  simp only [Fin.append_right] at heq; exact hxs (heq.mpr hij)

private lemma cgWin_forth_of_efWin_mul {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {n m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S} {b : Fin k → B}
    (ih : ∀ {a' : Fin (k + 1) → A} {b' : Fin (k + 1) → B},
      EFWin (n * m) πA a' πB b' → CGWin n m πA a' πB b')
    (hw : EFWin (n * (m + 1)) πA a πB b) (X : Set A) (hX : ENat.card X ≤ n) :
    ∃ Y : Set B, Nonempty (X ≃ Y) ∧
      ∀ y ∈ Y, ∃ x ∈ X, CGWin n m πA (Fin.snoc a x) πB (Fin.snoc b y) := by
  classical
  have _ : Finite X := ENat.card_lt_top.mp (lt_of_le_of_lt hX (ENat.natCast_lt_top n))
  let _ := Fintype.ofFinite X
  have hcn : Fintype.card X ≤ n := by
    rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at hX; exact hX
  let eX : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let f : Fin (Fintype.card X) ↪ A := eX.toEmbedding.trans (Function.Embedding.subtype _)
  obtain ⟨ys, hys⟩ := efWin_append f
    (hw.mono (by rw [Nat.mul_succ, Nat.add_comm (n * m) n]; exact Nat.add_le_add_right hcn _))
  let g : Fin (Fintype.card X) ↪ B := ⟨ys, injective_of_localIso_append f.injective hys.localIso⟩
  refine ⟨Set.range g, ⟨eX.symm.trans (Equiv.ofInjective g g.injective)⟩, ?_⟩
  rintro y ⟨i, rfl⟩; exact ⟨f i, (eX i).2, ih (efWin_snoc_of_append hys i)⟩

/-- Duplicator's winning strategy in `G_{nm}` yields one in `CG_m^n` (`L1150–1158`). -/
theorem cgWin_of_efWin_mul {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s} :
    ∀ {n m k : ℕ} {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S} {b : Fin k → B},
      EFWin (n * m) πA a πB b → CGWin n m πA a πB b
  | _, 0, _, _, _, _, _, h => by rw [cgWin_zero]; rw [Nat.mul_zero, efWin_zero] at h; exact h
  | n, m + 1, _, πA, a, πB, b, h => by
    rw [cgWin_succ]
    refine ⟨h.localIso, cgWin_forth_of_efWin_mul cgWin_of_efWin_mul h, fun Y hY ↦ ?_⟩
    obtain ⟨X, ⟨eYX⟩, hX⟩ :=
      cgWin_forth_of_efWin_mul (fun hw ↦ (cgWin_of_efWin_mul hw.symm).symm) h.symm Y hY
    exact ⟨X, ⟨eYX.symm⟩, fun x hx ↦ let ⟨y, hy, hw⟩ := hX x hx; ⟨y, hy, hw.symm⟩⟩

/-- Tuple-level soundness of `G_{nm}` for `≡_m` on `n`-idempotent infinitary semirings
(`BrinkeGraedelMrkonjic.tex` L1150–1152). -/
theorem rankEquiv_of_efWin_mul_of_isInfNIdempotent {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {S : Type s} [InfinitarySemiring S] {n m k : ℕ} (hn : IsInfNIdempotent S n)
    {πA : Interp L A S} {a : Fin k → A} {πB : Interp L B S} {b : Fin k → B}
    (hwin : EFWin (n * m) πA a πB b) : Interp.RankEquiv m πA a πB b :=
  (cgWin_of_efWin_mul hwin).rankEquiv hn

/-- **Proposition (`thm-soundWXG`)**: `G` is sound for `≡` on every `n`-idempotent infinitary
semiring (`BrinkeGraedelMrkonjic.tex` L1150–1152). -/
theorem gSound_of_isInfNIdempotent {S : Type s} [InfinitarySemiring S] {n : ℕ}
    (hn : IsInfNIdempotent S n) : GSound S := fun _ _ _ _ _ _ _ _ _ _ _ hwin ↦
  Interp.elemEquiv_iff_forall_rankEquiv.mpr fun m ↦
    rankEquiv_of_efWin_mul_of_isInfNIdempotent hn ((efUnrestrictedWin_iff.mp hwin) (n * m))

/-- `G` is sound for `≡` on `𝕎[X]` for every finite `X` (`L1150–1152`, `L1354–1356`). -/
theorem gSound_whySemiring (X : Type u) [Fintype X] : GSound (WhySemiring X) :=
  gSound_of_isInfNIdempotent (isInfNIdempotent_whySemiring X)
end SoundWXG

/-! ### Unboundedness of `t(m)` on `ℕ∞` -/

section ENatUnbounded
/-- Canonical interpretation of the empty vocabulary `Language.empty` on any carrier. -/
def emptyInterp {A : Type w} {S : Type s} : Interp Language.empty A S where
  val l := isEmptyElim l.rel

/-- Empty-vocabulary interpretations are trivially model-defining. -/
theorem emptyInterp_isModelDefining {A : Type w} {S : Type s} [Zero S] :
    (emptyInterp : Interp Language.empty A S).IsModelDefining :=
  Interp.isModelDefining_iff.mpr fun l ↦ isEmptyElim l.rel

private lemma localIso_emptyInterp_iff {A : Type w} {B : Type w'} {S : Type s} {n : ℕ}
    (a : Fin n → A) (b : Fin n → B) :
    Interp.LocalIso (emptyInterp : Interp Language.empty A S) a
      (emptyInterp : Interp Language.empty B S) b ↔ ∀ i j : Fin n, a i = a j ↔ b i = b j :=
  Interp.localIso_iff.trans (and_iff_left fun l ↦ isEmptyElim l.rel)

private lemma efWin_emptyInterp_step {A : Type w} {B : Type w'} [Fintype B] {r n : ℕ}
    (a : Fin n → A) (b : Fin n → B) (h : ∀ i j : Fin n, a i = a j ↔ b i = b j)
    (hB : n + (r + 1) ≤ Fintype.card B) (x : A) :
    ∃ y : B, ∀ i j : Fin (n + 1),
      Fin.snoc (α := fun _ ↦ A) a x i = Fin.snoc (α := fun _ ↦ A) a x j ↔
      Fin.snoc (α := fun _ ↦ B) b y i = Fin.snoc (α := fun _ ↦ B) b y j := by
  classical
  by_cases hx : ∃ i : Fin n, a i = x
  · obtain ⟨i₀, rfl⟩ := hx; refine ⟨b i₀, fun i j ↦ ?_⟩
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [h]
  · push Not at hx
    have hnot : ¬ (Finset.univ : Finset B) ⊆ Finset.univ.image b := fun hsub ↦ by
      have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at hc; omega
    obtain ⟨y, -, hy⟩ := Finset.not_subset.mp hnot
    have hy' : ∀ i : Fin n, b i ≠ y := fun i hi ↦
      hy (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
    refine ⟨y, fun i j ↦ ?_⟩
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [hx, hy', fun i ↦ (hx i).symm, fun i ↦ (hy' i).symm, h]

private lemma efWin_emptyInterp_of_card_le {A : Type w} {B : Type w'} [Fintype A] [Fintype B]
    {S : Type s} : ∀ (r : ℕ) {n : ℕ} (a : Fin n → A) (b : Fin n → B),
      (∀ i j : Fin n, a i = a j ↔ b i = b j) → n + r ≤ Fintype.card A → n + r ≤ Fintype.card B →
      EFWin r (emptyInterp : Interp Language.empty A S) a
        (emptyInterp : Interp Language.empty B S) b
  | 0, _, a, b, h, _, _ => by rw [efWin_zero]; exact (localIso_emptyInterp_iff a b).mpr h
  | r + 1, _, a, b, h, hA, hB => by
    rw [efWin_succ]; refine ⟨(localIso_emptyInterp_iff a b).mpr h, fun x ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨y, h'⟩ := efWin_emptyInterp_step a b h hB x
      exact ⟨y, efWin_emptyInterp_of_card_le r _ _ h' (by omega) (by omega)⟩
    · obtain ⟨x, h'⟩ := efWin_emptyInterp_step b a (fun i j ↦ (h i j).symm) hA y
      exact ⟨x, efWin_emptyInterp_of_card_le r _ _ (fun i j ↦ (h' i j).symm) (by omega) (by omega)⟩

/-- Pure sets of size `t m + 1` and `t m + 2` give model-defining `ℕ∞`-interpretations where
Duplicator wins `G_{t(m)}` yet `≡_m` fails (`BrinkeGraedelMrkonjic.tex` L1162–1170). -/
theorem enat_efWin_bound_unbounded (t : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    EFWin (t m) (emptyInterp : Interp Language.empty (Fin (t m + 1)) ℕ∞) Fin.elim0
      (emptyInterp : Interp Language.empty (Fin (t m + 2)) ℕ∞) Fin.elim0 ∧
    ¬ Interp.RankEquiv m (emptyInterp : Interp Language.empty (Fin (t m + 1)) ℕ∞) Fin.elim0
      (emptyInterp : Interp Language.empty (Fin (t m + 2)) ℕ∞) Fin.elim0 := by
  refine ⟨efWin_emptyInterp_of_card_le (t m) Fin.elim0 Fin.elim0 (fun i ↦ i.elim0)
      (by simp) (by simp), fun heq ↦ ?_⟩
  let ψ : NNFFormula Language.empty 0 := .ex (.eq 0 0)
  rw [Interp.rankEquiv_def] at heq; have hval := heq ψ (by simpa [ψ] using hm)
  rw [Interp.eval_eq_evalFin, Interp.eval_eq_evalFin] at hval
  simp only [ψ, Interp.evalFin_ex, Interp.evalFin_eq, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hval
  exact absurd (Nat.cast_inj.mp hval) (by omega)

/-- No function `t : ℕ → ℕ` bounds the turns needed for `G` to capture `≡_m` on `ℕ∞`
(`BrinkeGraedelMrkonjic.tex` L1162–1170). -/
theorem no_uniform_efWin_bound_enat :
    ¬ ∃ t : ℕ → ℕ, ∀ m : ℕ, 1 ≤ m →
      InfInterpImplies ℕ∞ (EFWin (t m) · Fin.elim0 · Fin.elim0)
        (Interp.RankEquiv m · Fin.elim0 · Fin.elim0) := by
  rintro ⟨t, ht⟩
  exact (enat_efWin_bound_unbounded t le_rfl).2 <|
    ht 1 le_rfl (emptyInterp : Interp Language.empty (Fin (t 1 + 1)) ℕ∞)
      (emptyInterp : Interp Language.empty (Fin (t 1 + 2)) ℕ∞)
      emptyInterp_isModelDefining emptyInterp_isModelDefining
      (enat_efWin_bound_unbounded t le_rfl).1
end ENatUnbounded

/-! ### Shared enumeration and back-move helpers for `ℕ∞` and `𝕊^∞[X]` -/

private lemma exists_fin_embedding_of_le_enatCard {α : Type w} {k : ℕ}
    (hk : (k : ℕ∞) ≤ ENat.card α) : Nonempty (Fin k ↪ α) := by
  classical
  by_cases hfin : Finite α
  · let _ := Fintype.ofFinite α
    have hc : k ≤ Fintype.card α := by
      rw [ENat.card_eq_coe_fintype_card, Nat.cast_le] at hk; exact hk
    exact ⟨(Fin.castLEOrderEmb hc).toEmbedding.trans (Fintype.equivFin α).symm.toEmbedding⟩
  · have _ : Infinite α := not_finite_iff_infinite.mp hfin
    exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding α)⟩

private lemma card_subtype_lt_of_forall_finset {A : Type w} {P : A → Prop} {k : ℕ}
    (hk : ∀ s : Finset A, (∀ x ∈ s, P x) → s.card < k) :
    ∃ (c : ℕ) (_ : c < k) (xs : Fin c ↪ A), Set.range xs = {x | P x} := by
  classical
  have hlt : ENat.card {x : A // P x} < (k : ℕ∞) := by
    by_contra hge; obtain ⟨f⟩ := exists_fin_embedding_of_le_enatCard (not_lt.mp hge)
    have hc := hk (Finset.univ.map (f.trans (Function.Embedding.subtype _))) fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx; exact (f i).2
    simp at hc
  have _ : Finite {x : A // P x} := ENat.card_lt_top.mp (lt_of_lt_of_le hlt le_top)
  let _ := Fintype.ofFinite {x : A // P x}; let e := (Fintype.equivFin {x : A // P x}).symm
  refine ⟨Fintype.card {x : A // P x}, by simpa [ENat.card_eq_coe_fintype_card] using hlt,
    e.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  ext x; simp only [Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    Function.Embedding.coe_subtype, Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

private lemma efWin_append_lt {L : Language.{u, v}} {A : Type w} {B : Type w'} {S : Type s}
    {n m k c : ℕ} {πA : Interp L A S} {a : Fin n → A} {πB : Interp L B S}
    {b : Fin n → B} (hck : c < k) (xs : Fin c ↪ A) (hw : EFWin (k * (m + 1)) πA a πB b) :
    ∃ ys : Fin c ↪ B, EFWin (k * m + 1) πA (Fin.append a xs) πB (Fin.append b ys) := by
  obtain ⟨ys, hys⟩ := efWin_append (r := k * m + 1) xs
    (hw.mono (by rw [Nat.mul_succ, Nat.add_comm (k * m) k]; omega))
  exact ⟨⟨ys, injective_of_localIso_append xs.injective hys.localIso⟩, hys⟩

private lemma efWin_snoc_of_append_back {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {S : Type s} {n c r : ℕ} {πA : Interp L A S} {a : Fin n → A} {xs : Fin c → A}
    {πB : Interp L B S} {b : Fin n → B} {ys : Fin c → B}
    (h : EFWin (r + 1) πA (Fin.append a xs) πB (Fin.append b ys))
    {y₀ : B} (hy₀ : y₀ ∉ Set.range ys) :
    ∃ x₀ : A, x₀ ∉ Set.range xs ∧ EFWin r πA (Fin.snoc a x₀) πB (Fin.snoc b y₀) := by
  rw [efWin_succ] at h; obtain ⟨x₀, hx₀⟩ := h.2.2 y₀
  refine ⟨x₀, fun ⟨i, hi⟩ ↦ hy₀ ⟨i, ?_⟩, ?_⟩
  · have heq := (Interp.localIso_iff.mp hx₀.localIso).1 (Fin.natAdd n i).castSucc (Fin.last (n + c))
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.append_right] at heq; exact heq.mp hi
  · let σ : Fin (n + 1) → Fin ((n + c) + 1) :=
      Fin.lastCases (Fin.last (n + c)) fun j ↦ (Fin.castAdd c j).castSucc
    have hA : Fin.snoc (Fin.append a xs) x₀ ∘ σ = Fin.snoc a x₀ :=
      funext fun j ↦ Fin.lastCases (by simp [σ]) (fun l ↦ by simp [σ]) j
    have hB : Fin.snoc (Fin.append b ys) y₀ ∘ σ = Fin.snoc b y₀ :=
      funext fun j ↦ Fin.lastCases (by simp [σ]) (fun l ↦ by simp [σ]) j
    simpa [hA, hB] using hx₀.comp_map σ

private lemma enatCoordSum_eq_finset_sum_of_outside_zero {B : Type*} {c : ℕ} {f : B → ℕ∞}
    (ys : Fin c ↪ B) (hzero : ∀ y ∉ Set.range ys, f y = 0) :
    enatCoordSum f = ∑ i : Fin c, f (ys i) := by
  classical
  rw [enatCoordSum_def]
  refine le_antisymm (iSup_le fun s ↦ ?_)
    (by simpa using le_iSup (fun t : Finset B ↦ ∑ y ∈ t, f y) (Finset.univ.map ys))
  calc ∑ y ∈ s, f y
    _ = ∑ y ∈ s with y ∈ Set.range ys, f y := by
        symm; exact Finset.sum_filter_of_ne fun y _ hy0 ↦ by by_contra hnr; exact hy0 (hzero y hnr)
    _ ≤ ∑ y ∈ Finset.univ.map ys, f y := Finset.sum_le_sum_of_subset fun y hy ↦
        let ⟨_, ⟨i, hi⟩⟩ := Finset.mem_filter.mp hy; Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩
    _ = ∑ i : Fin c, f (ys i) := by simp

/-! ### Theorem `thm-soundNinfG`: soundness of `G` on `ℕ∞` -/

section SoundNinf
private lemma nat_add_one_le_two_pow : ∀ c : ℕ, c + 1 ≤ 2 ^ c
  | 0 => by decide
  | c + 1 => by have ih := nat_add_one_le_two_pow c; rw [Nat.pow_succ]; omega

private lemma enat_two_le_of_one_lt {x : ℕ∞} (hx : 1 < x) : (2 : ℕ∞) ≤ x := by
  cases x with
  | top => simp
  | coe n =>
    rcases n with _ | _ | n
    · simp at hx
    · simp at hx
    · change ((2 : ℕ) : ℕ∞) ≤ ((n + 2 : ℕ) : ℕ∞); exact Nat.cast_le.mpr (by omega)

private lemma enat_iprod_eq_zero_iff {ι : Type*} (f : ι → ℕ∞) : iprod f = 0 ↔ ∃ i, f i = 0 := by
  refine ⟨fun h0 ↦ ?_, iprod_eq_zero_of_exists_zero⟩
  rw [iprod_enat] at h0; split_ifs at h0 with h
  · exact h
  · have h1 : (1 : ℕ∞) ≤ ⨆ s : Finset ι, ∏ i ∈ s, f i := by
      simpa using le_iSup (fun s : Finset ι ↦ ∏ i ∈ s, f i) ∅
    exact absurd (h0 ▸ h1) (by decide)

private lemma enat_iprod_of_ne_zero {ι : Type*} {f : ι → ℕ∞} (hne : iprod f ≠ 0) :
    iprod f = ⨆ s : Finset ι, ∏ i ∈ s, f i := by
  rw [iprod_enat]; split_ifs with h0
  · exact absurd (iprod_eq_zero_of_exists_zero h0) hne
  · rfl

private lemma enat_iprod_eq_finset_prod_of_outside_one {A : Type*} {c : ℕ}
    {f : A → ℕ∞} (hpos : ∀ x, 1 ≤ f x) (xs : Fin c ↪ A)
    (hone : ∀ x ∉ Set.range xs, f x = 1) (hne : iprod f ≠ 0) :
    iprod f = ∏ i : Fin c, f (xs i) := by
  classical
  rw [enat_iprod_of_ne_zero hne]
  refine le_antisymm (iSup_le fun s ↦ ?_)
    (by simpa using le_iSup (fun t : Finset A ↦ ∏ x ∈ t, f x) (Finset.univ.map xs))
  calc ∏ x ∈ s, f x
    _ = ∏ x ∈ s with x ∈ Set.range xs, f x := by
        symm; exact Finset.prod_filter_of_ne fun x _ hx1 ↦ by by_contra hnr; exact hx1 (hone x hnr)
    _ ≤ ∏ x ∈ Finset.univ.map xs, f x := Finset.prod_le_prod_of_subset_of_one_le
        (fun x hx ↦ let ⟨_, ⟨i, hi⟩⟩ := Finset.mem_filter.mp hx
          Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩) (fun x _ _ ↦ hpos x)
    _ = ∏ i : Fin c, f (xs i) := by simp

private lemma enat_sound_conj_step {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {n m k : ℕ} (hk : 1 ≤ k) {πA : Interp L A ℕ∞} {πB : Interp L B ℕ∞}
    {a : Fin n → A} {b : Fin n → B} {φ₁ φ₂ : NNFFormula L n}
    (hqr₁ : φ₁.qr ≤ m) (hqr₂ : φ₂.qr ≤ m)
    (h1' : ∀ {m'}, φ₁.qr ≤ m' → (πA.eval φ₁ a < (k : ℕ∞) ∨ πB.eval φ₁ b < (k : ℕ∞)) →
      πA.eval φ₁ a ≠ πB.eval φ₁ b → ¬ EFWin (k * m') πA a πB b)
    (h2' : ∀ {m'}, φ₂.qr ≤ m' → (πA.eval φ₂ a < (k : ℕ∞) ∨ πB.eval φ₂ b < (k : ℕ∞)) →
      πA.eval φ₂ a ≠ πB.eval φ₂ b → ¬ EFWin (k * m') πA a πB b)
    (hA : πA.eval (.conj φ₁ φ₂) a < (k : ℕ∞))
    (hne : πA.eval (.conj φ₁ φ₂) a ≠ πB.eval (.conj φ₁ φ₂) b)
    (hw : EFWin (k * m) πA a πB b) : False := by
  simp only [Interp.eval_conj] at hA hne
  by_cases h0 : πA.eval φ₁ a * πA.eval φ₂ a = 0
  · have hBnz : πB.eval φ₁ b * πB.eval φ₂ b ≠ 0 := fun hB0 ↦ hne (h0.trans hB0.symm)
    rcases mul_eq_zero.mp h0 with hz1 | hz2
    · exact h1' hqr₁ (Or.inl (hz1 ▸ Nat.cast_pos.mpr hk))
        (fun h ↦ left_ne_zero_of_mul hBnz (hz1 ▸ h.symm)) hw
    · exact h2' hqr₂ (Or.inl (hz2 ▸ Nat.cast_pos.mpr hk))
        (fun h ↦ right_ne_zero_of_mul hBnz (hz2 ▸ h.symm)) hw
  · have h1lt : πA.eval φ₁ a < (k : ℕ∞) := lt_of_le_of_lt (by
      simpa using mul_le_mul' le_rfl (Order.one_le_iff_ne_zero.mpr (right_ne_zero_of_mul h0))) hA
    have h2lt : πA.eval φ₂ a < (k : ℕ∞) := lt_of_le_of_lt (by
      simpa using mul_le_mul' (Order.one_le_iff_ne_zero.mpr (left_ne_zero_of_mul h0)) le_rfl) hA
    by_cases h1 : πA.eval φ₁ a ≠ πB.eval φ₁ b
    · exact h1' hqr₁ (Or.inl h1lt) h1 hw
    · push Not at h1; exact h2' hqr₂ (Or.inl h2lt) (fun h2 ↦ hne (by rw [h1, h2])) hw

private lemma enat_sound_ex_step {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {n m k : ℕ} (hk : 1 ≤ k) {πA : Interp L A ℕ∞} {πB : Interp L B ℕ∞}
    {a : Fin n → A} {b : Fin n → B} {ψ : NNFFormula L (n + 1)}
    (ih : ∀ {a' : Fin (n + 1) → A} {b' : Fin (n + 1) → B},
      (πA.eval ψ a' < (k : ℕ∞) ∨ πB.eval ψ b' < (k : ℕ∞)) →
      πA.eval ψ a' ≠ πB.eval ψ b' → ¬ EFWin (k * m) πA a' πB b')
    (hltA : πA.eval (.ex ψ) a < (k : ℕ∞))
    (hltAB : πA.eval (.ex ψ) a < πB.eval (.ex ψ) b) : ¬ EFWin (k * (m + 1)) πA a πB b := by
  simp only [Interp.eval_ex] at hltA hltAB; intro hwin
  let fA : A → ℕ∞ := fun x ↦ πA.eval ψ (Fin.snoc a x)
  let fB : B → ℕ∞ := fun y ↦ πB.eval ψ (Fin.snoc b y)
  have hsum_le : ∀ s : Finset A, (∀ x ∈ s, 0 < fA x) → s.card < k := fun s hs ↦ Nat.cast_lt.mp <|
    lt_of_le_of_lt ((by simpa using Finset.sum_le_sum fun x hx ↦
      Order.one_le_iff_pos.mpr (hs x hx) : (s.card : ℕ∞) ≤ ∑ x ∈ s, fA x).trans
      (by rw [isum_enat]; exact le_iSup (fun t : Finset A ↦ ∑ x ∈ t, fA x) s)) hltA
  obtain ⟨c, hck, xs, hrange⟩ := card_subtype_lt_of_forall_finset hsum_le
  obtain ⟨ys, hys⟩ := efWin_append_lt hck xs hwin
  by_cases hdiff : ∃ i : Fin c, fA (xs i) ≠ fB (ys i)
  · obtain ⟨i, hi⟩ := hdiff
    have hfx : fA (xs i) < (k : ℕ∞) := lt_of_le_of_lt
      (by rw [isum_enat]; simpa using le_iSup (fun s : Finset A ↦ ∑ x ∈ s, fA x) {xs i}) hltA
    exact ih (Or.inl hfx) hi ((efWin_snoc_of_append hys i).mono (by omega))
  · push Not at hdiff
    have hfA_zero : ∀ x ∉ Set.range xs, fA x = 0 := fun x hx ↦ by
      rw [hrange] at hx; exact nonpos_iff_eq_zero.mp (not_lt.mp hx)
    have hisumA : isum fA = ∑ i : Fin c, fB (ys i) := by
      rw [isum_enat, ← enatCoordSum_def, enatCoordSum_eq_finset_sum_of_outside_zero xs hfA_zero]
      exact Finset.sum_congr rfl fun i _ ↦ hdiff i
    obtain ⟨y₀, hy₀_nr, hy₀_pos⟩ : ∃ y₀ : B, y₀ ∉ Set.range ys ∧ 0 < fB y₀ := by
      by_contra hno; push Not at hno
      have heq := enatCoordSum_eq_finset_sum_of_outside_zero ys
        fun y hy ↦ nonpos_iff_eq_zero.mp (hno y hy)
      have hlt' := hisumA ▸ hltAB
      rw [isum_enat, ← enatCoordSum_def] at hlt'; exact hlt'.ne heq.symm
    obtain ⟨x₀, hx₀_nr, hsub⟩ := efWin_snoc_of_append_back hys hy₀_nr
    have hfAx₀ : πA.eval ψ (Fin.snoc a x₀) = 0 := hfA_zero x₀ hx₀_nr
    exact ih (Or.inl (hfAx₀ ▸ Nat.cast_pos.mpr hk)) (fun h ↦ hy₀_pos.ne (hfAx₀.symm.trans h)) hsub

private lemma enat_sound_all_zero_step {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {n m k : ℕ} (hk : 1 ≤ k) {πA : Interp L A ℕ∞} {πB : Interp L B ℕ∞}
    {a : Fin n → A} {b : Fin n → B} {ψ : NNFFormula L (n + 1)}
    (ih : ∀ {x : A} {y : B},
      (πA.eval ψ (Fin.snoc a x) < (k : ℕ∞) ∨ πB.eval ψ (Fin.snoc b y) < (k : ℕ∞)) →
      πA.eval ψ (Fin.snoc a x) ≠ πB.eval ψ (Fin.snoc b y) →
      ¬ EFWin (k * m) πA (Fin.snoc a x) πB (Fin.snoc b y))
    (hA0 : iprod (fun x ↦ πA.eval ψ (Fin.snoc a x)) = 0)
    (hBne : iprod (fun y ↦ πB.eval ψ (Fin.snoc b y)) ≠ 0)
    (hw : EFWin (k * (m + 1)) πA a πB b) : False := by
  obtain ⟨x₀, hx₀⟩ := (enat_iprod_eq_zero_iff _).mp hA0
  have hw1 : EFWin (k * m + 1) πA a πB b := hw.mono (by rw [Nat.mul_succ]; omega)
  rw [efWin_succ] at hw1; obtain ⟨y₀, hy₀⟩ := hw1.2.1 x₀
  exact ih (Or.inl (hx₀ ▸ Nat.cast_pos.mpr hk))
    (fun h ↦ hBne (iprod_eq_zero_of_exists_zero ⟨y₀, hx₀ ▸ h.symm⟩)) hy₀

private lemma enat_sound_all_step {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {n m k : ℕ} {πA : Interp L A ℕ∞} {πB : Interp L B ℕ∞}
    {a : Fin n → A} {b : Fin n → B} {ψ : NNFFormula L (n + 1)}
    (ih : ∀ {a' : Fin (n + 1) → A} {b' : Fin (n + 1) → B},
      (πA.eval ψ a' < (k : ℕ∞) ∨ πB.eval ψ b' < (k : ℕ∞)) →
      πA.eval ψ a' ≠ πB.eval ψ b' → ¬ EFWin (k * m) πA a' πB b')
    (hposA : ∀ x : A, 1 ≤ πA.eval ψ (Fin.snoc a x))
    (hposB : ∀ y : B, 1 ≤ πB.eval ψ (Fin.snoc b y))
    (hltA : πA.eval (.all ψ) a < (k : ℕ∞))
    (hltAB : πA.eval (.all ψ) a < πB.eval (.all ψ) b) : ¬ EFWin (k * (m + 1)) πA a πB b := by
  simp only [Interp.eval_all] at hltA hltAB; intro hwin
  let fA : A → ℕ∞ := fun x ↦ πA.eval ψ (Fin.snoc a x)
  let fB : B → ℕ∞ := fun y ↦ πB.eval ψ (Fin.snoc b y)
  have hfAne : iprod fA ≠ 0 := mt (enat_iprod_eq_zero_iff fA).mp
    (not_exists.mpr fun x ↦ Order.one_le_iff_ne_zero.mp (hposA x))
  have hfBne : iprod fB ≠ 0 := (lt_of_le_of_lt zero_le hltAB).ne'
  have hk2 : 2 ≤ k := Nat.succ_le_of_lt <| Nat.cast_lt.mp <| lt_of_le_of_lt
    (by rw [enat_iprod_of_ne_zero hfAne]; simpa using le_iSup (fun s : Finset A ↦ ∏ x ∈ s, fA x) ∅)
    hltA
  have hprod_le : ∀ s : Finset A, (∀ x ∈ s, 1 < fA x) → s.card < k - 1 := fun s hs ↦ by
    have h2 : (2 : ℕ∞) ^ s.card ≤ ∏ x ∈ s, fA x := by
      rw [show (2 : ℕ∞) ^ s.card = ∏ _x ∈ s, (2 : ℕ∞) by simp]
      exact Finset.prod_le_prod fun x hx ↦ enat_two_le_of_one_lt (hs x hx)
    have h3 : ∏ x ∈ s, fA x ≤ iprod fA := by
      rw [enat_iprod_of_ne_zero hfAne]; exact le_iSup (fun t : Finset A ↦ ∏ x ∈ t, fA x) s
    have hpow : ((s.card + 1 : ℕ) : ℕ∞) ≤ (2 : ℕ∞) ^ s.card := by
      simpa using Nat.cast_le (α := ℕ∞).mpr (nat_add_one_le_two_pow s.card)
    have hk' := Nat.cast_lt.mp (lt_of_le_of_lt (hpow.trans (h2.trans h3)) hltA); omega
  obtain ⟨c, hck1, xs, hrange⟩ := card_subtype_lt_of_forall_finset hprod_le
  obtain ⟨ys, hys⟩ := efWin_append_lt (by omega : c < k) xs hwin
  by_cases hdiff : ∃ i : Fin c, fA (xs i) ≠ fB (ys i)
  · obtain ⟨i, hi⟩ := hdiff
    have hfx : fA (xs i) < (k : ℕ∞) := lt_of_le_of_lt (by
      rw [enat_iprod_of_ne_zero hfAne]
      simpa using le_iSup (fun s : Finset A ↦ ∏ x ∈ s, fA x) {xs i}) hltA
    exact ih (Or.inl hfx) hi ((efWin_snoc_of_append hys i).mono (by omega))
  · push Not at hdiff
    have hfA_one : ∀ x ∉ Set.range xs, fA x = 1 := fun x hx ↦ by
      rw [hrange] at hx; exact le_antisymm (not_lt.mp hx) (hposA x)
    have hiprodA : iprod fA = ∏ i : Fin c, fB (ys i) := by
      rw [enat_iprod_eq_finset_prod_of_outside_one hposA xs hfA_one hfAne]
      exact Finset.prod_congr rfl fun i _ ↦ hdiff i
    obtain ⟨y₀, hy₀_nr, hy₀_gt⟩ : ∃ y₀ : B, y₀ ∉ Set.range ys ∧ 1 < fB y₀ := by
      by_contra hno; push Not at hno
      have heq := enat_iprod_eq_finset_prod_of_outside_one hposB ys
        (fun y hy ↦ le_antisymm (hno y hy) (hposB y)) hfBne
      exact (hiprodA ▸ hltAB).ne heq.symm
    obtain ⟨x₀, hx₀_nr, hsub⟩ := efWin_snoc_of_append_back hys hy₀_nr
    have hfAx₀ : πA.eval ψ (Fin.snoc a x₀) = 1 := hfA_one x₀ hx₀_nr
    exact ih (Or.inl (hfAx₀ ▸ (by exact_mod_cast hk2 : (1 : ℕ∞) < (k : ℕ∞))))
      (fun h ↦ hy₀_gt.ne (hfAx₀.symm.trans h)) hsub

/-- **Theorem (`thm-soundNinfG`)**: on `ℕ∞`, if `φ` separates `(π_A, ā)` from `(π_B, b̄)` with
`qr(φ) ≤ m` and `min(π_A⟦φ(ā)⟧, π_B⟦φ(b̄)⟧) < k` (`k ≥ 1`), then Spoiler wins
`G_{km}(π_A, ā, π_B, b̄)` (`BrinkeGraedelMrkonjic.tex` L1186–1189). -/
theorem not_efWin_mul_of_eval_enat_lt {L : Language.{u, v}} {A : Type w} {B : Type w'}
    {k : ℕ} (hk : 1 ≤ k) {πA : Interp L A ℕ∞} {πB : Interp L B ℕ∞} :
    ∀ {n m : ℕ} {a : Fin n → A} {b : Fin n → B} (φ : NNFFormula L n),
      φ.qr ≤ m → (πA.eval φ a < (k : ℕ∞) ∨ πB.eval φ b < (k : ℕ∞)) →
      πA.eval φ a ≠ πB.eval φ b → ¬ EFWin (k * m) πA a πB b := by
  intro n m a b φ hqr hlt hne hwin
  induction φ generalizing m with
  | verum | falsum => simp at hne
  | eq i j | ne i j => classical simp [(Interp.localIso_iff.mp hwin.localIso).1 i j] at hne
  | lit l => simp [(Interp.localIso_iff.mp hwin.localIso).2 l] at hne
  | disj φ₁ φ₂ ih₁ ih₂ =>
    simp only [NNFFormula.qr_disj, max_le_iff] at hqr; simp only [Interp.eval_disj] at hlt hne
    have hdisj : πA.eval φ₁ a ≠ πB.eval φ₁ b ∨ πA.eval φ₂ a ≠ πB.eval φ₂ b := by
      by_contra hboth; push Not at hboth; exact hne (by rw [hboth.1, hboth.2])
    rcases hlt with hA | hB
    · exact hdisj.elim (fun h1 ↦ ih₁ hqr.1 (Or.inl (lt_of_le_of_lt le_self_add hA)) h1 hwin)
        (fun h2 ↦ ih₂ hqr.2 (Or.inl (lt_of_le_of_lt le_add_self hA)) h2 hwin)
    · exact hdisj.elim (fun h1 ↦ ih₁ hqr.1 (Or.inr (lt_of_le_of_lt le_self_add hB)) h1 hwin)
        (fun h2 ↦ ih₂ hqr.2 (Or.inr (lt_of_le_of_lt le_add_self hB)) h2 hwin)
  | conj φ₁ φ₂ ih₁ ih₂ =>
    simp only [NNFFormula.qr_conj, max_le_iff] at hqr
    rcases hlt with hA | hB
    · exact enat_sound_conj_step hk hqr.1 hqr.2 ih₁ ih₂ hA hne hwin
    · exact enat_sound_conj_step hk hqr.1 hqr.2
        (fun hq hl hn hw ↦ ih₁ hq hl.symm hn.symm hw.symm)
        (fun hq hl hn hw ↦ ih₂ hq hl.symm hn.symm hw.symm) hB hne.symm hwin.symm
  | ex ψ ih =>
    cases m with
    | zero => simp at hqr
    | succ m =>
      simp only [NNFFormula.qr_ex, Nat.add_le_add_iff_right] at hqr
      rcases lt_or_gt_of_ne hne with hltAB | hgtAB
      · exact enat_sound_ex_step hk (fun hl hn ↦ ih hqr hl hn)
          (hlt.elim id (fun hB ↦ lt_trans hltAB hB)) hltAB hwin
      · exact enat_sound_ex_step hk (fun hl hn hw ↦ ih hqr hl.symm hn.symm hw.symm)
          (hlt.elim (fun hA ↦ lt_trans hgtAB hA) id) hgtAB hwin.symm
  | all ψ ih =>
    cases m with
    | zero => simp at hqr
    | succ m =>
      simp only [NNFFormula.qr_all, Nat.add_le_add_iff_right] at hqr
      by_cases hzero : iprod (fun x ↦ πA.eval ψ (Fin.snoc a x)) = 0 ∨
          iprod (fun y ↦ πB.eval ψ (Fin.snoc b y)) = 0
      · rw [Interp.eval_all, Interp.eval_all] at hne
        rcases hzero with hA0 | hB0
        · exact enat_sound_all_zero_step hk (fun hl hn hw ↦ ih hqr hl hn hw) hA0
            (fun h ↦ hne (hA0.trans h.symm)) hwin
        · exact enat_sound_all_zero_step hk (fun hl hn hw ↦ ih hqr hl.symm hn.symm hw.symm) hB0
            (fun h ↦ hne (h.trans hB0.symm)) hwin.symm
      · push Not at hzero
        have hposA : ∀ x : A, 1 ≤ πA.eval ψ (Fin.snoc a x) := fun x ↦
          Order.one_le_iff_ne_zero.mpr fun hx0 ↦ hzero.1 (iprod_eq_zero_of_exists_zero ⟨x, hx0⟩)
        have hposB : ∀ y : B, 1 ≤ πB.eval ψ (Fin.snoc b y) := fun y ↦
          Order.one_le_iff_ne_zero.mpr fun hy0 ↦ hzero.2 (iprod_eq_zero_of_exists_zero ⟨y, hy0⟩)
        rcases lt_or_gt_of_ne hne with hltAB | hgtAB
        · exact enat_sound_all_step (fun hl hn ↦ ih hqr hl hn) hposA hposB
            (hlt.elim id (fun hB ↦ lt_trans hltAB hB)) hltAB hwin
        · exact enat_sound_all_step (fun hl hn hw ↦ ih hqr hl.symm hn.symm hw.symm) hposB hposA
            (hlt.elim (fun hA ↦ lt_trans hgtAB hA) id) hgtAB hwin.symm

/-- `G` is sound for `≡` on `ℕ∞` (`BrinkeGraedelMrkonjic.tex` L1180–1185, L1354–1356). -/
theorem gSound_enat : GSound ℕ∞ := by
  intro L _ _ A B _ _ πA πB _ _ hwin; rw [Interp.elemEquiv_def]; intro φ; by_contra hne
  let v := min (πA.eval φ Fin.elim0) (πB.eval φ Fin.elim0)
  have hv_top : v < ⊤ := lt_top_iff_ne_top.mpr fun hv ↦ hne
    ((eq_top_iff.mpr (hv ▸ min_le_left _ _)).trans (eq_top_iff.mpr (hv ▸ min_le_right _ _)).symm)
  let k := v.toNat + 1
  have hv_lt : v < (k : ℕ∞) := (ENat.natCast_toNat hv_top.ne) ▸ Nat.cast_lt.mpr (Nat.lt_succ_self _)
  have hlt : πA.eval φ Fin.elim0 < (k : ℕ∞) ∨ πB.eval φ Fin.elim0 < (k : ℕ∞) :=
    (min_choice (πA.eval φ Fin.elim0) (πB.eval φ Fin.elim0)).elim
      (fun h ↦ Or.inl (h ▸ hv_lt)) (fun h ↦ Or.inr (h ▸ hv_lt))
  exact not_efWin_mul_of_eval_enat_lt (Nat.succ_pos _) φ le_rfl hlt hne
    ((efUnrestrictedWin_iff.mp hwin) (k * φ.qr))
end SoundNinf

/-! ### Lemma `lem-soundSinfG`, Theorem `thm-soundSinfG`, and Corollary on `𝕊^∞[X]` -/

section SoundSinf
/-- A monomial `m` `Y`-absorbs `m'` if `m x ≤ m' x` for every `x ∈ Y` (`L1225`). -/
def AbsorbsOn {X : Type u} (Y : Set X) (m m' : X → ℕ∞) : Prop := ∀ x ∈ Y, m x ≤ m' x
theorem absorbsOn_def {X : Type u} (Y : Set X) (m m' : X → ℕ∞) :
    AbsorbsOn Y m m' = ∀ x ∈ Y, m x ≤ m' x := by rfl
@[simp] theorem absorbsOn_iff {X : Type u} {Y : Set X} {m m' : X → ℕ∞} :
    AbsorbsOn Y m m' ↔ ∀ x ∈ Y, m x ≤ m' x := by rfl

/-- A monomial `m` `Y`-separates `p` from `q` in `𝕊^∞[X]` if `m ∈ p.carrier` and no monomial
in `q.carrier` `Y`-absorbs `m` (`BrinkeGraedelMrkonjic.tex` L1226–1228). -/
def YSeparates {X : Type u} (Y : Set X) (m : X → ℕ∞) (p q : SorbInfSemiring X) : Prop :=
  m ∈ p.carrier ∧ ∀ m' ∈ q.carrier, ¬ AbsorbsOn Y m' m
theorem ySeparates_def {X : Type u} (Y : Set X) (m : X → ℕ∞) (p q : SorbInfSemiring X) :
    YSeparates Y m p q = (m ∈ p.carrier ∧ ∀ m' ∈ q.carrier, ¬ AbsorbsOn Y m' m) := by rfl
@[simp] theorem ySeparates_iff {X : Type u} {Y : Set X} {m : X → ℕ∞} {p q : SorbInfSemiring X} :
    YSeparates Y m p q ↔ m ∈ p.carrier ∧ ∀ m' ∈ q.carrier, ¬ AbsorbsOn Y m' m := by rfl

/-- Exponent sum `e_Y(m) := ∑ x ∈ Y, m x` over a finite variable set `Y` (`L1230`). -/
def expSum {X : Type u} (Y : Finset X) (m : X → ℕ∞) : ℕ∞ := ∑ x ∈ Y, m x
theorem expSum_def {X : Type u} (Y : Finset X) (m : X → ℕ∞) :
    expSum Y m = ∑ x ∈ Y, m x := by rfl

private lemma ySeparates_ne {X : Type u} {Y : Set X} {m : X → ℕ∞} {p q : SorbInfSemiring X}
    (h : YSeparates Y m p q) : p ≠ q := fun heq ↦
  (heq ▸ h).2 m (heq ▸ h).1 fun _ _ ↦ le_rfl

/-- **Lemma (`lem-soundSinfG`)**: distinct `p, q ∈ 𝕊^∞[X]` admit finite `Y ⊆ X` and a
`Y`-separating `m` with `e_Y(m) < ∞` (`BrinkeGraedelMrkonjic.tex` L1235–1239). -/
theorem exists_ySeparates_expSum_lt_top {X : Type u} [Finite X] {p q : SorbInfSemiring X}
    (hne : p ≠ q) :
    ∃ (Y : Finset X) (m : X → ℕ∞),
      (YSeparates (Y : Set X) m p q ∨ YSeparates (Y : Set X) m q p) ∧ expSum Y m < ⊤ := by
  classical
  let _ := Fintype.ofFinite X
  have hex : (∃ m ∈ p.carrier, m ∉ q.carrier) ∨ (∃ m ∈ q.carrier, m ∉ p.carrier) := by
    by_contra hno; push Not at hno
    exact hne (SorbInfSemiring.ext (Set.Subset.antisymm hno.1 hno.2))
  have build {r s : SorbInfSemiring X} (m : X → ℕ∞) (hmr : m ∈ r.carrier) (hms : m ∉ s.carrier) :
      ∃ Y : Finset X, YSeparates (Y : Set X) m r s ∧ expSum Y m < ⊤ := by
    let Y : Finset X := Finset.univ.filter fun x ↦ m x ≠ ⊤
    refine ⟨Y, ⟨hmr, fun m' hm' habs ↦ hms (s.upper' ?_ hm')⟩, ?_⟩
    · intro x; by_cases hx : m x = ⊤; exacts [hx ▸ le_top, habs x (by simpa [Y] using hx)]
    · rw [expSum_def, lt_top_iff_ne_top, ENat.sum_ne_top]
      exact fun x hx ↦ (Finset.mem_filter.mp hx).2
  rcases hex with ⟨m, hmp, hmq⟩ | ⟨m, hmq, hmp⟩
  · obtain ⟨Y, hsep, hlt⟩ := build m hmp hmq; exact ⟨Y, m, Or.inl hsep, hlt⟩
  · obtain ⟨Y, hsep, hlt⟩ := build m hmq hmp; exact ⟨Y, m, Or.inr hsep, hlt⟩

private lemma sorbInf_sound_all_step {X : Type u} [Fintype X] {L : Language.{u', v}}
    {A : Type w} {B : Type w'} {n m k : ℕ} (hk : 1 ≤ k)
    {πA : Interp L A (SorbInfSemiring X)} {πB : Interp L B (SorbInfSemiring X)}
    {a : Fin n → A} {b : Fin n → B} {ψ : NNFFormula L (n + 1)}
    {Y : Finset X} {m₀ : X → ℕ∞}
    (ih : ∀ {a' : Fin (n + 1) → A} {b' : Fin (n + 1) → B} {m' : X → ℕ∞},
      YSeparates (Y : Set X) m' (πA.eval ψ a') (πB.eval ψ b') →
      expSum Y m' < (k : ℕ∞) → ¬ EFWin (k * m) πA a' πB b')
    (hsep : YSeparates (Y : Set X) m₀ (πA.eval (.all ψ) a) (πB.eval (.all ψ) b))
    (hexp : expSum Y m₀ < (k : ℕ∞)) : ¬ EFWin (k * (m + 1)) πA a πB b := by
  classical
  rw [Interp.eval_all, Interp.eval_all] at hsep; intro hwin
  let fA : A → SorbInfSemiring X := fun x ↦ πA.eval ψ (Fin.snoc a x)
  let fB : B → SorbInfSemiring X := fun y ↦ πB.eval ψ (Fin.snoc b y)
  obtain ⟨w, hw_mem, hw_le⟩ := (mem_iprod_sorbInfSemiring fA m₀).mp hsep.1
  have hsum_w (s : Finset A) : ∑ x ∈ s, expSum Y (w x) ≤ expSum Y m₀ := by
    simp only [expSum_def]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ ↦ le_trans ?_ (hw_le z)
    dsimp only; rw [enatCoordSum_def]; exact le_iSup (fun t : Finset A ↦ ∑ x ∈ t, w x z) s
  have hcard_lt : ∀ s : Finset A, (∀ x ∈ s, 0 < expSum Y (w x)) → s.card < k := fun s hs ↦ by
    have h1 : (s.card : ℕ∞) ≤ ∑ x ∈ s, expSum Y (w x) := by
      simpa using Finset.sum_le_sum fun x hx ↦ Order.one_le_iff_pos.mpr (hs x hx)
    exact Nat.cast_lt.mp (lt_of_le_of_lt (h1.trans (hsum_w s)) hexp)
  obtain ⟨c, hck, xs, hrange⟩ := card_subtype_lt_of_forall_finset hcard_lt
  obtain ⟨ys, hys⟩ := efWin_append_lt hck xs hwin
  by_cases hhit : ∃ i : Fin c, YSeparates (Y : Set X) (w (xs i)) (fA (xs i)) (fB (ys i))
  · obtain ⟨i, hi⟩ := hhit
    exact ih hi (lt_of_le_of_lt (by simpa using hsum_w {xs i}) hexp)
      ((efWin_snoc_of_append hys i).mono (by omega))
  · choose u hu_mem hu_abs using fun i : Fin c ↦ by
      have hi := not_and.mp (fun h ↦ hhit ⟨i, h⟩) (hw_mem (xs i)); push Not at hi; exact hi
    obtain ⟨y₀, hy₀_nr, hy₀_pos⟩ : ∃ y₀ : B, y₀ ∉ Set.range ys ∧
        ∀ m' ∈ (fB y₀).carrier, ¬ AbsorbsOn (Y : Set X) m' 0 := by
      by_contra hno; push Not at hno
      let v (y : B) : X → ℕ∞ :=
        if hy : ∃ i : Fin c, ys i = y then u hy.choose else (hno y hy).choose
      have hv_mem (y : B) : v y ∈ (fB y).carrier := by
        dsimp only [v]; split_ifs with hy
        · have hm := hu_mem hy.choose; rwa [hy.choose_spec] at hm
        · exact (hno y hy).choose_spec.1
      have hv_in (i : Fin c) {z : X} (hz : z ∈ Y) : v (ys i) z ≤ w (xs i) z := by
        dsimp only [v]; split_ifs with hy
        · rw [ys.injective hy.choose_spec]; exact hu_abs i z hz
        · exact absurd ⟨i, rfl⟩ hy
      have hv_out {y : B} (hy : y ∉ Set.range ys) {z : X} (hz : z ∈ Y) : v y z = 0 := by
        dsimp only [v]; split_ifs with h'
        · exact absurd ⟨h'.choose, h'.choose_spec⟩ hy
        · exact nonpos_iff_eq_zero.mp ((hno y h').choose_spec.2 z hz)
      refine hsep.2 (fun z ↦ enatCoordSum fun y ↦ v y z)
        ((mem_iprod_sorbInfSemiring fB _).mpr ⟨v, hv_mem, le_rfl⟩) fun z hz ↦ ?_
      dsimp only; rw [enatCoordSum_eq_finset_sum_of_outside_zero ys fun y hy ↦ hv_out hy hz]
      refine (Finset.sum_le_sum fun i _ ↦ hv_in i hz).trans ?_
      rw [show ∑ i : Fin c, w (xs i) z = ∑ x ∈ Finset.univ.map xs, w x z by simp]
      refine le_trans ?_ (hw_le z)
      dsimp only; rw [enatCoordSum_def]; exact le_iSup (fun s : Finset A ↦ ∑ x ∈ s, w x z) _
    obtain ⟨x₀, hx₀_nr, hsub⟩ := efWin_snoc_of_append_back hys hy₀_nr
    have hw_zero : ∀ z ∈ Y, w x₀ z = 0 := fun z hz ↦ by
      rw [hrange] at hx₀_nr
      exact (Finset.sum_eq_zero_iff.mp
        (expSum_def Y (w x₀) ▸ nonpos_iff_eq_zero.mp (not_lt.mp hx₀_nr))) z hz
    exact ih ⟨hw_mem x₀, fun m' hm' habs ↦ hy₀_pos m' hm' fun z hz ↦
        (habs z hz).trans (hw_zero z hz).le⟩
      (by rw [expSum_def, Finset.sum_eq_zero hw_zero]; exact Nat.cast_pos.mpr hk) hsub

private lemma not_efWin_mul_of_ySeparates_dir {X : Type u} [Fintype X] {L : Language.{u', v}}
    {A : Type w} {B : Type w'} {k : ℕ} (hk : 1 ≤ k) {Y : Finset X}
    {πA : Interp L A (SorbInfSemiring X)} {πB : Interp L B (SorbInfSemiring X)} :
    ∀ {n m : ℕ} {a : Fin n → A} {b : Fin n → B} (φ : NNFFormula L n) {m₀ : X → ℕ∞},
      φ.qr ≤ m → YSeparates (Y : Set X) m₀ (πA.eval φ a) (πB.eval φ b) →
      expSum Y m₀ < (k : ℕ∞) → ¬ EFWin (k * m) πA a πB b := by
  intro n m a b φ m₀ hqr hsep hexp hwin
  induction φ generalizing m m₀ with
  | verum => rw [Interp.eval_verum, Interp.eval_verum] at hsep; exact ySeparates_ne hsep rfl
  | falsum => rw [Interp.eval_falsum, Interp.eval_falsum] at hsep; exact ySeparates_ne hsep rfl
  | eq i j | ne i j =>
    apply ySeparates_ne hsep; classical simp [(Interp.localIso_iff.mp hwin.localIso).1 i j]
  | lit l => exact ySeparates_ne hsep (by simpa using (Interp.localIso_iff.mp hwin.localIso).2 l)
  | disj φ₁ φ₂ ih₁ ih₂ =>
    simp only [NNFFormula.qr_disj, max_le_iff] at hqr; obtain ⟨hmem, hnot⟩ := hsep
    simp only [Interp.eval_disj, SorbInfSemiring.mem_add] at hmem hnot
    rcases hmem with h1 | h2
    · exact ih₁ hqr.1 ⟨h1, fun m' hm' ↦ hnot m' (Or.inl hm')⟩ hexp hwin
    · exact ih₂ hqr.2 ⟨h2, fun m' hm' ↦ hnot m' (Or.inr hm')⟩ hexp hwin
  | conj φ₁ φ₂ ih₁ ih₂ =>
    simp only [NNFFormula.qr_conj, max_le_iff] at hqr; obtain ⟨hmem, hnot⟩ := hsep
    simp only [Interp.eval_conj, SorbInfSemiring.mem_mul] at hmem hnot
    obtain ⟨m₁, hm₁, m₂, hm₂, hle⟩ := hmem
    have hexp₁ : expSum Y m₁ < (k : ℕ∞) :=
      lt_of_le_of_lt (Finset.sum_le_sum fun z _ ↦ le_self_add.trans (hle z)) hexp
    have hexp₂ : expSum Y m₂ < (k : ℕ∞) :=
      lt_of_le_of_lt (Finset.sum_le_sum fun z _ ↦ le_add_self.trans (hle z)) hexp
    by_cases h1 : YSeparates (Y : Set X) m₁ (πA.eval φ₁ a) (πB.eval φ₁ b)
    · exact ih₁ hqr.1 h1 hexp₁ hwin
    · have h1' := not_and.mp h1 hm₁; push Not at h1'; obtain ⟨m₁', hm₁', habs₁⟩ := h1'
      refine ih₂ hqr.2 ⟨hm₂, fun m₂' hm₂' habs₂ ↦ hnot (m₁' + m₂') ⟨m₁', hm₁', m₂', hm₂', le_rfl⟩
        fun z hz ↦ (add_le_add (habs₁ z hz) (habs₂ z hz)).trans (hle z)⟩ hexp₂ hwin
  | ex ψ ih =>
    cases m with
    | zero => simp at hqr
    | succ m =>
      simp only [NNFFormula.qr_ex, Nat.add_le_add_iff_right] at hqr; obtain ⟨hmem, hnot⟩ := hsep
      simp only [Interp.eval_ex, mem_isum_sorbInfSemiring] at hmem hnot
      obtain ⟨x₀, hx₀⟩ := hmem
      have hmono := hwin.mono (m₁ := k * m + 1) (by rw [Nat.mul_succ]; omega)
      rw [efWin_succ] at hmono; obtain ⟨y₀, hy₀⟩ := hmono.2.1 x₀
      exact ih hqr ⟨hx₀, fun m' hm' ↦ hnot m' ⟨y₀, hm'⟩⟩ hexp hy₀
  | all ψ ih =>
    cases m with
    | zero => simp at hqr
    | succ m =>
      simp only [NNFFormula.qr_all, Nat.add_le_add_iff_right] at hqr
      exact sorbInf_sound_all_step hk (fun hs he ↦ ih hqr hs he) hsep hexp hwin

/-- **Theorem (`thm-soundSinfG`)**: on `𝕊^∞[X]`, if `m₀` `Y`-separates `π_A⟦φ(ā)⟧` and
`π_B⟦φ(b̄)⟧` with `qr(φ) ≤ m` and `e_Y(m₀) < k` (`k ≥ 1`), then Spoiler wins
`G_{km}(π_A, ā, π_B, b̄)` (`BrinkeGraedelMrkonjic.tex` L1259–1267). -/
theorem not_efWin_mul_of_ySeparates {X : Type u} [Fintype X] {L : Language.{u', v}}
    {A : Type w} {B : Type w'} {πA : Interp L A (SorbInfSemiring X)}
    {πB : Interp L B (SorbInfSemiring X)} {n m k : ℕ} (hk : 1 ≤ k)
    {a : Fin n → A} {b : Fin n → B} (φ : NNFFormula L n) (hqr : φ.qr ≤ m)
    {Y : Finset X} {m₀ : X → ℕ∞}
    (hsep : YSeparates (Y : Set X) m₀ (πA.eval φ a) (πB.eval φ b) ∨
      YSeparates (Y : Set X) m₀ (πB.eval φ b) (πA.eval φ a))
    (hexp : expSum Y m₀ < (k : ℕ∞)) : ¬ EFWin (k * m) πA a πB b :=
  hsep.elim (fun hAB ↦ not_efWin_mul_of_ySeparates_dir hk φ hqr hAB hexp)
    (fun hBA hw ↦ not_efWin_mul_of_ySeparates_dir hk φ hqr hBA hexp hw.symm)

/-- `G` is sound for `≡` on `𝕊^∞[X]` for every finite `X` (`L1354–1356`). -/
theorem gSound_sorbInfSemiring (X : Type u) [Fintype X] : GSound (SorbInfSemiring X) := by
  intro L _ _ A B _ _ πA πB _ _ hwin; rw [Interp.elemEquiv_def]; intro φ; by_contra hne
  obtain ⟨Y, m₀, hsep, hexp⟩ := exists_ySeparates_expSum_lt_top hne
  let k := (expSum Y m₀).toNat + 1
  have hexp_lt : expSum Y m₀ < (k : ℕ∞) :=
    (ENat.natCast_toNat hexp.ne) ▸ Nat.cast_lt.mpr (Nat.lt_succ_self _)
  exact not_efWin_mul_of_ySeparates (Nat.succ_pos _) φ le_rfl hsep hexp_lt
    ((efUnrestrictedWin_iff.mp hwin) (k * φ.qr))

/-- **Corollary (`L1354–1356`)**: `G` is sound for `≡` on `𝕎[X]`, `ℕ∞`, and `𝕊^∞[X]`. -/
theorem gSound_why_enat_sorbInf :
    (∀ (X : Type u) [Fintype X], GSound (WhySemiring X)) ∧
    GSound ℕ∞ ∧
    (∀ (X : Type u) [Fintype X], GSound (SorbInfSemiring X)) :=
  ⟨gSound_whySemiring, gSound_enat, gSound_sorbInfSemiring⟩
end SoundSinf

end Papers.arxiv_2308_04910
