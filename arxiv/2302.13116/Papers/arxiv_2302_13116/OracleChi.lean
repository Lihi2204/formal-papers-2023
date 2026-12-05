module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Göller, Nathan Grosshans, "The
   $\mathsf{AC}^0$-Complexity Of Visibly Pushdown Languages", arXiv:2302.13116,
   https://arxiv.org/abs/2302.13116, DOI: https://doi.org/10.46298/lmcs-22(3:5)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13116.IntermediateApprox
public import Papers.arxiv_2302_13116.UpperBoundChi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Oracle Vertical Evaluation Formulas (`oracleChiFormula`)

This module constructs the base oracle-aided evaluation building blocks used in Lemma
`L main intermediate` (`longversion.tex:6121–6473`) of *"The $\mathsf{AC}^0$-Complexity Of Visibly
Pushdown Languages"* (Göller & Grosshans, `arXiv:2302.13116`):

* Length-synchronicity inheritance on $\mathcal{J}$-factors (`IsVertSyncO`,
  `lengthSynchronous_inherited_of_preimageCtx`, `isVertSyncO_of_stabCtx`).
* Interval relativization of $\mathrm{FO}[+]$ formulas into `OracleFOFormula`
  (`oracleRelativizeInterval`, `realize_oracleRelativizeInterval_sentence`).
* Strict-interior slice helpers (`strictLeft`, `strictRight`) and reachability propagation
  (`reachableR_of_wellMatched_subword`, `reachableR_of_ctx_hills`).
* Oracle vertical context evaluation `oracleChiFormula` with soundness (`oracleChiFormula_sound`)
  and completeness (`oracleChiFormula_complete`).

## Main definitions

* `IsVertSyncO`, `oracleRelativizeInterval`, `strictLeft`, `strictRight`
* `oracleOpenEvalFormula`, `oracleTauOne`, `oracleTauTwo`, `oracleChiFormula`

## Main results

* `lengthSynchronous_inherited_of_preimageCtx`, `isVertSyncO_of_stabCtx`
* `realize_oracleRelativizeInterval_sentence`, `realize_oracleOpenEvalFormula`
* `oracleChiFormula_sound`, `oracleChiFormula_complete`
-/

public section

namespace Papers.arxiv_2302_13116


/-! ### Length-synchronicity inheritance (`longversion.tex:6149–6196`) -/

/-- Predicate expressing that every $\varphi_L(L)$-reachable idempotent $\mathcal{J}$-factor of `e`
has length-synchronous preimage (the hypothesis of `evalVertLang_quasiAperiodic`). -/
@[expose] def IsVertSyncO {α : Type*} (V : VPAlphabet α) (L : Language α)
    (e : (syntacticExtAlgebra V L).O) : Prop :=
  ∀ f : (syntacticExtAlgebra V L).O,
    IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L) f →
    f * f = f → (∃ g h : (syntacticExtAlgebra V L).O, e = g * f * h) →
    IsLengthSynchronousSet (preimageCtx (syntacticHom V L) f)

/-- **Length-synchronicity inheritance** (`longversion.tex:6149–6191`): if `preimageCtx e` is
length-synchronous and `e = g * f * h` with `f` idempotent, then `preimageCtx f` is also
length-synchronous. -/
theorem lengthSynchronous_inherited_of_preimageCtx {α : Type*} {V : VPAlphabet α}
    {L : Language α} {e f g h : (syntacticExtAlgebra V L).O}
    (he_ls : IsLengthSynchronousSet (preimageCtx (syntacticHom V L) e))
    (hf_idem : f * f = f) (he_fac : e = g * f * h) :
    IsLengthSynchronousSet (preimageCtx (syntacticHom V L) f) := by
  intro c₁ hc₁ c₂ hc₂ hd₁ hd₂
  obtain ⟨cg, hcg⟩ := (syntacticHom_surjective V L).2 g
  obtain ⟨ch, hch⟩ := (syntacticHom_surjective V L).2 h
  have hpos₁ := c₁.lengths_pos_of_delta_pos hd₁
  have hpos₂ := c₂.lengths_pos_of_delta_pos hd₂
  have hpow_idem : ∀ (c : Context V) (k : ℕ), (syntacticHom V L).toFunO c = f → 0 < k →
      (syntacticHom V L).toFunO (c ^ k) = f := by
    intro c k hcf hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simpa using hcf
      | succ k =>
        rw [pow_succ, map_mul, ih (Nat.succ_pos _), hcf, hf_idem]
  let d₁ : Context V := cg * (c₁ ^ c₂.right.length) * ch
  let d₂ : Context V := cg * (c₂ ^ c₁.right.length) * ch
  have hd₁_mem : d₁ ∈ preimageCtx (syntacticHom V L) e := by
    change (syntacticHom V L).toFunO d₁ = e
    simp only [d₁, map_mul, hcg, hch, hpow_idem c₁ c₂.right.length hc₁ hpos₂.2, he_fac]
  have hd₂_mem : d₂ ∈ preimageCtx (syntacticHom V L) e := by
    change (syntacticHom V L).toFunO d₂ = e
    simp only [d₂, map_mul, hcg, hch, hpow_idem c₂ c₁.right.length hc₂ hpos₁.2, he_fac]
  have hdelta_pow : ∀ (c : Context V) (k : ℕ), (c ^ k).delta = (k : ℤ) * c.delta := by
    intro c k
    induction k with
    | zero => simp [Context.delta_one]
    | succ k ih => rw [pow_succ, Context.delta_mul, ih]; push_cast; ring
  have hd₁_pos : 0 < d₁.delta := by
    simp only [d₁, Context.delta_mul, hdelta_pow]
    have hcg_nn : 0 ≤ cg.delta := cg.delta_nonneg
    have hch_nn : 0 ≤ ch.delta := ch.delta_nonneg
    have hmul_pos : 0 < (c₂.right.length : ℤ) * c₁.delta :=
      mul_pos (Int.natCast_pos.mpr hpos₂.2) hd₁
    linarith
  have hd₂_pos : 0 < d₂.delta := by
    simp only [d₂, Context.delta_mul, hdelta_pow]
    have hcg_nn : 0 ≤ cg.delta := cg.delta_nonneg
    have hch_nn : 0 ≤ ch.delta := ch.delta_nonneg
    have hmul_pos : 0 < (c₁.right.length : ℤ) * c₂.delta :=
      mul_pos (Int.natCast_pos.mpr hpos₁.2) hd₂
    linarith
  have heq := he_ls d₁ hd₁_mem d₂ hd₂_mem hd₁_pos hd₂_pos
  have hlen_pow : ∀ (c : Context V) (k : ℕ),
      (c ^ k).left.length = k * c.left.length ∧ (c ^ k).right.length = k * c.right.length := by
    intro c k
    induction k with
    | zero => simp [Context.one_left, Context.one_right]
    | succ k ih =>
      simp only [pow_succ, Context.mul_left, Context.mul_right, List.length_append, ih.1, ih.2]
      constructor <;> ring
  have hd₁L : d₁.left.length = cg.left.length + c₂.right.length * c₁.left.length +
      ch.left.length := by
    simp only [d₁, Context.mul_left, List.length_append, (hlen_pow c₁ c₂.right.length).1]
  have hd₁R : d₁.right.length = ch.right.length + c₂.right.length * c₁.right.length +
      cg.right.length := by
    simp only [d₁, Context.mul_right, List.length_append, (hlen_pow c₁ c₂.right.length).2]
    ring
  have hd₂L : d₂.left.length = cg.left.length + c₁.right.length * c₂.left.length +
      ch.left.length := by
    simp only [d₂, Context.mul_left, List.length_append, (hlen_pow c₂ c₁.right.length).1]
  have hd₂R : d₂.right.length = ch.right.length + c₁.right.length * c₂.right.length +
      cg.right.length := by
    simp only [d₂, Context.mul_right, List.length_append, (hlen_pow c₂ c₁.right.length).2]
    ring
  rw [hd₁L, hd₁R, hd₂L, hd₂R] at heq
  have hR_eq : ch.right.length + c₂.right.length * c₁.right.length + cg.right.length =
      ch.right.length + c₁.right.length * c₂.right.length + cg.right.length := by ring
  rw [hR_eq] at heq
  have hR_pos : 0 < ch.right.length + c₁.right.length * c₂.right.length + cg.right.length := by
    have : 0 < c₁.right.length * c₂.right.length := Nat.mul_pos hpos₁.2 hpos₂.2
    omega
  have hL_eq := Nat.eq_of_mul_eq_mul_right hR_pos heq
  have hcancel : c₂.right.length * c₁.left.length = c₁.right.length * c₂.left.length := by omega
  linarith

/-- If `stabCtx e_p` is length-synchronous and `e_p * (g₀ * e') = e_p`, then `IsVertSyncO V L e'`
holds (so `evalVertLang V L e'` is $\mathrm{FO}[+]$-definable). -/
theorem isVertSyncO_of_stabCtx {α : Type*} {V : VPAlphabet α} {L : Language α}
    {e_p g₀ e' : (syntacticExtAlgebra V L).O}
    (hls : IsLengthSynchronousSet (stabCtx (syntacticHom V L) e_p))
    (hstab : e_p * (g₀ * e') = e_p) : IsVertSyncO V L e' := by
  intro f _ hf_idem ⟨g, h, he'⟩
  have hpre_ls : IsLengthSynchronousSet (preimageCtx (syntacticHom V L) (g₀ * e')) := by
    intro c₁ hc₁ c₂ hc₂ hd₁ hd₂
    refine hls c₁ ?_ c₂ ?_ hd₁ hd₂
    · change e_p * (syntacticHom V L).toFunO c₁ = e_p; rw [hc₁, hstab]
    · change e_p * (syntacticHom V L).toFunO c₂ = e_p; rw [hc₂, hstab]
  exact lengthSynchronous_inherited_of_preimageCtx hpre_ls hf_idem
    (g := g₀ * g) (h := h) (by rw [he']; simp only [mul_assoc])

/-! ### Interval relativization into `OracleFOFormula` -/

/-- Relativize a `WordFOFormula β n` (`IsFOPlus`) onto the interval `[lo, hi]` using a
letter-translation `τ : β → OracleFOFormula α ι (k + 1)`. -/
def oracleRelativizeInterval {α β ι : Type*} {k : ℕ} (lo hi : Fin k)
    (τ : β → OracleFOFormula α ι (k + 1)) :
    {n : ℕ} → WordFOFormula β n → OracleFOFormula α ι (k + n)
  | n, .letter b i =>
      (τ b).rename (Fin.snoc (Fin.castAdd n) (Fin.natAdd k i))
  | _, .lt i j =>
      .numPred (fun f => f 0 < f 1) ![Fin.natAdd k i, Fin.natAdd k j]
  | n, .add i j t =>
      .numPred (fun f => (f 1 - f 0) + (f 2 - f 0) + 1 = f 3 - f 0)
        ![lo.castAdd n, Fin.natAdd k i, Fin.natAdd k j, Fin.natAdd k t]
  | n, .modPred d r i =>
      .numPred (fun f => (f 1 - f 0) % d = r) ![lo.castAdd n, Fin.natAdd k i]
  | _, .matchRel _ _ => .falsum
  | n, .numPred P xs =>
      .numPred (fun f => P fun j => f j.succ - f 0 + 1)
        (Fin.cons (lo.castAdd n) (fun j => Fin.natAdd k (xs j)))
  | _, .falsum => .falsum
  | _, .imp φ ψ =>
      .imp (oracleRelativizeInterval lo hi τ φ) (oracleRelativizeInterval lo hi τ ψ)
  | n, .ex φ =>
      .ex (OracleFOFormula.and
        (.numPred (fun f => f 0 ≤ f 2 ∧ f 2 ≤ f 1)
          ![lo.castAdd (n + 1), hi.castAdd (n + 1), Fin.last (k + n)])
        (oracleRelativizeInterval lo hi τ φ))

theorem realize_oracleRelativizeInterval {α β ι : Type*} {ℓ k : ℕ} {w : Fin ℓ → α}
    {M : Fin ℓ → Fin ℓ → Prop} {O : ι → Language (Option α)}
    {lo hi : Fin k} {ctx : Fin k → Fin ℓ} (hlohi : (ctx lo).val ≤ (ctx hi).val)
    {τ : β → OracleFOFormula α ι (k + 1)}
    {u : Fin ((ctx hi).val - (ctx lo).val + 1) → β}
    (hτ : ∀ (z : Fin ℓ) (hz1 : (ctx lo).val ≤ z.val) (hz2 : z.val ≤ (ctx hi).val) (b : β),
      (τ b).Realize w M O (Fin.snoc ctx z) ↔ u ⟨z.val - (ctx lo).val, by omega⟩ = b)
    {n : ℕ} (ν : WordFOFormula β n) (hν : ν.IsFOPlus)
    (v : Fin n → Fin ((ctx hi).val - (ctx lo).val + 1)) :
    (oracleRelativizeInterval lo hi τ ν).Realize w M O
        (Fin.append ctx fun i => ⟨(ctx lo).val + (v i).val, by have := (ctx hi).isLt; omega⟩) ↔
      ν.Realize u (fun _ _ => False) v := by
  induction ν with
  | letter b i =>
    simp only [oracleRelativizeInterval, OracleFOFormula.realize_rename,
      WordFOFormula.realize_letter
            ]
    let z : Fin ℓ := ⟨(ctx lo).val + (v i).val, by have := (ctx hi).isLt; omega⟩
    have hcomp : (Fin.append ctx fun j =>
          (⟨(ctx lo).val + (v j).val, by have := (ctx hi).isLt; omega⟩ : Fin ℓ)) ∘
        Fin.snoc (Fin.castAdd _) (Fin.natAdd k i) = Fin.snoc ctx z := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [z]
      · intro r; simp [Function.comp_apply, Fin.append_left]
    rw [hcomp, hτ z (by dsimp only [z]; omega) (by dsimp only [z]; omega) b]
    have hidx : (⟨z.val - (ctx lo).val, by dsimp only [z]; omega⟩ :
        Fin ((ctx hi).val - (ctx lo).val + 1)) = v i := Fin.ext (by dsimp only [z]; omega)
    rw [hidx]
  | lt i j =>
    simp only [oracleRelativizeInterval,
        OracleFOFormula.realize_numPred,
            WordFOFormula.realize_lt,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.append_right]
    omega
  | add i j t =>
    simp only [oracleRelativizeInterval,
        OracleFOFormula.realize_numPred,
            WordFOFormula.realize_add,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.append_left,
      Fin.append_right]
    omega
  | modPred _ _ _ => exact False.elim hν
  | matchRel _ _ => exact False.elim hν
  | numPred _ _ => exact False.elim hν
  | falsum => rfl
  | imp φ ψ ih1 ih2 =>
    simp only [oracleRelativizeInterval,
          OracleFOFormula.realize_imp,
                  WordFOFormula.realize_imp,
      ih1 hν.1 v, ih2 hν.2 v]
  | @ex n' φ ih =>
    set v' : Fin (k + n') → Fin ℓ :=
      Fin.append ctx fun s => ⟨(ctx lo).val + (v s).val, by have := (ctx hi).isLt; omega⟩
    simp only [oracleRelativizeInterval,
        OracleFOFormula.realize_numPred,
          OracleFOFormula.realize_ex,
            OracleFOFormula.realize_and,
            WordFOFormula.realize_ex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hlast : ∀ z : Fin ℓ,
        Fin.snoc (α := fun _ => Fin ℓ) v' z (Fin.last (k + n')) = z := fun _ => Fin.snoc_last _ _
    have hlo : ∀ z : Fin ℓ,
        Fin.snoc (α := fun _ => Fin ℓ) v' z (lo.castAdd (n' + 1)) = ctx lo := fun z => by
      have h1 : lo.castAdd (n' + 1) = (lo.castAdd n').castSucc := Fin.ext rfl
      rw [h1, Fin.snoc_castSucc]; dsimp only [v']; rw [Fin.append_left]
    have hhi : ∀ z : Fin ℓ,
        Fin.snoc (α := fun _ => Fin ℓ) v' z (hi.castAdd (n' + 1)) = ctx hi := fun z => by
      have h1 : hi.castAdd (n' + 1) = (hi.castAdd n').castSucc := Fin.ext rfl
      rw [h1, Fin.snoc_castSucc]; dsimp only [v']; rw [Fin.append_left]
    have hsnoc_eq : ∀ q : Fin ((ctx hi).val - (ctx lo).val + 1),
        Fin.snoc v' ⟨(ctx lo).val + q.val, by have := (ctx hi).isLt; omega⟩ =
          Fin.append ctx fun s : Fin (n' + 1) =>
            ⟨(ctx lo).val + ((Fin.snoc v q : Fin (n' + 1) → _) s).val,
              by have := (ctx hi).isLt; omega⟩ := by
      intro q
      funext idx
      refine Fin.lastCases ?_ ?_ idx
      · rw [Fin.snoc_last]
        have h1 : (Fin.last (k.add n') : Fin (k + (n' + 1))) = Fin.natAdd k (Fin.last n') :=
          Fin.ext (by simp [Nat.add_eq])
        rw [h1, Fin.append_right]
        exact Fin.ext (by simp)
      · intro idx'
        rw [Fin.snoc_castSucc]
        refine Fin.addCases ?_ ?_ idx'
        · intro a
          have h1 : (Fin.castAdd n' a).castSucc = Fin.castAdd (n' + 1) a := Fin.ext rfl
          dsimp only [v']; rw [h1, Fin.append_left, Fin.append_left]
        · intro b
          have h1 : (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc := Fin.ext rfl
          dsimp only [v']; rw [h1, Fin.append_right, Fin.append_right]
          exact Fin.ext (by simp)
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, hbody⟩
      rw [hlo z, hlast z] at hz1
      rw [hhi z, hlast z] at hz2
      let q : Fin ((ctx hi).val - (ctx lo).val + 1) := ⟨z.val - (ctx lo).val, by omega⟩
      have hz_eq : z = ⟨(ctx lo).val + q.val, by have := (ctx hi).isLt; omega⟩ :=
        Fin.ext (by dsimp only [q]; omega)
      rw [hz_eq, hsnoc_eq q] at hbody
      exact ⟨q, (ih hν (Fin.snoc v q)).mp hbody⟩
    · rintro ⟨q, hbody⟩
      refine ⟨⟨(ctx lo).val + q.val, by have := (ctx hi).isLt; omega⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hlo, hlast]; dsimp only; omega
      · rw [hhi, hlast]; dsimp only; have := q.isLt; omega
      · rw [hsnoc_eq q]; exact (ih hν (Fin.snoc v q)).mpr hbody

/-- Sentence specialization of `realize_oracleRelativizeInterval`. -/
theorem realize_oracleRelativizeInterval_sentence {α β ι : Type*} {ℓ k : ℕ} {w : Fin ℓ → α}
    {M : Fin ℓ → Fin ℓ → Prop} {O : ι → Language (Option α)}
    {lo hi : Fin k} {ctx : Fin k → Fin ℓ} (hlohi : (ctx lo).val ≤ (ctx hi).val)
    {τ : β → OracleFOFormula α ι (k + 1)}
    {u : Fin ((ctx hi).val - (ctx lo).val + 1) → β}
    (hτ : ∀ (z : Fin ℓ) (hz1 : (ctx lo).val ≤ z.val) (hz2 : z.val ≤ (ctx hi).val) (b : β),
      (τ b).Realize w M O (Fin.snoc ctx z) ↔ u ⟨z.val - (ctx lo).val, by omega⟩ = b)
    (ν : WordFOFormula β 0) (hν : ν.IsFOPlus) :
    (oracleRelativizeInterval lo hi τ ν).Realize w M O ctx ↔ List.ofFn u ∈ ν.language := by
  have h := realize_oracleRelativizeInterval (O := O) hlohi hτ ν hν Fin.elim0
  have happ : (Fin.append ctx fun i : Fin 0 =>
      (⟨(ctx lo).val + (Fin.elim0 i : Fin ((ctx hi).val - (ctx lo).val + 1)).val,
        by have := (ctx hi).isLt; omega⟩ : Fin ℓ)) = ctx := by
    funext i; exact Fin.append_left ctx _ i
  rw [happ] at h
  rw [h]
  change ν.Realize u (fun _ _ => False) Fin.elim0 ↔
    ν.Realize (fun i : Fin (List.ofFn u).length => (List.ofFn u)[i]) (fun _ _ => False) Fin.elim0
  have hcast : ∀ {a b : ℕ} (hab : a = b) (f : Fin a → β) (g : Fin b → β),
      (∀ t : Fin a, f t = g (Fin.cast hab t)) →
      (ν.Realize f (fun _ _ => False) Fin.elim0 ↔ ν.Realize g (fun _ _ => False) Fin.elim0) := by
    intro a b hab f g hfg; subst hab; have hfg' : f = g := funext hfg; rw [hfg']
  exact hcast (List.length_ofFn (f := u)).symm u _ (fun t => by
    change u t = (List.ofFn u)[t.val]'(by rw [List.length_ofFn]; exact t.isLt)
    rw [List.getElem_ofFn])

/-! ### Strict-interior slices and telescoping helpers -/

/-- Strict-interior left slice `w[u+1 .. u']` (empty when `u = u'`). -/
@[expose] def strictLeft {α : Type*} (w : List α) (u u' : Fin w.length) : List α :=
  (w.drop (u.val + 1)).take (u'.val - u.val)

/-- Strict-interior right slice `w[v' .. v-1]` (empty when `v' = v`). -/
@[expose] def strictRight {α : Type*} (w : List α) (v' v : Fin w.length) : List α :=
  (w.drop v'.val).take (v.val - v'.val)

theorem strictLeft_eq {α : Type*} (w : List α) (u u' : Fin w.length) :
    strictLeft w u u' = (w.drop (u.val + 1)).take (u'.val - u.val) := rfl

theorem strictRight_eq {α : Type*} (w : List α) (v' v : Fin w.length) :
    strictRight w v' v = (w.drop v'.val).take (v.val - v'.val) := rfl

theorem strictLeft_self {α : Type*} (w : List α) (u : Fin w.length) :
    strictLeft w u u = [] := by
  simp [strictLeft]

theorem strictRight_self {α : Type*} (w : List α) (v : Fin w.length) :
    strictRight w v v = [] := by
  simp [strictRight]

theorem strictLeft_append {α : Type*} (w : List α) {u u₁ u₂ : Fin w.length}
    (h1 : u.val ≤ u₁.val) (h2 : u₁.val ≤ u₂.val) :
    strictLeft w u u₁ ++ strictLeft w u₁ u₂ = strictLeft w u u₂ := by
  have hc := slice_concat_ub w (a := u.val + 1) (b := u₁.val + 1) (c := u₂.val + 1)
    (by omega) (by omega) u₂.isLt
  simpa only [strictLeft, show u₁.val + 1 - (u.val + 1) = u₁.val - u.val by omega,
    show u₂.val + 1 - (u₁.val + 1) = u₂.val - u₁.val by omega,
    show u₂.val + 1 - (u.val + 1) = u₂.val - u.val by omega] using hc.symm

theorem strictRight_append {α : Type*} (w : List α) {v₂ v₁ v : Fin w.length}
    (h1 : v₂.val ≤ v₁.val) (h2 : v₁.val ≤ v.val) :
    strictRight w v₂ v₁ ++ strictRight w v₁ v = strictRight w v₂ v := by
  exact (slice_concat_ub w h1 h2 (le_of_lt v.isLt)).symm

theorem strictLeft_step {α : Type*} (w : List α) {u a : Fin w.length} (hua : u.val < a.val) :
    strictLeft w u a = (w.drop (u.val + 1)).take (a.val - u.val - 1) ++ [w[a]] := by
  have hc := slice_concat_ub w (a := u.val + 1) (b := a.val) (c := a.val + 1)
    (by omega) (Nat.le_succ _) a.isLt
  rw [show a.val + 1 - (u.val + 1) = a.val - u.val by omega,
    show a.val - (u.val + 1) = a.val - u.val - 1 by omega,
    show a.val + 1 - a.val = 1 by omega, slice_single_ub w a.isLt] at hc
  exact hc

theorem strictRight_step {α : Type*} (w : List α) {b v : Fin w.length} (hbv : b.val < v.val) :
    strictRight w b v = [w[b]] ++ (w.drop (b.val + 1)).take (v.val - b.val - 1) := by
  have hc := slice_concat_ub w (a := b.val) (b := b.val + 1) (c := v.val)
    (Nat.le_succ _) (by omega) (le_of_lt v.isLt)
  rw [show b.val + 1 - b.val = 1 by omega, slice_single_ub w b.isLt,
    show v.val - (b.val + 1) = v.val - b.val - 1 by omega] at hc
  exact hc

theorem outer_strictLeft_eq {α : Type*} (w : List α) {x x' : Fin w.length} (hxx' : x.val ≤ x'.val) :
    [w[x]] ++ strictLeft w x x' = (w.drop x.val).take (x'.val - x.val + 1) := by
  have hc := slice_concat_ub w (a := x.val) (b := x.val + 1) (c := x'.val + 1)
    (Nat.le_succ _) (by omega) x'.isLt
  rw [show x.val + 1 - x.val = 1 by omega, slice_single_ub w x.isLt,
    show x'.val + 1 - x.val = x'.val - x.val + 1 by omega,
    show x'.val + 1 - (x.val + 1) = x'.val - x.val by omega] at hc
  exact hc.symm

theorem outer_strictRight_eq {α : Type*} (w : List α) {y' y : Fin w.length}
    (hy'y : y'.val ≤ y.val) :
    strictRight w y' y ++ [w[y]] = (w.drop y'.val).take (y.val - y'.val + 1) := by
  have hc := slice_concat_ub w (a := y'.val) (b := y.val) (c := y.val + 1)
    hy'y (Nat.le_succ _) y.isLt
  rw [show y.val + 1 - y.val = 1 by omega, slice_single_ub w y.isLt,
    show y.val + 1 - y'.val = y.val - y'.val + 1 by omega] at hc
  exact hc.symm

/-! ### Reachability propagation on slices and hills -/

/-- Reachability propagates to any well-matched factor inside a reachable well-matched word. -/
theorem reachableR_of_wellMatched_subword {α : Type*} {V : VPAlphabet α} {L : Language α}
    {u m v : List α} (hm : WellMatched V m) (huv : WellMatched V (u ++ v))
    (hreach : IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
      ((syntacticHom V L).toFunR ⟨u ++ m ++ v, (wellMatched_insert_iff hm).mpr huv⟩)) :
    IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
      ((syntacticHom V L).toFunR ⟨m, hm⟩) := by
  obtain ⟨e_out, he_acc⟩ := hreach
  let c : Context V := ⟨u, v, huv⟩
  have happ : c.apply ⟨m, hm⟩ = ⟨u ++ m ++ v, (wellMatched_insert_iff hm).mpr huv⟩ :=
    WellMatchedWord.ext (by simp [c, Context.apply_val])
  refine ⟨e_out * (syntacticHom V L).toFunO c, ?_⟩
  change e_out.1 (((syntacticHom V L).toFunO c).1 ((syntacticHom V L).toFunR ⟨m, hm⟩)) ∈ _
  rw [(syntacticHom V L).map_apply, happ]
  exact he_acc

/-- Reachability propagates to both hills inside a reachable context factorization. -/
theorem reachableR_of_ctx_hills {α : Type*} {V : VPAlphabet α} {L : Language α}
    {c₁ c₂ : Context V} {h₁ h₂ : WellMatchedWord V}
    (hreach : IsReachableO (syntacticExtAlgebra V L) (syntacticAccept V L)
      ((syntacticHom V L).toFunO (c₁ * Context.ofPair h₁ h₂ * c₂))) :
    IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
      ((syntacticHom V L).toFunR h₁) ∧
    IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
      ((syntacticHom V L).toFunR h₂) := by
  obtain ⟨r₀, g_out, hacc⟩ := hreach
  obtain ⟨u₀, rfl⟩ := (syntacticHom_surjective V L).1 r₀
  let m := c₂.apply u₀
  have h1 : (c₁ * Context.ofPair h₁ h₂ * c₂).apply u₀ =
      (c₁ * Context.ofPair 1 (m * h₂)).apply h₁ := by
    apply WellMatchedWord.ext
    simp [Context.mul_apply, Context.apply_val, m, List.append_assoc]
  have h2 : (c₁ * Context.ofPair h₁ h₂ * c₂).apply u₀ =
      (c₁ * Context.ofPair (h₁ * m) 1).apply h₂ := by
    apply WellMatchedWord.ext
    simp [Context.mul_apply, Context.apply_val, m, List.append_assoc]
  have hacc' : g_out.1 ((syntacticHom V L).toFunR ((c₁ * Context.ofPair h₁ h₂ * c₂).apply u₀)) ∈
      syntacticAccept V L := by
    rwa [← (syntacticHom V L).map_apply]
  constructor
  · rw [h1, ← (syntacticHom V L).map_apply] at hacc'
    exact ⟨g_out * (syntacticHom V L).toFunO (c₁ * Context.ofPair 1 (m * h₂)), hacc'⟩
  · rw [h2, ← (syntacticHom V L).map_apply] at hacc'
    exact ⟨g_out * (syntacticHom V L).toFunO (c₁ * Context.ofPair (h₁ * m) 1), hacc'⟩

/-! ### Oracle vertical evaluation `oracleChiFormula` and `chiBarFormula` -/

section OracleEvalSec

variable {α : Type} [Fintype α] (V : VPAlphabet α) (L : Language α)

/-- `OracleFOFormula` version of `openEvalFormula`: evaluates open interior `(a, b)` against `r`. -/
noncomputable def oracleOpenEvalFormula {ι : Type*} [DecidableEq (SyntacticR V L)]
    (ηr : SyntacticR V L → OracleFOFormula α ι 2) (r : SyntacticR V L)
    {m : ℕ} (a b : Fin m) : OracleFOFormula α ι m :=
  OracleFOFormula.or
    (if r = 1 then OracleFOFormula.ofWordFO (WordFOFormula.succOfAdd a b) else .falsum)
    (.ex (.ex (OracleFOFormula.and
      (OracleFOFormula.ofWordFO (WordFOFormula.succOfAdd a.castSucc.castSucc (Fin.last m).castSucc))
      (OracleFOFormula.and
        (OracleFOFormula.ofWordFO (WordFOFormula.succOfAdd (Fin.last (m + 1)) b.castSucc.castSucc))
        (OracleFOFormula.and
          (OracleFOFormula.ofWordFO
            (WordFOFormula.leOfAdd (Fin.last m).castSucc (Fin.last (m + 1))))
          ((ηr r).rename ![(Fin.last m).castSucc, Fin.last (m + 1)]))))))

omit [Fintype α] in
theorem realize_oracleOpenEvalFormula {ι : Type*} [DecidableEq (SyntacticR V L)]
    {ℓ m : ℕ} {w : Fin ℓ → α} {M : Fin ℓ → Fin ℓ → Prop} {O : ι → Language (Option α)}
    {ηr : SyntacticR V L → OracleFOFormula α ι 2} {r : SyntacticR V L}
    {a b : Fin m} {v : Fin m → Fin ℓ} :
    (oracleOpenEvalFormula V L ηr r a b).Realize w M O v ↔
      (r = 1 ∧ (v b).val = (v a).val + 1) ∨
      ∃ a' b' : Fin ℓ, a'.val = (v a).val + 1 ∧ (v b).val = b'.val + 1 ∧
        a'.val ≤ b'.val ∧ (ηr r).Realize w M O ![a', b'] := by
  simp only [oracleOpenEvalFormula, OracleFOFormula.realize_or,
        OracleFOFormula.realize_ex,
    OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_succOfAdd,
    WordFOFormula.realize_leOfAdd, OracleFOFormula.realize_rename, Fin.snoc_last,
    Fin.snoc_castSucc]
  refine or_congr ?_ (exists_congr fun a' => exists_congr fun b' =>
    and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  · split_ifs with hr
    · simp [hr, OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_succOfAdd]
    · simp [hr]
  · have hcomp : Fin.snoc (Fin.snoc v a') b' ∘ ![(Fin.last m).castSucc, Fin.last (m + 1)] =
        ![a', b'] := by funext k; fin_cases k <;> simp
    rw [hcomp]

/-- `OracleFOFormula` version of `tauOne` (`longversion.tex:5255, 6470`). -/
@[expose] noncomputable def oracleTauOne {ι : Type*} [DecidableEq (SyntacticR V L)]
    (ηUp : SyntacticR V L → OracleFOFormula α ι 2) (b : EvalHorizAlpha V L) :
    OracleFOFormula α ι 3 :=
  match b with
  | none =>
      OracleFOFormula.or (OracleFOFormula.ofWordFO (enclosedFormula 0 1 2))
        (OracleFOFormula.ofWordFO (kindPred V .call 2))
  | some s =>
      OracleFOFormula.and (OracleFOFormula.not (OracleFOFormula.ofWordFO (enclosedFormula 0 1 2)))
        (OracleFOFormula.or
          (OracleFOFormula.listOr ((Finset.univ.toList.filter fun c : α =>
            if h : V.IsInt c then (syntacticHom V L).toFunR ⟨[c], .int h⟩ = s.1 else false).map
            fun c => .letter c 2))
          (.ex (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 3))
            (OracleFOFormula.and (.matchRel 3 2) ((ηUp s.1).rename ![3, 2])))))

theorem oracleTauOne_none {ι : Type*} [DecidableEq (SyntacticR V L)]
    (ηUp : SyntacticR V L → OracleFOFormula α ι 2) :
    oracleTauOne V L ηUp none =
      OracleFOFormula.or (OracleFOFormula.ofWordFO (enclosedFormula 0 1 2))
        (OracleFOFormula.ofWordFO (kindPred V .call 2)) := rfl

theorem oracleTauOne_some {ι : Type*} [DecidableEq (SyntacticR V L)]
    (ηUp : SyntacticR V L → OracleFOFormula α ι 2)
    (s : { r : SyntacticR V L //
      ∃ w : WellMatchedWord V, w.val ≠ [] ∧ (syntacticHom V L).toFunR w = r }) :
    oracleTauOne V L ηUp (some s) =
      OracleFOFormula.and (OracleFOFormula.not (OracleFOFormula.ofWordFO (enclosedFormula 0 1 2)))
        (OracleFOFormula.or
          (OracleFOFormula.listOr ((Finset.univ.toList.filter fun c : α =>
            if h : V.IsInt c then (syntacticHom V L).toFunR ⟨[c], .int h⟩ = s.1 else false).map
            fun c => .letter c 2))
          (.ex (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 3))
            (OracleFOFormula.and (.matchRel 3 2) ((ηUp s.1).rename ![3, 2]))))) := rfl

/-- `OracleFOFormula` version of `tauTwo` (`longversion.tex:5420, 6367`). -/
noncomputable def oracleTauTwo {ι : Type*} [Fintype (SyntacticR V L)]
    [DecidableEq (SyntacticR V L)] [DecidableEq (syntacticExtAlgebra V L).O]
    (ηPrev : SyntacticR V L → OracleFOFormula α ι 2) (b : EvalVertAlpha V L) :
    OracleFOFormula α ι 5 :=
  match b with
  | none => OracleFOFormula.not (OracleFOFormula.ofWordFO (pivotFormula 0 1 2 3 4))
  | some f =>
      OracleFOFormula.and (OracleFOFormula.ofWordFO (pivotFormula 0 1 2 3 4))
        (OracleFOFormula.or
          (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.eqOfAdd 4 0))
            (OracleFOFormula.listOr ((Finset.univ.toList.flatMap fun a : α =>
              Finset.univ.toList.filterMap fun c : α =>
                if ha : V.IsCall a then
                  if hc : V.IsRet c then
                    if (syntacticHom V L).toFunO (Context.ofCallRet ha hc) = f.1 then
                      some (OracleFOFormula.and (.letter a 0) (.letter c 3))
                    else none
                  else none
                else none))))
          (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 0 4))
            (.ex (.ex (.ex
              (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 0 5))
                (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 5 4))
                  (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 2 6))
                    (OracleFOFormula.and (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 6 3))
                      (OracleFOFormula.and (.matchRel 5 6)
                        (OracleFOFormula.and
                          (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 2 7))
                          (OracleFOFormula.and
                            (OracleFOFormula.ofWordFO (WordFOFormula.leOfAdd 7 3))
                            (OracleFOFormula.and (.matchRel 4 7)
                              (OracleFOFormula.and
                                (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 7 6))
                                (OracleFOFormula.and
                                  (OracleFOFormula.all <| .imp
                                    (OracleFOFormula.and
                                      (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 5 8))
                                      (OracleFOFormula.ofWordFO (WordFOFormula.ltOfAdd 8 4)))
                                    (OracleFOFormula.not
                                      (OracleFOFormula.ofWordFO (pivotFormula 0 1 2 3 8))))
                                  (OracleFOFormula.listOr
                                    (Finset.univ.toList.flatMap fun rL : SyntacticR V L =>
                                      Finset.univ.toList.flatMap fun rR : SyntacticR V L =>
                                        Finset.univ.toList.flatMap fun a : α =>
                                          Finset.univ.toList.filterMap fun c : α =>
                                            if ha : V.IsCall a then
                                              if hc : V.IsRet c then
                                                if (syntacticExtAlgebra V L).leftMulElem rL *
                                                    (syntacticExtAlgebra V L).rightMulElem rR *
                                                    (syntacticHom V L).toFunO
                                                      (Context.ofCallRet ha hc) = f.1
                                                then
                                                  some (OracleFOFormula.and (.letter a 4)
                                                    (OracleFOFormula.and (.letter c 7)
                                                      (OracleFOFormula.and
                                                        (oracleOpenEvalFormula V L ηPrev rL 5 4)
                                                        (oracleOpenEvalFormula V L ηPrev rR 7 6))))
                                                else none
                                              else none
                                            else none)))))))))))))))))

/-- `OracleFOFormula` version of `chiFormula` (`longversion.tex:6364–6368`). -/
noncomputable def oracleChiFormula {ι : Type*} [Fintype (SyntacticR V L)]
    [DecidableEq (SyntacticR V L)] [Fintype (syntacticExtAlgebra V L).O]
    [DecidableEq (syntacticExtAlgebra V L).O]
    (vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0)
    (ηPrev : SyntacticR V L → OracleFOFormula α ι 2) (e : (syntacticExtAlgebra V L).O) :
    OracleFOFormula α ι 4 := by
  classical
  let τ := oracleTauTwo V L ηPrev
  exact OracleFOFormula.and (OracleFOFormula.ofWordFO (ctxWMFormula V 0 1 2 3))
    (OracleFOFormula.and
      (OracleFOFormula.all <| .imp (OracleFOFormula.ofWordFO (pivotFormula 0 1 2 3 4))
        (OracleFOFormula.listOr ((Finset.univ.toList.filterMap fun f : EvalVertAlpha V L =>
          match f with | none => none | some _ => some (τ f)))))
      (oracleRelativizeInterval (lo := 0) (hi := 1) τ (vForm e)))

private theorem osnoc5_0 {β : Type*} (a b c d e : β) :
    Fin.snoc (α := fun _ => β) ![a, b, c, d] e 0 = a := rfl
private theorem osnoc5_1 {β : Type*} (a b c d e : β) :
    Fin.snoc (α := fun _ => β) ![a, b, c, d] e 1 = b := rfl
private theorem osnoc5_2 {β : Type*} (a b c d e : β) :
    Fin.snoc (α := fun _ => β) ![a, b, c, d] e 2 = c := rfl
private theorem osnoc5_3 {β : Type*} (a b c d e : β) :
    Fin.snoc (α := fun _ => β) ![a, b, c, d] e 3 = d := rfl
private theorem osnoc5_4 {β : Type*} (a b c d e : β) :
    Fin.snoc (α := fun _ => β) ![a, b, c, d] e 4 = e := rfl
private theorem osnoc8_0 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 0 = a := rfl
private theorem osnoc8_2 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 2 = c := rfl
private theorem osnoc8_3 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 3 = d := rfl
private theorem osnoc8_4 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 4 = e := rfl
private theorem osnoc8_5 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 5 = f := rfl
private theorem osnoc8_6 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 6 = g := rfl
private theorem osnoc8_7 {β : Type*} (a b c d e f g h : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h 7 = h := rfl
private theorem osnoc9_0 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 0 = a :=
  rfl
private theorem osnoc9_1 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 1 = b :=
  rfl
private theorem osnoc9_2 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 2 = c :=
  rfl
private theorem osnoc9_3 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 3 = d :=
  rfl
private theorem osnoc9_4 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 4 = e :=
  rfl
private theorem osnoc9_5 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 5 = f :=
  rfl
private theorem osnoc9_8 {β : Type*} (a b c d e f g h i : β) :
    Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β)
      (Fin.snoc (α := fun _ => β) (Fin.snoc (α := fun _ => β) ![a, b, c, d] e) f) g) h) i 8 = i :=
  rfl

private theorem oracleTauTwo_sound {ι : Type*} [Fintype (SyntacticR V L)]
    [DecidableEq (SyntacticR V L)] [DecidableEq (syntacticExtAlgebra V L).O]
    {ηPrev : SyntacticR V L → OracleFOFormula α ι 2}
    {w : List α} {M : Fin w.length → Fin w.length → Prop} {O : ι → Language (Option α)}
    (hM_sub : ∀ p q, M p q → matchingRel V w p q)
    (hη_sound : ∀ (a b : Fin w.length) (r : SyntacticR V L),
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) M O ![a, b] →
        ∃ (_ : a.val ≤ b.val) (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
          (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r)
    {x x' y' y : Fin w.length}
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hmxy : matchingRel V w x y) (hmx'y' : matchingRel V w x' y')
    (hMeq : ∀ p q : Fin w.length,
      ((x.val ≤ p.val ∧ p.val ≤ x'.val) ∨ (y'.val ≤ p.val ∧ p.val ≤ y.val)) →
      ((x.val ≤ q.val ∧ q.val ≤ x'.val) ∨ (y'.val ≤ q.val ∧ q.val ≤ y.val)) →
      (M p q ↔ matchingRel V w p q))
    (z : Fin w.length) (hz1 : x.val ≤ z.val) (hz2 : z.val ≤ x'.val)
    (f : EvalVertAlpha V L)
    (htf : (oracleTauTwo V L ηPrev f).Realize (fun k : Fin w.length => w[k]) M O
      (Fin.snoc ![x, x', y', y] z)) :
    pivotEvalWord V L w x x' y' y ⟨z.val - x.val, by omega⟩ = f := by
  let wf : Fin w.length → α := fun k => w[k]
  change (oracleTauTwo V L ηPrev f).Realize wf M O (Fin.snoc ![x, x', y', y] z) at htf
  have hpiv_eq : ∀ u : Fin w.length,
      (OracleFOFormula.ofWordFO (ι := ι) (pivotFormula 0 1 2 3 4)).Realize wf M O
        (Fin.snoc ![x, x', y', y] u) ↔ IsPivotIn V w x x' y' y u := by
    intro u
    rw [OracleFOFormula.realize_ofWordFO, realize_pivotFormula]
    simp only [osnoc5_0, osnoc5_1, osnoc5_2, osnoc5_3, osnoc5_4, isPivotIn_iff]
    constructor
    · rintro ⟨h1, h2, u', h3, h4, hM⟩; exact ⟨h1, h2, u', h3, h4, hM_sub u u' hM⟩
    · rintro ⟨h1, h2, u', h3, h4, hm⟩
      exact ⟨h1, h2, u', h3, h4, (hMeq u u' (.inl ⟨h1, h2⟩) (.inr ⟨h3, h4⟩)).mpr hm⟩
  cases f with
  | none =>
    have hnp : ¬ IsPivotIn V w x x' y' y z := by
      rw [← hpiv_eq z]; simp only [oracleTauTwo, OracleFOFormula.realize_not] at htf; exact htf
    rw [pivotEvalWord_eq V L w x x' y' y _ z (by dsimp only; omega)]
    simp only [hnp, ↓reduceDIte]
  | some s =>
    simp only [oracleTauTwo, OracleFOFormula.realize_and, OracleFOFormula.realize_or,
      hpiv_eq z] at htf
    obtain ⟨hpiv, hcases⟩ := htf
    rcases hcases with ⟨hzx, hbase_f⟩ | ⟨hxz, hstep_f⟩
    · have hzx' : z = x := by
        simpa only [OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_eqOfAdd,
          osnoc5_0, osnoc5_4] using hzx
      subst hzx'
      simp only [OracleFOFormula.realize_listOr, List.mem_flatMap, List.mem_filterMap,
        Finset.mem_toList, Finset.mem_univ, true_and] at hbase_f
      obtain ⟨_, ⟨a, c, hc_opt⟩, hlet⟩ := hbase_f
      split_ifs at hc_opt with ha hc heq_f
      injection hc_opt with hform; subst hform
      simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_letter,
              osnoc5_0, osnoc5_3] at hlet
      obtain ⟨hwa, hwc⟩ := hlet
      rw [pivotEvalWord_eq V L w z x' y' y _ z (by dsimp only; omega)]
      simp only [hpiv, ↓reduceDIte, ↓reduceIte]
      have hz'_y : Classical.choose hpiv.2.2 = y :=
        matchingRel_unique_right (Classical.choose_spec hpiv.2.2).2.2 hmxy
      refine congrArg some (Subtype.ext ?_)
      rw [← heq_f]
      apply congrArg (syntacticHom V L).toFunO
      apply Context.ext
      · simp only [Context.ofCallRet_left
        ]; exact congrArg (fun u => [u]) hwa
      · simp only [Context.ofCallRet_right,
        hz'_y]; exact congrArg (fun u => [u]) hwc
    · simp only [OracleFOFormula.realize_ofWordFO, WordFOFormula.realize_ltOfAdd,
          OracleFOFormula.realize_matchRel,
              OracleFOFormula.realize_imp, OracleFOFormula.realize_ex, OracleFOFormula.realize_and,
                WordFOFormula.realize_leOfAdd,
        OracleFOFormula.realize_all, OracleFOFormula.realize_not, osnoc5_0, osnoc5_4,
        osnoc8_0, osnoc8_2, osnoc8_3, osnoc8_4, osnoc8_5, osnoc8_6, osnoc8_7,
        osnoc9_4, osnoc9_5, osnoc9_8] at hxz hstep_f
      obtain ⟨p, q, z', hp1, hpz, hq1, hq2, hMpq, hz'1, hz'2, hMzz', hz'q, hno_u, hbig⟩ := hstep_f
      have hmpq := hM_sub p q hMpq
      have hmzz' := hM_sub z z' hMzz'
      have hconsec : ∀ u : Fin w.length, p.val < u.val → u.val < z.val →
          ¬ IsPivotIn V w x x' y' y u := by
        intro u hpu huz hpiv_u
        apply hno_u u ⟨hpu, huz⟩
        have h1 := (hpiv_eq u).mpr hpiv_u
        rw [OracleFOFormula.realize_ofWordFO, realize_pivotFormula] at h1
        rw [realize_pivotFormula]
        simp only [osnoc5_0, osnoc5_1, osnoc5_2, osnoc5_3, osnoc5_4] at h1
        simp only [osnoc9_0, osnoc9_1, osnoc9_2, osnoc9_3, osnoc9_8]
        exact h1
      obtain ⟨_, hwmL, hwmR⟩ := consecutive_pivots_hills_wellMatched hxx' hx'y' hy'y hmxy
        hmx'y' hp1 hpz hz2 hmpq hmzz' hq1 hq2 hz'1 hz'2 hconsec
      rw [OracleFOFormula.realize_listOr] at hbig
      obtain ⟨φ, hφ_mem, hφ_real⟩ := hbig
      simp only [List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
        true_and] at hφ_mem
      obtain ⟨rL, rR, a, c, hopt⟩ := hφ_mem
      split_ifs at hopt with ha hc heq_f
      injection hopt with hform; subst hform
      simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_letter,
        realize_oracleOpenEvalFormula, osnoc8_4, osnoc8_5, osnoc8_6, osnoc8_7] at hφ_real
      obtain ⟨hwa, hwc, hL_ev, hR_ev⟩ := hφ_real
      have hL_ev' : (syntacticHom V L).toFunR
          ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ = rL := by
        rcases hL_ev with ⟨rfl, hadj⟩ | ⟨a', b', ha', hb', hle', hη'⟩
        · have hnil : (w.drop (p.val + 1)).take (z.val - p.val - 1) = [] := by
            rw [show z.val - p.val - 1 = 0 by omega, List.take_zero]
          rw [show (⟨_, hwmL⟩ : WellMatchedWord V) = 1 from WellMatchedWord.ext hnil, map_one]
        · obtain ⟨_, hwm', hev'⟩ := hη_sound a' b' rL hη'
          have heq_sl : (w.drop (p.val + 1)).take (z.val - p.val - 1) =
              (w.drop a'.val).take (b'.val - a'.val + 1) := by rw [ha']; congr 1; omega
          rw [show (⟨_, hwmL⟩ : WellMatchedWord V) = ⟨_, hwm'⟩ from WellMatchedWord.ext heq_sl]
          exact hev'
      have hR_ev' : (syntacticHom V L).toFunR
          ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ = rR := by
        rcases hR_ev with ⟨rfl, hadj⟩ | ⟨a', b', ha', hb', hle', hη'⟩
        · have hnil : (w.drop (z'.val + 1)).take (q.val - z'.val - 1) = [] := by
            rw [show q.val - z'.val - 1 = 0 by omega, List.take_zero]
          rw [show (⟨_, hwmR⟩ : WellMatchedWord V) = 1 from WellMatchedWord.ext hnil, map_one]
        · obtain ⟨_, hwm', hev'⟩ := hη_sound a' b' rR hη'
          have heq_sl : (w.drop (z'.val + 1)).take (q.val - z'.val - 1) =
              (w.drop a'.val).take (b'.val - a'.val + 1) := by rw [ha']; congr 1; omega
          rw [show (⟨_, hwmR⟩ : WellMatchedWord V) = ⟨_, hwm'⟩ from WellMatchedWord.ext heq_sl]
          exact hev'
      have hz'_eq : Classical.choose hpiv.2.2 = z' :=
        matchingRel_unique_right (Classical.choose_spec hpiv.2.2).2.2 hmzz'
      have hprev_ex : ∃ p₁ q₁ : Fin w.length, x.val ≤ p₁.val ∧ p₁.val < z.val ∧
          y'.val ≤ q₁.val ∧ q₁.val ≤ y.val ∧ matchingRel V w p₁ q₁ ∧
          (∀ u : Fin w.length, p₁.val < u.val → u.val < z.val → ¬ IsPivotIn V w x x' y' y u) ∧
          WellMatched V ((w.drop (p₁.val + 1)).take (z.val - p₁.val - 1)) ∧
          WellMatched V ((w.drop ((Classical.choose hpiv.2.2).val + 1)).take
            (q₁.val - (Classical.choose hpiv.2.2).val - 1)) :=
        ⟨p, q, hp1, hpz, hq1, hq2, hmpq, hconsec, hwmL, by rw [hz'_eq]; exact hwmR⟩
      rw [pivotEvalWord_eq V L w x x' y' y _ z (by dsimp only; omega)]
      have hzne : z ≠ x := fun h => by rw [h] at hxz; exact lt_irrefl _ hxz
      simp only [hpiv, ↓reduceDIte, hzne, ↓reduceIte]
      split_ifs with hprev_g
      swap; · exact absurd hprev_ex hprev_g
      have hs := Classical.choose_spec (Classical.choose_spec hprev_g)
      have hpeq : Classical.choose hprev_g = p := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
        · exact hs.2.2.2.2.2.1 p hlt' hpz ⟨hp1, by omega, q, hq1, hq2, hmpq⟩
        · exact hconsec _ hgt' hs.2.1 ⟨hs.1, by omega, _, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1⟩
      have hqeq : Classical.choose (Classical.choose_spec hprev_g) = q :=
        matchingRel_unique_right (hpeq ▸ hs.2.2.2.2.1) hmpq
      refine congrArg some (Subtype.ext ?_)
      have hrhs : s.val = (syntacticHom V L).toFunO
          (Context.ofPair ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩
            ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ *
            Context.ofCallRet ha hc) := by
        rw [← heq_f, ← hL_ev', ← hR_ev', ← (syntacticHom V L).map_leftMul,
          ← (syntacticHom V L).map_rightMul, ← map_mul, ← map_mul, ← Context.ofPair_eq_mul]
      rw [hrhs]
      apply congrArg (syntacticHom V L).toFunO
      have hpeq_v : (Classical.choose hprev_g).val = p.val := congrArg Fin.val hpeq
      have hqeq_v : (Classical.choose (Classical.choose_spec hprev_g)).val = q.val :=
        congrArg Fin.val hqeq
      have hz'_v : (Classical.choose hpiv.2.2).val = z'.val := congrArg Fin.val hz'_eq
      have hret_eq : [w[Classical.choose hpiv.2.2]] = [c] :=
        (congrArg (fun u : Fin w.length => [w[u]]) hz'_eq).trans (congrArg (fun u => [u]) hwc)
      apply Context.ext
      · simp only [Context.mul_left, Context.ofPair_left,
        Context.ofCallRet_left, hpeq_v]
        exact congrArg (_ ++ ·) (congrArg (fun u => [u]) hwa)
      · simp only [Context.mul_right, Context.ofPair_right,
        Context.ofCallRet_right]
        rw [hqeq_v, hz'_v, hret_eq]

private theorem oracleTauTwo_complete {ι : Type*} [Fintype (SyntacticR V L)]
    [DecidableEq (SyntacticR V L)] [DecidableEq (syntacticExtAlgebra V L).O]
    {ηPrev : SyntacticR V L → OracleFOFormula α ι 2}
    {w : List α} {O : ι → Language (Option α)} {d : ℕ}
    (hη_comp : ∀ (a b : Fin w.length) (r : SyntacticR V L), a.val ≤ b.val →
      ∀ (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
      IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L) r →
      nestingDepth ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ ≤ d →
      (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r →
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) (matchingRel V w) O ![a, b])
    {x x' y' y : Fin w.length}
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hmxy : matchingRel V w x y) (hmx'y' : matchingRel V w x' y')
    (hhills : ∀ p q z z' : Fin w.length,
      x.val ≤ p.val → p.val < z.val → z.val ≤ x'.val →
      y'.val ≤ z'.val → z'.val < q.val → q.val ≤ y.val →
      matchingRel V w p q → matchingRel V w z z' →
      (∀ u : Fin w.length, p.val < u.val → u.val < z.val → ¬ IsPivotIn V w x x' y' y u) →
      ∀ (hwmL : WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)))
        (hwmR : WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1))),
      nestingDepth ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ ≤ d ∧
      nestingDepth ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ ≤ d ∧
      IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
        ((syntacticHom V L).toFunR ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩) ∧
      IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
        ((syntacticHom V L).toFunR ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩))
    (z : Fin w.length) (hpiv : IsPivotIn V w x x' y' y z) :
    ∃ f : { e : (syntacticExtAlgebra V L).O //
        ∃ c : Context V, 0 < c.delta ∧ (syntacticHom V L).toFunO c = e },
      (oracleTauTwo V L ηPrev (some f)).Realize (fun k : Fin w.length => w[k])
        (matchingRel V w) O (Fin.snoc ![x, x', y', y] z) := by
  obtain ⟨hz1, hz2, z', hz'1, hz'2, hmzz'⟩ := hpiv
  by_cases hzx : z = x
  · subst hzx
    have hz'y : z' = y := matchingRel_unique_right hmzz' hmxy
    subst z'
    let c := Context.ofCallRet hmxy.2.1 hmxy.2.2.1
    have hcd : 0 < c.delta := by
      rw [Context.delta_eq]; simp only [c, Context.ofCallRet_left]
      rw [heightDelta_singleton, V.letterDelta_call hmxy.2.1]; omega
    refine ⟨⟨(syntacticHom V L).toFunO c, c, hcd, rfl⟩, ?_⟩
    simp only [oracleTauTwo, OracleFOFormula.realize_and, OracleFOFormula.realize_or,
      OracleFOFormula.realize_ofWordFO, realize_pivotFormula, WordFOFormula.realize_eqOfAdd,
      osnoc5_0, osnoc5_1, osnoc5_2, osnoc5_3, osnoc5_4]
    refine ⟨⟨le_rfl, hxx', y, hy'y, le_rfl, hmxy⟩, .inl ⟨trivial, ?_⟩⟩
    rw [OracleFOFormula.realize_listOr]
    refine ⟨OracleFOFormula.and (.letter w[z] 0) (.letter w[y] 3), ?_,
      by simp⟩
    simp only [List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
    refine ⟨w[z], w[y], ?_⟩
    simp only [hmxy.2.1, hmxy.2.2.1, ↓reduceDIte, c, ↓reduceIte]
  · classical
    let S : Finset ℕ := (Finset.Ico x.val z.val).filter fun k =>
      ∃ hk : k < w.length, IsPivotIn V w x x' y' y ⟨k, hk⟩
    have hxS : x.val ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨le_rfl, by have := Fin.val_ne_of_ne hzx; omega⟩,
        x.isLt, ⟨le_rfl, hxx', y, hy'y, le_rfl, hmxy⟩⟩
    let pVal := S.max' ⟨x.val, hxS⟩
    have hpS : pVal ∈ S := Finset.max'_mem S ⟨x.val, hxS⟩
    have hp_ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hpS).1
    obtain ⟨hp_lt, hp_piv⟩ := (Finset.mem_filter.mp hpS).2
    let p : Fin w.length := ⟨pVal, hp_lt⟩
    have hp_ge_x : x.val ≤ p.val := hp_ico.1
    have hp_lt_z : p.val < z.val := hp_ico.2
    obtain ⟨q, hq1, hq2, hmpq⟩ := hp_piv.2.2
    have hcons : ∀ u : Fin w.length, p.val < u.val → u.val < z.val →
        ¬ IsPivotIn V w x x' y' y u := by
      intro u hpu huz hpiv_u
      have huS : u.val ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, huz⟩, u.isLt, hpiv_u⟩
      have hmax := Finset.le_max' S u.val huS
      dsimp only [p, pVal] at hpu; omega
    obtain ⟨hz'q, hwmL, hwmR⟩ := consecutive_pivots_hills_wellMatched hxx' hx'y' hy'y hmxy
      hmx'y' hp_ge_x hp_lt_z hz2 hmpq hmzz' hq1 hq2 hz'1 hz'2 hcons
    obtain ⟨hndL, hndR, hrL_reach, hrR_reach⟩ := hhills p q z z' hp_ge_x hp_lt_z hz2 hz'1 hz'q hq2
      hmpq hmzz' hcons hwmL hwmR
    let wL : WellMatchedWord V := ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩
    let wR : WellMatchedWord V := ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩
    let c := Context.ofPair wL wR * Context.ofCallRet hmzz'.2.1 hmzz'.2.2.1
    have hcd : 0 < c.delta := by
      rw [Context.delta_mul, Context.delta_eq, Context.delta_eq]
      simp only [Context.ofPair_left, Context.ofCallRet_left
        ]
      rw [wL.prop.heightDelta_eq_zero, heightDelta_singleton, V.letterDelta_call hmzz'.2.1]
      omega
    refine ⟨⟨(syntacticHom V L).toFunO c, c, hcd, rfl⟩, ?_⟩
    simp only [oracleTauTwo, OracleFOFormula.realize_and, OracleFOFormula.realize_or,
      OracleFOFormula.realize_ofWordFO, realize_pivotFormula, WordFOFormula.realize_ltOfAdd,
      OracleFOFormula.realize_matchRel,
          OracleFOFormula.realize_imp, OracleFOFormula.realize_ex,
            WordFOFormula.realize_leOfAdd, OracleFOFormula.realize_all,
      OracleFOFormula.realize_not, osnoc5_0, osnoc5_1, osnoc5_2, osnoc5_3, osnoc5_4,
      osnoc8_0, osnoc8_2, osnoc8_3, osnoc8_4, osnoc8_5, osnoc8_6, osnoc8_7,
      osnoc9_0, osnoc9_1, osnoc9_2, osnoc9_3, osnoc9_4, osnoc9_5, osnoc9_8]
    refine ⟨⟨hz1, hz2, z', hz'1, hz'2, hmzz'⟩, .inr ⟨by have := Fin.val_ne_of_ne hzx; omega,
      p, q, z', hp_ge_x, hp_lt_z, hq1, hq2, hmpq, hz'1, hz'2, hmzz', hz'q,
      fun u ⟨hpu, huz⟩ hu_piv => hcons u hpu huz hu_piv, ?_⟩⟩
    rw [OracleFOFormula.realize_listOr]
    let rL := (syntacticHom V L).toFunR wL
    let rR := (syntacticHom V L).toFunR wR
    have hmul_c : (syntacticExtAlgebra V L).leftMulElem rL *
        (syntacticExtAlgebra V L).rightMulElem rR *
        (syntacticHom V L).toFunO (Context.ofCallRet hmzz'.2.1 hmzz'.2.2.1) =
        (syntacticHom V L).toFunO c := by
      rw [← (syntacticHom V L).map_leftMul, ← (syntacticHom V L).map_rightMul,
        ← map_mul, ← map_mul, ← Context.ofPair_eq_mul]
    refine ⟨OracleFOFormula.and (.letter w[z] 4) (OracleFOFormula.and (.letter w[z'] 7)
      (OracleFOFormula.and (oracleOpenEvalFormula V L ηPrev rL 5 4)
        (oracleOpenEvalFormula V L ηPrev rR 7 6))), ?_, ?_⟩
    · simp only [List.mem_flatMap, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
      refine ⟨rL, rR, w[z], w[z'], ?_⟩
      simp only [hmzz'.2.1, hmzz'.2.2.1, ↓reduceDIte, hmul_c, ↓reduceIte]
    · simp only [OracleFOFormula.realize_and, OracleFOFormula.realize_letter,
        realize_oracleOpenEvalFormula, osnoc8_4, osnoc8_5, osnoc8_6, osnoc8_7]
      refine ⟨trivial, trivial, ?_, ?_⟩
      · by_cases hadj : z.val = p.val + 1
        · left
          have hnil : wL = 1 := WellMatchedWord.ext (by
            simp only [wL, show z.val - p.val - 1 = 0 by omega, List.take_zero]; rfl)
          exact ⟨by dsimp only [rL]; rw [hnil, map_one], hadj⟩
        · right
          let a' : Fin w.length := ⟨p.val + 1, by omega⟩
          let b' : Fin w.length := ⟨z.val - 1, by omega⟩
          have heq : (w.drop a'.val).take (b'.val - a'.val + 1) = wL.val := by
            dsimp only [a', b', wL]; congr 1; omega
          have hwm' : WellMatched V ((w.drop a'.val).take (b'.val - a'.val + 1)) := heq ▸ wL.prop
          have hEqW : (⟨_, hwm'⟩ : WellMatchedWord V) = wL := WellMatchedWord.ext heq
          exact ⟨a', b', rfl, by dsimp only [b']; omega, by dsimp only [a', b']; omega,
            hη_comp a' b' rL (by dsimp only [a', b']; omega) hwm' hrL_reach
              (by rw [hEqW]; exact hndL) (by rw [hEqW])⟩
      · by_cases hadj : q.val = z'.val + 1
        · left
          have hnil : wR = 1 := WellMatchedWord.ext (by
            simp only [wR, show q.val - z'.val - 1 = 0 by omega, List.take_zero]; rfl)
          exact ⟨by dsimp only [rR]; rw [hnil, map_one], hadj⟩
        · right
          let a' : Fin w.length := ⟨z'.val + 1, by omega⟩
          let b' : Fin w.length := ⟨q.val - 1, by omega⟩
          have heq : (w.drop a'.val).take (b'.val - a'.val + 1) = wR.val := by
            dsimp only [a', b', wR]; congr 1; omega
          have hwm' : WellMatched V ((w.drop a'.val).take (b'.val - a'.val + 1)) := heq ▸ wR.prop
          have hEqW : (⟨_, hwm'⟩ : WellMatchedWord V) = wR := WellMatchedWord.ext heq
          exact ⟨a', b', rfl, by dsimp only [b']; omega, by dsimp only [a', b']; omega,
            hη_comp a' b' rR (by dsimp only [a', b']; omega) hwm' hrR_reach
              (by rw [hEqW]; exact hndR) (by rw [hEqW])⟩

/-- Soundness of `oracleChiFormula` under any sub-matching `M ≤ matchingRel V w`. -/
theorem oracleChiFormula_sound {ι : Type*} [Fintype (SyntacticR V L)]
    [DecidableEq (SyntacticR V L)] [Fintype (syntacticExtAlgebra V L).O]
    [DecidableEq (syntacticExtAlgebra V L).O]
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    {e : (syntacticExtAlgebra V L).O}
    (hv_fo : (vForm e).IsFOPlus) (hv_lang : (vForm e).language = evalVertLang V L e)
    {ηPrev : SyntacticR V L → OracleFOFormula α ι 2}
    {w : List α} {M : Fin w.length → Fin w.length → Prop} {O : ι → Language (Option α)}
    (hM_sub : ∀ p q, M p q → matchingRel V w p q)
    (hη_sound : ∀ (a b : Fin w.length) (r : SyntacticR V L),
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) M O ![a, b] →
        ∃ (_ : a.val ≤ b.val) (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
          (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r)
    (x x' y' y : Fin w.length)
    (hchi_r : (oracleChiFormula V L vForm ηPrev e).Realize
      (fun k : Fin w.length => w[k]) M O ![x, x', y', y]) :
    ∃ (_ : x.val ≤ x'.val) (_ : x'.val < y'.val) (_ : y'.val ≤ y.val)
      (_ : matchingRel V w x y) (_ : matchingRel V w x' y')
      (hwm_ctx : WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
        (w.drop y'.val).take (y.val - y'.val + 1))),
      (syntacticHom V L).toFunO ⟨_, _, hwm_ctx⟩ = e := by
  let wf : Fin w.length → α := fun k => w[k]
  change (oracleChiFormula V L vForm ηPrev e).Realize wf M O ![x, x', y', y] at hchi_r
  simp only [oracleChiFormula, OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
    realize_ctxWMFormula, OracleFOFormula.realize_all,
          OracleFOFormula.realize_imp,
    OracleFOFormula.realize_listOr, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
    true_and, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hchi_r
  obtain ⟨⟨hxx', hx'y', hy'y, hMxy, hMx'y', hcall_ctx⟩, hpiv_ok, hrel⟩ := hchi_r
  obtain ⟨hwm_ctx, _, hMeq⟩ := matchingRel_eq_on_ctx hM_sub hxx' hx'y' hy'y hMxy hMx'y' hcall_ctx
  have hmxy := hM_sub x y hMxy
  have hmx'y' := hM_sub x' y' hMx'y'
  have htau2_iff : ∀ (z : Fin w.length) (hz1 : x.val ≤ z.val) (hz2 : z.val ≤ x'.val)
      (f : EvalVertAlpha V L),
      (oracleTauTwo V L ηPrev f).Realize wf M O (Fin.snoc ![x, x', y', y] z) ↔
        pivotEvalWord V L w x x' y' y ⟨z.val - x.val, by omega⟩ = f := by
    intro z hz1 hz2 f
    refine ⟨fun h => oracleTauTwo_sound V L hM_sub hη_sound hxx' hx'y' hy'y hmxy hmx'y' hMeq
        z hz1 hz2 f h, fun h => ?_⟩
    by_cases hpiv : IsPivotIn V w x x' y' y z
    · have hpiv_r : (pivotFormula 0 1 2 3 4).Realize wf M (Fin.snoc ![x, x', y', y] z) := by
        rw [realize_pivotFormula]
        simp only [osnoc5_0, osnoc5_1, osnoc5_2, osnoc5_3, osnoc5_4]
        obtain ⟨_, _, z', h1, h2, hmz⟩ := hpiv
        exact ⟨hz1, hz2, z', h1, h2, (hMeq z z' (.inl ⟨hz1, hz2⟩) (.inr ⟨h1, h2⟩)).mpr hmz⟩
      obtain ⟨_, ⟨f', hf'_opt⟩, htf'⟩ := hpiv_ok z hpiv_r
      cases f' with
      | none => cases hf'_opt
      | some s' =>
        injection hf'_opt with hform; subst hform
        have hfeq := oracleTauTwo_sound V L hM_sub hη_sound hxx' hx'y' hy'y hmxy hmx'y' hMeq
          z hz1 hz2 (some s') htf'
        rw [← h, hfeq]; exact htf'
    · have hnone : pivotEvalWord V L w x x' y' y ⟨z.val - x.val, by omega⟩ = none := by
        rw [pivotEvalWord_eq V L w x x' y' y _ z (by dsimp only; omega)]
        simp only [hpiv, ↓reduceDIte]
      rw [← h, hnone]
      simp only [oracleTauTwo, OracleFOFormula.realize_not, OracleFOFormula.realize_ofWordFO,
        realize_pivotFormula, osnoc5_0, osnoc5_1, osnoc5_2, osnoc5_3, osnoc5_4]
      rintro ⟨_, _, z', h1, h2, hM⟩
      exact hpiv ⟨hz1, hz2, z', h1, h2, hM_sub z z' hM⟩
  have hmem := (realize_oracleRelativizeInterval_sentence (lo := (0 : Fin 4)) (hi := (1 : Fin 4))
    (ctx := ![x, x', y', y]) hxx' htau2_iff (vForm e) hv_fo).mp hrel
  rw [hv_lang] at hmem
  have hspec := pivotEvalWord_spec (L := L) w x x' y' y hxx' hx'y' hy'y hmxy hmx'y' hwm_ctx
  have hev : evalVertHom V L (FreeMonoid.ofList (List.ofFn
      (pivotEvalWord V L w x x' y' y))) = e := hmem.2
  rw [hspec.2] at hev
  exact ⟨hxx', hx'y', hy'y, hmxy, hmx'y', hwm_ctx, hev⟩

/-- Completeness of `oracleChiFormula` on exact matching `M = matchingRel V w` when all
consecutive-pivot hills are reachable and have nesting depth `≤ d`. -/
theorem oracleChiFormula_complete {ι : Type*} [Fintype (SyntacticR V L)]
    [DecidableEq (SyntacticR V L)] [Fintype (syntacticExtAlgebra V L).O]
    [DecidableEq (syntacticExtAlgebra V L).O]
    {vForm : (syntacticExtAlgebra V L).O → WordFOFormula (EvalVertAlpha V L) 0}
    {e : (syntacticExtAlgebra V L).O}
    (hv_fo : (vForm e).IsFOPlus) (hv_lang : (vForm e).language = evalVertLang V L e)
    {ηPrev : SyntacticR V L → OracleFOFormula α ι 2}
    {w : List α} {O : ι → Language (Option α)} {d : ℕ}
    (hη_sound : ∀ (a b : Fin w.length) (r : SyntacticR V L),
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) (matchingRel V w) O ![a, b] →
        ∃ (_ : a.val ≤ b.val) (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
          (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r)
    (hη_comp : ∀ (a b : Fin w.length) (r : SyntacticR V L), a.val ≤ b.val →
      ∀ (hwm : WellMatched V ((w.drop a.val).take (b.val - a.val + 1))),
      IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L) r →
      nestingDepth ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ ≤ d →
      (syntacticHom V L).toFunR ⟨(w.drop a.val).take (b.val - a.val + 1), hwm⟩ = r →
      (ηPrev r).Realize (fun k : Fin w.length => w[k]) (matchingRel V w) O ![a, b])
    {x x' y' y : Fin w.length}
    (hxx' : x.val ≤ x'.val) (hx'y' : x'.val < y'.val) (hy'y : y'.val ≤ y.val)
    (hmxy : matchingRel V w x y) (hmx'y' : matchingRel V w x' y')
    (hwm_ctx : WellMatched V ((w.drop x.val).take (x'.val - x.val + 1) ++
      (w.drop y'.val).take (y.val - y'.val + 1)))
    (hev : (syntacticHom V L).toFunO ⟨_, _, hwm_ctx⟩ = e)
    (hhills : ∀ p q z z' : Fin w.length,
      x.val ≤ p.val → p.val < z.val → z.val ≤ x'.val →
      y'.val ≤ z'.val → z'.val < q.val → q.val ≤ y.val →
      matchingRel V w p q → matchingRel V w z z' →
      (∀ u : Fin w.length, p.val < u.val → u.val < z.val → ¬ IsPivotIn V w x x' y' y u) →
      ∀ (hwmL : WellMatched V ((w.drop (p.val + 1)).take (z.val - p.val - 1)))
        (hwmR : WellMatched V ((w.drop (z'.val + 1)).take (q.val - z'.val - 1))),
      nestingDepth ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩ ≤ d ∧
      nestingDepth ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩ ≤ d ∧
      IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
        ((syntacticHom V L).toFunR ⟨(w.drop (p.val + 1)).take (z.val - p.val - 1), hwmL⟩) ∧
      IsReachableR (syntacticExtAlgebra V L) (syntacticAccept V L)
        ((syntacticHom V L).toFunR ⟨(w.drop (z'.val + 1)).take (q.val - z'.val - 1), hwmR⟩)) :
    (oracleChiFormula V L vForm ηPrev e).Realize
      (fun k : Fin w.length => w[k]) (matchingRel V w) O ![x, x', y', y] := by
  let wf : Fin w.length → α := fun k => w[k]
  have hpiv_real : ∀ (z : Fin w.length), IsPivotIn V w x x' y' y z →
      ∃ f : { e : (syntacticExtAlgebra V L).O //
          ∃ c : Context V, 0 < c.delta ∧ (syntacticHom V L).toFunO c = e },
        (oracleTauTwo V L ηPrev (some f)).Realize wf (matchingRel V w) O
          (Fin.snoc ![x, x', y', y] z) :=
    fun z hpiv => oracleTauTwo_complete V L hη_comp hxx' hx'y' hy'y hmxy hmx'y' hhills z hpiv
  have htau2_iff : ∀ (z : Fin w.length) (hz1 : x.val ≤ z.val) (hz2 : z.val ≤ x'.val)
      (f : EvalVertAlpha V L),
      (oracleTauTwo V L ηPrev f).Realize wf (matchingRel V w) O (Fin.snoc ![x, x', y', y] z) ↔
        pivotEvalWord V L w x x' y' y ⟨z.val - x.val, by omega⟩ = f := by
    intro z hz1 hz2 f
    refine ⟨fun h => oracleTauTwo_sound V L (fun _ _ h => h) hη_sound hxx' hx'y' hy'y hmxy hmx'y'
        (fun _ _ _ _ => Iff.rfl) z hz1 hz2 f h, fun h => ?_⟩
    by_cases hpiv : IsPivotIn V w x x' y' y z
    · obtain ⟨f', htf'⟩ := hpiv_real z hpiv
      have heq := oracleTauTwo_sound V L (fun _ _ h => h) hη_sound hxx' hx'y' hy'y hmxy hmx'y'
        (fun _ _ _ _ => Iff.rfl) z hz1 hz2 (some f') htf'
      rw [← h, heq]; exact htf'
    · have hnone : pivotEvalWord V L w x x' y' y ⟨z.val - x.val, by omega⟩ = none := by
        rw [pivotEvalWord_eq V L w x x' y' y _ z (by dsimp only; omega)]
        simp only [hpiv, ↓reduceDIte]
      rw [← h, hnone]
      simp only [oracleTauTwo, OracleFOFormula.realize_not, OracleFOFormula.realize_ofWordFO,
        realize_pivotFormula, osnoc5_0, osnoc5_1, osnoc5_2, osnoc5_3, osnoc5_4]
      exact hpiv
  simp only [oracleChiFormula, OracleFOFormula.realize_and, OracleFOFormula.realize_ofWordFO,
    realize_ctxWMFormula, OracleFOFormula.realize_all,
          OracleFOFormula.realize_imp,
    OracleFOFormula.realize_listOr, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ,
    true_and, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨⟨hxx', hx'y', hy'y, hmxy, hmx'y',
      matchingRel_ctx_partners hxx' hx'y' hy'y hmxy hmx'y'⟩, fun z hz_piv => ?_, ?_⟩
  · rw [realize_pivotFormula] at hz_piv
    simp only [osnoc5_0, osnoc5_1, osnoc5_2, osnoc5_3, osnoc5_4] at hz_piv
    obtain ⟨f', htf'⟩ := hpiv_real z hz_piv
    exact ⟨oracleTauTwo V L ηPrev (some f'), ⟨some f', rfl⟩, htf'⟩
  · refine (realize_oracleRelativizeInterval_sentence (lo := (0 : Fin 4)) (hi := (1 : Fin 4))
      (ctx := ![x, x', y', y]) hxx' htau2_iff (vForm e) hv_fo).mpr ?_
    rw [hv_lang]
    have hspec := pivotEvalWord_spec (L := L) w x x' y' y hxx' hx'y' hy'y hmxy hmx'y' hwm_ctx
    exact ⟨hspec.1, hspec.2.trans hev⟩

end OracleEvalSec

end Papers.arxiv_2302_13116
