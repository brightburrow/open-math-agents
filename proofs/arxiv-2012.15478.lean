import OMAStatements.S_arxiv_2012_15478

-- Problem: N-quandles of links
-- Upstream: formal-conjectures statements/arxiv-2012.15478.lean:0 (declaration OMA.S_arxiv_2012_15478.main)
-- Credit: @brightburrow (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_arxiv_2012_15478

private lemma ex_exInv {Q : Type} [Rack Q] (x y : Q) : ex (exInv x y) y = x :=
  Rack.right_inv y x

private lemma exInv_ex {Q : Type} [Rack Q] (x y : Q) : exInv (ex x y) y = x :=
  Rack.left_inv y x

private lemma ex_distrib {Q : Type} [Rack Q] (x y z : Q) :
    ex (ex x y) z = ex (ex x z) (ex y z) :=
  Shelf.self_distrib

private lemma exIter_inv {Q : Type} [Rack Q] {u v : Q}
    (hu : ∀ x : Q, ex (ex x u) u = x) (hv : ∀ x : Q, ex (ex x v) v = x)
    (t : ℕ) (x : Q) :
    exIter v u t (exIter u v t x) = x := by
  induction t with
  | zero => rfl
  | succ n ih =>
    unfold exIter at ih ⊢
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [hv, hu]
    exact ih

private lemma exIter_ex {Q : Type} [Rack Q] (u v : Q) (t : ℕ) (x y : Q) :
    exIter u v t (ex x y) = ex (exIter u v t x) (exIter u v t y) := by
  induction t with
  | zero => rfl
  | succ n ih =>
    unfold exIter at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih, ex_distrib _ _ u, ex_distrib _ _ v]

private lemma exIter_exInv {Q : Type} [Rack Q] (u v : Q) (t : ℕ) (x y : Q) :
    exIter u v t (exInv x y) = exInv (exIter u v t x) (exIter u v t y) := by
  have h := exIter_ex u v t (exInv x y) y
  rw [ex_exInv] at h
  rw [h, exInv_ex]

private lemma exIter_fix {Q : Type} [Rack Q] {u v c : Q}
    (hc : ex (ex c u) v = c) (t : ℕ) :
    exIter u v t c = c := by
  induction t with
  | zero => rfl
  | succ n ih =>
    unfold exIter at ih ⊢
    rw [Function.iterate_succ_apply', ih, hc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_15478.main := by
  intro Q _ a b c t ha hb hR1 hR2 hR3
  have hP1 : exIter b a t (exInv a c) = b := by
    have h1 : exIter a b t b = exInv a c := by
      rw [← exInv_ex (exIter a b t b) c, hR3]
    rw [← h1, exIter_inv ha hb]
  have hba_c : ex (ex c b) a = c := by
    calc ex (ex c b) a = ex (ex (ex (ex c a) b) b) a := by rw [hR1]
      _ = ex (ex c a) a := by rw [hb]
      _ = c := ha c
  have hfix : exIter b a t c = c := exIter_fix hba_c t
  have hP2 : exInv (exIter b a t a) c = b := by
    calc exInv (exIter b a t a) c
        = exInv (exIter b a t a) (exIter b a t c) := by rw [hfix]
      _ = exIter b a t (exInv a c) := (exIter_exInv b a t a c).symm
      _ = b := hP1
  have hφa : exIter b a t a = ex b c := by
    rw [← ex_exInv (exIter b a t a) c, hP2]
  have hP4 : ex (ex (ex b c) b) c = b := by
    rw [← hφa]
    exact hR2
  have hP3 : ex (ex (ex a c) a) c = a := by
    have hstep : exIter b a t (ex (ex (ex a c) a) c) = exIter b a t a := by
      rw [exIter_ex, exIter_ex, exIter_ex, hfix, hφa]
      rw [← ex_distrib (ex b c) b c, hP4]
    calc ex (ex (ex a c) a) c
        = exIter a b t (exIter b a t (ex (ex (ex a c) a) c)) := (exIter_inv hb ha t _).symm
      _ = exIter a b t (exIter b a t a) := by rw [hstep]
      _ = a := exIter_inv hb ha t a
  exact ⟨hP1, hP2, hP3, hP4⟩
