import OMAStatements.S_mo_447673

-- Problem: The number of roots of the sum of radicals
-- Upstream: formal-conjectures statements/mo-447673.lean:0 (declaration OMA.S_mo_447673.main)
-- Credit: @brightburrow (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_447673.main := by
  intro a k x hk hax
  rw [mul_eq_zero, or_iff_right hk, Real.sqrt_eq_zero (sub_nonneg.mpr hax), sub_eq_zero]

