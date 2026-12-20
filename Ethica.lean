/-
  Ethica
  ================
  A machine-verified constructive philosophical system in Lean 4,
  combining Fallibilist Epistemology, Explicit-Axiom Dignity Ethics,
  Epistemic Ethics, and Historical Audits of landmark philosophical arguments.
-/

-- Volume 0: Core semantic & audit infrastructure
import Ethica.Core.Modal
import Ethica.Core.Audit
import Ethica.Epistemology.Basic
import Ethica.Ethics.Deontic

-- Appendix: Historical Audits (Motivation & Stress-Tests)
import Ethica.Audits.Gettier
import Ethica.Audits.FitchParadox
import Ethica.Audits.MooreAndKK
import Ethica.Audits.HumeGuillotine
import Ethica.Audits.ChisholmParadox
import Ethica.Audits.ParfitRepugnant
import Ethica.Audits.KantianUniversal

-- Volumes I–III: The Constructive Philosophical System
import Ethica.System.Epistemology
import Ethica.System.Ethics
import Ethica.System.EpistemicEthics
