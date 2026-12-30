import GaudisCrypt.Logic.AbstractCallTest
import GaudisCrypt.Logic.ECAliasTest
import GaudisCrypt.Logic.ECAutoTest
import GaudisCrypt.Logic.ECCallsTest
import GaudisCrypt.Logic.CalleeNormTest
import GaudisCrypt.Logic.ECCloseTest
import GaudisCrypt.Logic.ECConseqTest
import GaudisCrypt.Logic.ECGoalsTest
import GaudisCrypt.Logic.ECIfTest
import GaudisCrypt.Logic.ECLoopTest
import GaudisCrypt.Logic.ECProgressTest
import GaudisCrypt.Logic.ECRulesTest
import GaudisCrypt.Logic.ECSpTest
import GaudisCrypt.Logic.ECTransTest
import GaudisCrypt.Logic.ECConseqHoareTest
import GaudisCrypt.Logic.ECModuleTacticsTest
import GaudisCrypt.Logic.ECProcInvTest
import GaudisCrypt.Syntax.CloneTest
import GaudisCrypt.Logic.ECWhileRelTest
import GaudisCrypt.Logic.ECWhileHoareTest
import GaudisCrypt.Logic.ECProcViewsTest
import GaudisCrypt.Logic.GlobWritesTest
import GaudisCrypt.Logic.InlineTest
import GaudisCrypt.Logic.PHoareSeqTest
import GaudisCrypt.Logic.ByPrTest
import GaudisCrypt.Logic.PHoareRndTest
import GaudisCrypt.Logic.ECRndTest
import GaudisCrypt.Logic.PHoareWhileRevTest
import GaudisCrypt.Logic.ECCallTrueTest
import GaudisCrypt.Logic.ECCallMultiProcTest
import GaudisCrypt.Syntax.ModuleVarTest
import GaudisCrypt.Logic.PHoareExactTest
import GaudisCrypt.Logic.ECTransProcTest
import GaudisCrypt.Logic.ECInlineParamsTest
import GaudisCrypt.Logic.PHoareWpTest
import GaudisCrypt.Logic.PRHLWpTest
import GaudisCrypt.Logic.ReadNormTest
import GaudisCrypt.Logic.StmtSwapTest

/-!
# Tactic regression tests

Run `lake build GaudisCrypt.PilotCheck` after a tactic change. Add new tactic tests
here and to `GaudisCrypt.lean`. Run the full `lake build` before pushing.

The SHA-3 port is a separate downstream test in https://github.com/dfirsov/fm-sha3.
Build it against the Gaudí revision under test.
-/
