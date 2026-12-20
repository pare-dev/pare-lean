import PareLean.StrUtil
import PareLean.Sha256
import PareLean.Report
import PareLean.Baseline
import PareLean.Config
import PareLean.Discovery
import PareLean.Directives
import PareLean.Dag
import PareLean.Soundness
import PareLean.Dedup
import PareLean.Verifier
import PareLean.Autofix
import PareLean.Cli

namespace PareLean
def version : String := PareLean.Cli.toolVersion
def specRef : String := PareLean.Cli.toolSpecRef
end PareLean
