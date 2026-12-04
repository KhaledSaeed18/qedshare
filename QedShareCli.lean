import QedShareCli.Args
import QedShareCli.Pipeline
import QedShareCli.LineCut
import QedShareCli.LineSpec
import QedShareCli.Fast
import QedShareCli.Main
import QedShareCli.Facts
import QedShareCli.Packed
import QedShareCli.FastDecode
import QedShareCli.AsciiDecode
import QedShareCli.Utf8Decode
import QedShareCli.FastUntag
import QedShareCli.FastCombine
import QedShareCli.FastInfo

/-!
# QedShareCli

The IO shell of `qedshare`: argument parsing, files, stdin/stdout and OS randomness.
Only this library may perform `IO` (see [README: Design](https://github.com/KhaledSaeed18/qedshare#design)).
-/
