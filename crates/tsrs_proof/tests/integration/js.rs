use tsrs_proof::js::emit_js;
use tsrs_proof::lower::lower_source;

const BASIC: &str = include_str!("../fixtures/basic.ts");
const TRUSTED: &str = include_str!("../fixtures/trusted.ts");
const BAD: &str = include_str!("../fixtures/bad.ts");
const FOROF: &str = include_str!("../fixtures/forof.ts");
const ASYNC: &str = include_str!("../fixtures/async.ts");

#[test]
fn emit_basic_javascript() {
    let program = lower_source("basic.ts", BASIC).expect("basic fixture should lower");
    let javascript = emit_js(&program).expect("basic fixture should emit");
    assert!(javascript.contains("function __div(a, b)"));
    assert!(javascript.contains("function abs(x)"));
    assert!(javascript.contains("precondition failed in abs"));
    assert!(javascript.contains("postcondition failed in abs"));
    assert!(javascript.contains("function sum(n)"));
    assert!(javascript.contains("loop invariant failed at entry in sum"));
    assert!(javascript.contains("loop invariant failed after iteration in sum"));
    assert!(javascript.contains("loop measure did not decrease in sum"));
    assert!(javascript.contains("function divide(a, d)"));
    assert!(javascript.contains("__div(a, d)"));
    assert!(javascript.contains("function sign(x)"));
    assert!(javascript.contains("function choose(flag, x, y)"));
    assert!(javascript.contains("function rawDivide(a, d)"));
    assert!(javascript.contains("__div(a, d)"));
    assert!(javascript.contains("function forSum(n)"));
    assert!(javascript.contains("loop invariant failed at entry in forSum"));
    assert!(javascript.contains("loop measure did not decrease in forSum"));
    assert!(javascript.contains("function doSum(n)"));
    assert!(javascript.contains("loop invariant failed at entry in doSum"));
    assert!(javascript.contains("loop measure did not decrease in doSum"));
    assert!(javascript.contains("function breakSum(n)"));
    assert!(javascript.contains("function continueSum(n)"));
    assert!(javascript.contains("function forBreakSum(n)"));
    assert!(javascript.contains("function forContinueSum(n)"));
    assert!(javascript.contains("function doContinueSum(n)"));
    assert!(javascript.contains("break;"));
    assert!(javascript.contains("continue;"));
    assert!(javascript.contains("function switchAbs(x)"));
    assert!(javascript.contains("function switchBreak(x)"));
    assert!(javascript.contains("function switchFallthrough(x)"));
    assert!(javascript.contains("function switchFallthroughGeneral(x)"));
    assert!(javascript.contains("function switchDefaultMiddle(x)"));
    assert!(javascript.contains("function throwOnNegative(x)"));
    assert!(javascript.contains("function throwValue(x)"));
    assert!(javascript.contains("function throwUnchecked(x)"));
    assert!(javascript.contains("function tryCatchNumber(x)"));
    assert!(javascript.contains("function tryCatchReachable(x)"));
    assert!(javascript.contains("function tryCatchNoParam(x)"));
    assert!(javascript.contains("function tryCatchBoolean(flag)"));
    assert!(javascript.contains("function tryCatchError(x)"));
    assert!(javascript.contains("function tryCatchParam(x)"));
    assert!(javascript.contains("function tryCatchBooleanParam(flag)"));
    assert!(javascript.contains("function tryFinally(x)"));
    assert!(javascript.contains("function tryCatchFinally(x)"));
    assert!(javascript.contains("function tryFinallyThrow(x)"));
    assert!(javascript.contains("function tryFinallyAssert(x)"));
    assert!(javascript.contains("function tryFinallyBreak(x)"));
    assert!(javascript.contains("function tryFinallyContinue(x)"));
    assert!(javascript.contains("function tryFinallyReturn(x)"));
    assert!(javascript.contains("function tryCatchFinallyReturn(x)"));
    assert!(javascript.contains("function finallyReturnOverride(x)"));
    assert!(javascript.contains("function finallyThrowOverride(x)"));
    assert!(javascript.contains("function finallyBreakOverride(x)"));
    assert!(javascript.contains("function finallyContinueOverride(x)"));
    assert!(javascript.contains("function finallyNestedTry(x)"));
    assert!(javascript.contains("function mathAbs(x)"));
    assert!(javascript.contains("function mathMin(a, b)"));
    assert!(javascript.contains("function mathMax(a, b)"));
    assert!(javascript.contains("function mathAbsCall(x)"));
    assert!(javascript.contains("function mathMinCall(a, b)"));
    assert!(javascript.contains("function mathMaxCall(a, b)"));
    assert!(javascript.contains("function mathFloor(x)"));
    assert!(javascript.contains("function mathCeil(x)"));
    assert!(javascript.contains("function mathRound(x)"));
    assert!(javascript.contains("function mathSign(x)"));
    assert!(javascript.contains("function mathSignPositive(x)"));
    assert!(javascript.contains("function mathTrunc(x)"));
    assert!(javascript.contains("function mathTruncNegative(x)"));
    assert!(javascript.contains("function mathSqrt(x)"));
    assert!(javascript.contains("function mathCbrt(x)"));
    assert!(javascript.contains("function mathExp(x)"));
    assert!(javascript.contains("function mathSin(x)"));
    assert!(javascript.contains("function mathCos(x)"));
    assert!(javascript.contains("function mathLog(x)"));
    assert!(javascript.contains("function mathLog2(x)"));
    assert!(javascript.contains("function mathLog10(x)"));
    assert!(javascript.contains("function mathLog1p(x)"));
    assert!(javascript.contains("function arraySum()"));
    assert!(javascript.contains("function arrayLength()"));
    assert!(javascript.contains("function arrayAssign()"));
    assert!(javascript.contains("function arrayInfer()"));
    assert!(javascript.contains("function arrayEmpty()"));
    assert!(javascript.contains("function arrayVariableElement()"));
    assert!(javascript.contains("function arrayCallElement()"));
    assert!(javascript.contains("function arrayAssignVariable()"));
    assert!(javascript.contains("function arrayLoopRead()"));
    assert!(javascript.contains("function mathAtan(x)"));
    assert!(javascript.contains("function mathAsin(x)"));
    assert!(javascript.contains("function mathAcos(x)"));
    assert!(javascript.contains("function mathAtan2(y, x)"));
    assert!(javascript.contains("function mathHypot(x, y)"));
    assert!(javascript.contains("function mathHypotNegative(x, y)"));
    assert!(javascript.contains("function mathPi()"));
    assert!(javascript.contains("function mathE()"));
    assert!(javascript.contains("function mathPiExpr()"));
    assert!(javascript.contains("function mathPiCall()"));
    assert!(javascript.contains("function mathSqrt2()"));
    assert!(javascript.contains("function mathSqrt1_2()"));
    assert!(javascript.contains("function mathLn2()"));
    assert!(javascript.contains("function mathLn10()"));
    assert!(javascript.contains("function mathLog2E()"));
    assert!(javascript.contains("function mathLog10E()"));
    assert!(javascript.contains("function forOfSum()"));
    assert!(javascript.contains("function forOfBreak()"));
    assert!(javascript.contains("function forOfContinue()"));
    assert!(javascript.contains("function forOfEmpty()"));
    assert!(javascript.contains("function forOfVariableElement()"));
    assert!(javascript.contains("function forOfCallElement()"));
    assert!(javascript.contains("function forOfReturn()"));
    assert!(javascript.contains("function forOfNested()"));
    assert!(javascript.contains("function stringLength()"));
    assert!(javascript.contains("function stringEq()"));
    assert!(javascript.contains("function stringNe()"));
    assert!(javascript.contains("function stringAssign()"));
    assert!(javascript.contains("function stringEmpty()"));
    assert!(javascript.contains("function stringUnicode()"));
    assert!(javascript.contains("function stringConditional(flag)"));
    assert!(javascript.contains("function stringCompareLiteral()"));
    assert!(javascript.contains("function stringCompareNot()"));
    assert!(javascript.contains("function stringAssignVariable()"));
    assert!(javascript.contains("function stringConditionalAssign(flag)"));
    assert!(javascript.contains("function stringLoopRead()"));
    assert!(javascript.contains("function stringConcat()"));
    assert!(javascript.contains("function stringConcatVariable()"));
    assert!(javascript.contains("function stringConcatLiteralLeft()"));
    assert!(javascript.contains("function stringConcatConditional(flag)"));
    assert!(javascript.contains("function stringConcatEmpty()"));
    assert!(javascript.contains("function stringConcatAssign()"));
    assert!(javascript.contains("function stringConcatCompare()"));
    assert!(javascript.contains("function stringConcatNested()"));
    assert!(javascript.contains("function stringConcatVariableLeft()"));
    assert!(javascript.contains("function stringConcatConditionalAssign(flag)"));
    assert!(javascript.contains("function stringConcatLoopRead()"));
    assert!(javascript.contains("function stringIndex()"));
    assert!(javascript.contains("function stringIndexCompare()"));
    assert!(javascript.contains("function stringIndexAssign()"));
    assert!(javascript.contains("function stringIndexConcat()"));
    assert!(javascript.contains("function stringIndexConditional(flag)"));
    assert!(javascript.contains("function stringIndexLoopRead()"));
    assert!(javascript.contains("function stringIndexInfer()"));
    assert!(javascript.contains("function stringMethodCharAt()"));
    assert!(javascript.contains("function stringMethodCharAtOutOfBounds()"));
    assert!(javascript.contains("function stringMethodStartsWith()"));
    assert!(javascript.contains("function stringMethodEndsWith()"));
    assert!(javascript.contains("function stringMethodIncludes()"));
    assert!(javascript.contains("function stringMethodIndexOf()"));
    assert!(javascript.contains("function stringMethodIndexOfMissing()"));
    assert!(javascript.contains("function stringMethodLastIndexOf()"));
    assert!(javascript.contains("function stringMethodToUpperCase()"));
    assert!(javascript.contains("function stringMethodToLowerCase()"));
    assert!(javascript.contains("function stringMethodTrim()"));
    assert!(javascript.contains("function stringMethodTrimStart()"));
    assert!(javascript.contains("function stringMethodTrimEnd()"));
    assert!(javascript.contains("function stringMethodSubstring()"));
    assert!(javascript.contains("function stringMethodSubstringSwap()"));
    assert!(javascript.contains("function stringMethodSlice()"));
    assert!(javascript.contains("function stringMethodSliceNegative()"));
    assert!(javascript.contains("function stringMethodRepeat()"));
    assert!(javascript.contains("function stringMethodConcat()"));
    assert!(javascript.contains("function stringMethodReplace()"));
    assert!(javascript.contains("function stringMethodReplaceAll()"));
    assert!(javascript.contains("function stringMethodPadStart()"));
    assert!(javascript.contains("function stringMethodPadEnd()"));
    assert!(javascript.contains("function stringMethodCharCodeAt()"));
    assert!(javascript.contains("function stringMethodLocaleCompare()"));
    assert!(javascript.contains("function stringMethodToString()"));
    assert!(javascript.contains("function stringMethodValueOf()"));
    assert!(javascript.contains("function stringMethodConditional()"));
    assert!(javascript.contains("function stringMethodNumericCompare()"));
    assert!(javascript.contains("function stringMethodLoopRead()"));
    assert!(javascript.contains("function stringMethodResultEquality()"));
    assert!(javascript.contains("function stringMethodResultConcat()"));
    assert!(javascript.contains("function stringMethodResultUpperCaseEquality()"));
    assert!(javascript.contains("function stringMethodResultSubstringEquality()"));
    assert!(javascript.contains("function stringMethodResultTrimEquality()"));
    assert!(javascript.contains("function stringMethodResultConcatChain()"));
    assert!(javascript.contains("function stringMethodResultCompare()"));
    assert!(javascript.contains("function stringMethodResultNotEqual()"));
    assert!(javascript.contains("function stringMethodResultConditional(flag)"));
    assert!(javascript.contains("function stringMethodResultLoopRead()"));
    assert!(javascript.contains("function stringMethodLengthCharAt()"));
    assert!(javascript.contains("function stringMethodLengthUpperCase()"));
    assert!(javascript.contains("function stringMethodLengthSubstring()"));
    assert!(javascript.contains("function stringMethodLengthTrim()"));
    assert!(javascript.contains("function stringMethodLengthRepeat()"));
    assert!(javascript.contains("function stringMethodLengthConcat()"));
    assert!(javascript.contains("function stringMethodLengthReplace()"));
    assert!(javascript.contains("function stringMethodLengthPadStart()"));
    assert!(javascript.contains("function stringMethodLengthToString()"));
    assert!(javascript.contains("function stringMethodLengthValueOf()"));
    assert!(javascript.contains("function stringMethodLengthSliceNegative()"));
    assert!(javascript.contains("function stringMethodLengthConcatChain()"));
    assert!(javascript.contains("function stringIndexLength()"));
    assert!(javascript.contains("function stringMethodLengthCompare()"));
    assert!(javascript.contains("function stringMethodLengthArithmetic()"));
    assert!(javascript.contains("function stringMethodLengthLoopRead()"));
    assert!(javascript.contains("function stringLiteralLength()"));
    assert!(javascript.contains("function stringConcatLength()"));
    assert!(javascript.contains("function throwNewErrorVariable()"));
    assert!(javascript.contains("function throwNewErrorConcat()"));
    assert!(javascript.contains("function throwNewErrorMethod()"));
    assert!(javascript.contains("function throwNewErrorIndex()"));
    assert!(javascript.contains("function throwNewErrorEmpty()"));
    assert!(javascript.contains("function throwNewErrorLiteral()"));
    assert!(javascript.contains("function throwNewErrorConcatMethod()"));
    assert!(javascript.contains("function throwNewErrorSubstring()"));
    assert!(javascript.contains("function throwNewErrorTrim()"));
    assert!(javascript.contains("function throwNewErrorRepeat()"));
    assert!(javascript.contains("function nestedStringMethodCharAtUpper()"));
    assert!(javascript.contains("function nestedStringMethodUpperCharAt()"));
    assert!(javascript.contains("function nestedStringMethodTrimLower()"));
    assert!(javascript.contains("function nestedStringMethodIndexUpper()"));
    assert!(javascript.contains("function nestedStringMethodSubstringUpper()"));
    assert!(javascript.contains("function nestedStringMethodLength()"));
    assert!(javascript.contains("function nestedStringMethodEquality()"));
    assert!(javascript.contains("function nestedStringMethodConcat()"));
    assert!(javascript.contains("function nestedStringMethodChain()"));
    assert!(javascript.contains("function nestedStringMethodChainEquality()"));
    assert!(javascript.contains("function nestedStringMethodChainConcat()"));
    assert!(javascript.contains("function nestedStringMethodChainLength()"));
    assert!(javascript.contains("function nestedStringMethodConditional(flag)"));
    assert!(javascript.contains("function nestedStringMethodLoopRead()"));
    assert!(javascript.contains("function nestedStringMethodLiteralLength()"));
    assert!(javascript.contains("function nestedStringMethodLiteralEquality()"));
    assert!(javascript.contains("function nestedStringMethodStartsWith()"));
    assert!(javascript.contains("function nestedStringMethodEndsWith()"));
    assert!(javascript.contains("function nestedStringMethodIncludes()"));
    assert!(javascript.contains("function nestedStringMethodIndexOf()"));
    assert!(javascript.contains("function nestedStringMethodLastIndexOf()"));
    assert!(javascript.contains("function nestedStringMethodCharCodeAt()"));
    assert!(javascript.contains("function nestedStringMethodLocaleCompare()"));
    assert!(javascript.contains("function nestedStringMethodBooleanConditional()"));
    assert!(javascript.contains("function nestedStringMethodNumberCompare()"));
    assert!(javascript.contains("function nestedStringMethodNumberArithmetic()"));
    assert!(javascript.contains("function nestedStringMethodBooleanNot()"));
    assert!(javascript.contains("function nestedStringMethodBooleanConditionalExpr(flag)"));
    assert!(javascript.contains("function nestedStringMethodNumberConditionalExpr(flag)"));
    assert!(javascript.contains("function nestedStringMethodBooleanLoopRead()"));
    assert!(javascript.contains("function nestedStringMethodNumberLoopRead()"));
    assert!(javascript.contains("function nestedStringMethodBooleanLiteral()"));
    assert!(javascript.contains("function nestedStringMethodNumberLiteral()"));
    assert!(javascript.contains("function switchString()"));
    assert!(javascript.contains("function switchStringDefault()"));
    assert!(javascript.contains("function switchStringFallthrough()"));
    assert!(javascript.contains("function switchStringBreak()"));
    assert!(javascript.contains("function switchStringBreakAssign()"));
    assert!(javascript.contains("function switchStringDefaultMiddle()"));
    assert!(javascript.contains("function switchStringDefaultMiddleMatch()"));
    assert!(javascript.contains("function switchStringMethod()"));
    assert!(javascript.contains("function switchStringMethodUpper()"));
    assert!(javascript.contains("function switchStringIndex()"));
    assert!(javascript.contains("function switchStringConcat()"));
    assert!(javascript.contains("function switchStringLiteral()"));
    assert!(javascript.contains("function switchStringFallthroughDefault()"));
    assert!(javascript.contains("function switchStringDefaultFallthrough()"));
    assert!(javascript.contains("function switchStringLoopRead()"));
    assert!(javascript.contains("function switchStringCaseConcat()"));
    assert!(javascript.contains("function switchStringCaseMethod()"));
    assert!(javascript.contains("function switchStringCaseMethodDirect()"));
    assert!(javascript.contains("function switchStringCaseNestedMethod()"));
    assert!(javascript.contains("function switchStringCaseConcatChain()"));
    assert!(javascript.contains("function switchStringCaseMethodConcat()"));
    assert!(javascript.contains("function switchStringCaseLoopRead()"));
    assert!(javascript.contains("function switchStringCaseVariable()"));
    assert!(javascript.contains("function switchStringCaseIndex()"));
    assert!(javascript.contains("function switchStringCaseIndexLiteral()"));
    assert!(javascript.contains("function switchStringCaseVariableDifferent()"));
    assert!(javascript.contains("function switchStringCaseVariableLoopRead()"));
    assert!(javascript.contains("function switchStringCaseIndexLoopRead()"));
    assert!(javascript.contains("function switchStringCaseTypedVariable()"));
    assert!(javascript.contains("function switchStringCaseTypedIndex()"));
    assert!(javascript.contains("function switchStringCaseNumberVariable()"));
    assert!(javascript.contains("function switchStringCaseArrayIndex()"));
    assert!(javascript.contains("function switchStringCaseArrayIndexMatch()"));
    assert!(javascript.contains("function stringVariableEquality()"));
    assert!(javascript.contains("function stringVariableNotEqual()"));
    assert!(javascript.contains("function stringVariableConcat()"));
    assert!(javascript.contains("function stringVariableConcatCompare()"));
    assert!(javascript.contains("function stringVariableConcatChain()"));
    assert!(javascript.contains("function stringVariableConcatMethod()"));
    assert!(javascript.contains("function stringVariableEqualityMethod()"));
    assert!(javascript.contains("function stringVariableEqualityIndex()"));
    assert!(javascript.contains("function stringVariableConcatIndex()"));
    assert!(javascript.contains("function stringVariableConcatIndexChar()"));
    assert!(javascript.contains("function stringVariableEqualityChar()"));
    assert!(javascript.contains("function stringVariableEqualityMethodResult()"));
    assert!(javascript.contains("function stringVariableConcatMethodResult()"));
    assert!(javascript.contains("function stringVariableEqualityConditional(flag)"));
    assert!(javascript.contains("function stringVariableConcatConditional(flag)"));
    assert!(javascript.contains("function stringVariableEqualityLoopRead()"));
    assert!(javascript.contains("function stringVariableConcatLoopRead()"));
    assert!(javascript.contains("function booleanVariableEquality()"));
    assert!(javascript.contains("function booleanVariableNotEqual()"));
    assert!(javascript.contains("function booleanVariableEqualityMethod()"));
    assert!(javascript.contains("function booleanVariableEqualityConditional(flag)"));
    assert!(javascript.contains("function booleanVariableEqualityLoopRead()"));
    assert!(javascript.contains("function stringMethodSubstr()"));
    assert!(javascript.contains("function stringMethodSubstrNegative()"));
    assert!(javascript.contains("function stringMethodSubstrZero()"));
    assert!(javascript.contains("function stringMethodSubstrOutOfBounds()"));
    assert!(javascript.contains("function stringMethodSubstrNegativeOutOfBounds()"));
    assert!(javascript.contains("function stringMethodSubstrLongLength()"));
    assert!(javascript.contains("function stringMethodCodePointAt()"));
    assert!(javascript.contains("function stringMethodNormalize()"));
    assert!(javascript.contains("function stringMethodTrimLeft()"));
    assert!(javascript.contains("function stringMethodTrimRight()"));
    assert!(javascript.contains("function stringMethodSubstrConcat()"));
    assert!(javascript.contains("function stringMethodCodePointAtCompare()"));
    assert!(javascript.contains("function stringMethodNormalizeEquality()"));
    assert!(javascript.contains("function stringMethodTrimLeftEquality()"));
    assert!(javascript.contains("function stringMethodTrimRightEquality()"));
    assert!(javascript.contains("function stringMethodSubstrLoopRead()"));
    assert!(javascript.contains("function stringMethodCodePointAtLoopRead()"));
    assert!(javascript.contains("function stringMethodNormalizeLoopRead()"));
    assert!(javascript.contains("function stringMethodTrimLeftLoopRead()"));
    assert!(javascript.contains("function stringMethodTrimRightLoopRead()"));
    assert!(javascript.contains("s.substr(1, 2)"));
    assert!(javascript.contains("s.substr((-2))"));
    assert!(javascript.contains("s.substr(1, 0)"));
    assert!(javascript.contains("s.substr(5, 2)"));
    assert!(javascript.contains("s.substr((-5), 2)"));
    assert!(javascript.contains("s.substr(1, 100)"));
    assert!(javascript.contains("s.codePointAt(0)"));
    assert!(javascript.contains("s.normalize()"));
    assert!(javascript.contains("s.trimLeft()"));
    assert!(javascript.contains("s.trimRight()"));
    assert!(javascript.contains("(s.substr(1, 2) + \"!\")"));
    assert!(javascript.contains("s.codePointAt(0) === 97"));
    assert!(javascript.contains("s.normalize() === \"abc\""));
    assert!(javascript.contains("s.trimLeft() === \"abc \""));
    assert!(javascript.contains("s.trimRight() === \" abc\""));
    assert!(javascript.contains("function stringMethodStartsWithPosition()"));
    assert!(javascript.contains("function stringMethodStartsWithPositionFalse()"));
    assert!(javascript.contains("function stringMethodStartsWithPositionOutOfBounds()"));
    assert!(javascript.contains("function stringMethodStartsWithNegativePosition()"));
    assert!(javascript.contains("function stringMethodEndsWithPosition()"));
    assert!(javascript.contains("function stringMethodEndsWithPositionFalse()"));
    assert!(javascript.contains("function stringMethodEndsWithNegativePosition()"));
    assert!(javascript.contains("function stringMethodIncludesPosition()"));
    assert!(javascript.contains("function stringMethodIncludesPositionFalse()"));
    assert!(javascript.contains("function stringMethodIncludesPositionOutOfBounds()"));
    assert!(javascript.contains("function stringMethodIndexOfPosition()"));
    assert!(javascript.contains("function stringMethodIndexOfPositionMissing()"));
    assert!(javascript.contains("function stringMethodIndexOfEmptyPosition()"));
    assert!(javascript.contains("function stringMethodIndexOfNegativePosition()"));
    assert!(javascript.contains("function stringMethodIndexOfEmptyNegativePosition()"));
    assert!(javascript.contains("function stringMethodLastIndexOfPosition()"));
    assert!(javascript.contains("function stringMethodLastIndexOfPositionZero()"));
    assert!(javascript.contains("function stringMethodLastIndexOfPositionMissing()"));
    assert!(javascript.contains("function stringMethodLastIndexOfEmptyPosition()"));
    assert!(javascript.contains("function stringMethodLastIndexOfNegativePosition()"));
    assert!(javascript.contains("function stringMethodLastIndexOfEmptyNegativePosition()"));
    assert!(javascript.contains("function stringMethodStartsWithPositionLoopRead()"));
    assert!(javascript.contains("function stringMethodIndexOfPositionLoopRead()"));
    assert!(javascript.contains("function stringMethodLastIndexOfPositionLoopRead()"));
    assert!(javascript.contains("function stringMethodEndsWithPositionLoopRead()"));
    assert!(javascript.contains("function stringMethodIncludesPositionLoopRead()"));
    assert!(javascript.contains("function stringMethodStartsWithPositionOutOfBoundsNonEmpty()"));
    assert!(javascript.contains("function stringMethodIncludesPositionOutOfBoundsNonEmpty()"));
    assert!(javascript.contains("function stringMethodAt()"));
    assert!(javascript.contains("function stringMethodAtNegative()"));
    assert!(javascript.contains("function stringMethodAtNegativeStart()"));
    assert!(javascript.contains("function stringMethodAtLength()"));
    assert!(javascript.contains("function stringMethodAtConcat()"));
    assert!(javascript.contains("function stringMethodAtEquality()"));
    assert!(javascript.contains("function stringMethodAtLoopRead()"));
    assert!(javascript.contains("function stringMethodAtLengthLoopRead()"));
    assert!(javascript.contains("function stringMethodConcatZero()"));
    assert!(javascript.contains("function stringMethodConcatMultiple()"));
    assert!(javascript.contains("function stringMethodConcatVariable()"));
    assert!(javascript.contains("function stringMethodConcatMixed()"));
    assert!(javascript.contains("function stringMethodConcatLoopRead()"));
    assert!(javascript.contains("function stringMethodReplaceDollarSearch()"));
    assert!(javascript.contains("function stringMethodReplaceAllDollarSearch()"));
    assert!(javascript.contains("function stringMethodNormalizeNfc()"));
    assert!(javascript.contains("function stringMethodNormalizeNfd()"));
    assert!(javascript.contains("function stringMethodNormalizeNfkc()"));
    assert!(javascript.contains("function stringMethodNormalizeNfkd()"));
    assert!(javascript.contains("function stringMethodNormalizeFormVariable()"));
    assert!(javascript.contains("function stringMethodNormalizeFormLoopRead()"));
    assert!(javascript.contains("function stringMethodNormalizeFormEquality()"));
    assert!(javascript.contains("function stringMethodNormalizeFormConcat()"));
    assert!(javascript.contains("function stringMethodReplaceAmpersand()"));
    assert!(javascript.contains("function stringMethodReplaceDollarDollar()"));
    assert!(javascript.contains("function stringMethodReplacePrefix()"));
    assert!(javascript.contains("function stringMethodReplaceSuffix()"));
    assert!(javascript.contains("function stringMethodReplaceDigitLiteral()"));
    assert!(javascript.contains("function stringMethodReplaceAngleLiteral()"));
    assert!(javascript.contains("function stringMethodReplaceAllAmpersand()"));
    assert!(javascript.contains("function stringMethodReplaceAllDollarDollar()"));
    assert!(javascript.contains("function stringMethodReplaceAllPrefix()"));
    assert!(javascript.contains("function stringMethodReplaceAllSuffix()"));
    assert!(javascript.contains("function stringMethodReplaceAllDigitLiteral()"));
    assert!(javascript.contains("function stringMethodReplaceAllAngleLiteral()"));
    assert!(javascript.contains("function stringMethodReplaceEmptyAmpersand()"));
    assert!(javascript.contains("function stringMethodReplaceEmptyPrefix()"));
    assert!(javascript.contains("function stringMethodReplaceEmptySuffix()"));
    assert!(javascript.contains("function stringMethodReplaceEmptyDollarDollar()"));
    assert!(javascript.contains("function stringMethodReplaceAllEmptyAmpersand()"));
    assert!(javascript.contains("function stringMethodReplaceAllEmptyPrefix()"));
    assert!(javascript.contains("function stringMethodReplaceAllEmptySuffix()"));
    assert!(javascript.contains("function stringMethodReplaceAllEmptyDollarDollar()"));
    assert!(javascript.contains("function stringMethodReplacePatternVariable()"));
    assert!(javascript.contains("function stringMethodReplaceAllPatternVariable()"));
    assert!(javascript.contains("function stringMethodReplacePatternConcat()"));
    assert!(javascript.contains("function stringMethodReplaceAllPatternConcat()"));
    assert!(javascript.contains("function stringMethodReplacePatternLoopRead()"));
    assert!(javascript.contains("function stringMethodReplaceAllPatternLoopRead()"));
    assert!(javascript.contains("function stringArrayLiteral()"));
    assert!(javascript.contains("function stringArrayLiteralLength()"));
    assert!(javascript.contains("function stringArrayLiteralIndex()"));
    assert!(javascript.contains("function stringArrayLiteralConcat()"));
    assert!(javascript.contains("function stringArrayLiteralEquality()"));
    assert!(javascript.contains("function stringArrayLiteralMethod()"));
    assert!(javascript.contains("function stringArrayLiteralMethodNumber()"));
    assert!(javascript.contains("function stringArrayLiteralMethodString()"));
    assert!(javascript.contains("function stringArrayLiteralLoopRead()"));
    assert!(javascript.contains("function stringArrayLiteralIndexLoopRead()"));
    assert!(javascript.contains("function stringSplitLiteral()"));
    assert!(javascript.contains("function stringSplitLiteralIndex()"));
    assert!(javascript.contains("function stringSplitLiteralSecond()"));
    assert!(javascript.contains("function stringSplitEmptySeparator()"));
    assert!(javascript.contains("function stringSplitEmptySeparatorIndex()"));
    assert!(javascript.contains("function stringSplitLimit()"));
    assert!(javascript.contains("function stringSplitLimitZero()"));
    assert!(javascript.contains("function stringSplitNoSeparator()"));
    assert!(javascript.contains("function stringSplitNoSeparatorIndex()"));
    assert!(javascript.contains("function stringSplitVariableSeparator()"));
    assert!(javascript.contains("function stringSplitInferredType()"));
    assert!(javascript.contains("function stringSplitInferredIndex()"));
    assert!(javascript.contains("function stringSplitConcat()"));
    assert!(javascript.contains("function stringSplitEquality()"));
    assert!(javascript.contains("function stringSplitMethod()"));
    assert!(javascript.contains("function stringSplitMethodNumber()"));
    assert!(javascript.contains("function stringSplitMethodString()"));
    assert!(javascript.contains("function stringSplitLoopRead()"));
    assert!(javascript.contains("function stringSplitIndexLoopRead()"));
    assert!(javascript.contains("function stringSplitSwitch()"));
    assert!(javascript.contains("function stringSplitSwitchVariable()"));
    assert!(javascript.contains("function stringSplitSwitchIndex()"));
    assert!(javascript.contains("function stringArrayAssignment()"));
    assert!(javascript.contains("function stringArrayAssignmentIndex()"));
    assert!(javascript.contains("function stringArrayAssignmentLoopRead()"));
    assert!(javascript.contains("function stringArrayAssignmentConditional(flag)"));
    assert!(javascript.contains("function stringArrayAssignmentConditionalExpression(flag)"));
    assert!(javascript.contains("function stringArrayAssignmentSplit()"));
    assert!(javascript.contains("function stringArrayAssignmentSplitIndex()"));
    assert!(javascript.contains("function stringArrayAssignmentSplitLoopRead()"));
    assert!(javascript.contains("function stringArrayAssignmentSplitConditional(flag)"));
    assert!(javascript.contains("function stringArrayAssignmentSplitConditionalExpression(flag)"));
    assert!(javascript.contains("function stringArrayElementAssignment()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSecond()"));
    assert!(javascript.contains("function stringArrayElementAssignmentLength()"));
    assert!(javascript.contains("function stringArrayElementAssignmentConcat()"));
    assert!(javascript.contains("function stringArrayElementAssignmentMethod()"));
    assert!(javascript.contains("function stringArrayElementAssignmentVariable()"));
    assert!(javascript.contains("function stringArrayElementAssignmentConcatValue()"));
    assert!(javascript.contains("function stringArrayElementAssignmentMethodValue()"));
    assert!(javascript.contains("function stringArrayElementAssignmentIndexValue()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitValue()"));
    assert!(javascript.contains("function stringArrayElementAssignmentLoopRead()"));
    assert!(javascript.contains("function stringArrayElementAssignmentConditional(flag)"));
    assert!(javascript.contains("function stringArrayElementAssignmentSwitch()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplit()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitIndex()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitSecond()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitLoopRead()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitConditional(flag)"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitSwitch()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitConcat()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitMethod()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitVariable()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitConcatValue()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitMethodValue()"));
    assert!(javascript.contains("function stringArrayElementAssignmentSplitIndexValue()"));
    assert!(javascript.contains("function forOfStringLiteral()"));
    assert!(javascript.contains("function forOfStringLiteralLength()"));
    assert!(javascript.contains("function forOfStringLiteralMethod()"));
    assert!(javascript.contains("function forOfStringLiteralMethodNumber()"));
    assert!(javascript.contains("function forOfStringLiteralMethodString()"));
    assert!(javascript.contains("function forOfStringLiteralConcat()"));
    assert!(javascript.contains("function forOfStringLiteralIndex()"));
    assert!(javascript.contains("function forOfStringLiteralBreak()"));
    assert!(javascript.contains("function forOfStringLiteralContinue()"));
    assert!(javascript.contains("function forOfStringLiteralSwitch()"));
    assert!(javascript.contains("function forOfStringLiteralVariable()"));
    assert!(javascript.contains("function forOfStringLiteralConcatElement()"));
    assert!(javascript.contains("function forOfStringLiteralMethodElement()"));
    assert!(javascript.contains("function forOfStringLiteralIndexElement()"));
    assert!(javascript.contains("function forOfStringLiteralAnnotated()"));
    assert!(javascript.contains("function forOfStringLiteralLoopRead()"));
    assert!(javascript.contains("function forOfStringLiteralNested()"));
    assert!(javascript.contains("function forOfStringLiteralNestedBreak()"));
    assert!(javascript.contains("function forOfStringLiteralNestedBreakInner()"));
    assert!(javascript.contains("function stringSplitNestedLiteral()"));
    assert!(javascript.contains("function stringSplitNestedLiteralIndex()"));
    assert!(javascript.contains("function stringSplitNestedLiteralSecond()"));
    assert!(javascript.contains("function stringSplitNestedLiteralLimit()"));
    assert!(javascript.contains("function stringSplitNestedLiteralEmptySeparator()"));
    assert!(javascript.contains("function stringSplitNestedLiteralNoSeparator()"));
    assert!(javascript.contains("function stringSplitNestedLiteralNoSeparatorIndex()"));
    assert!(javascript.contains("function stringSplitNestedLiteralLimitZero()"));
    assert!(javascript.contains("function stringSplitNestedLiteralEmptyString()"));
    assert!(javascript.contains("function stringSplitNestedLiteralEmptyStringEmptySeparator()"));
    assert!(javascript.contains("function stringSplitNestedLiteralTrailing()"));
    assert!(javascript.contains("function stringSplitNestedLiteralNoMatch()"));
    assert!(javascript.contains("function stringSplitNestedLiteralVariableSeparator()"));
    assert!(javascript.contains("function stringSplitNestedLiteralVariableSeparatorIndex()"));
    assert!(javascript.contains("function stringSplitNestedLiteralInferred()"));
    assert!(javascript.contains("function stringSplitNestedLiteralInferredIndex()"));
    assert!(javascript.contains("function stringSplitNestedLiteralConcat()"));
    assert!(javascript.contains("function stringSplitNestedLiteralEquality()"));
    assert!(javascript.contains("function stringSplitNestedLiteralMethod()"));
    assert!(javascript.contains("function stringSplitNestedLiteralMethodNumber()"));
    assert!(javascript.contains("function stringSplitNestedLiteralMethodString()"));
    assert!(javascript.contains("function stringSplitNestedLiteralLoopRead()"));
    assert!(javascript.contains("function stringSplitNestedLiteralIndexLoopRead()"));
    assert!(javascript.contains("function stringSplitNestedLiteralSwitch()"));
    assert!(javascript.contains("function stringSplitNestedLiteralSwitchVariable()"));
    assert!(javascript.contains("function stringSplitNestedLiteralSwitchIndex()"));
    assert!(javascript.contains("function stringSplitNestedLiteralAssignment()"));
    assert!(javascript.contains("function stringSplitNestedLiteralAssignmentIndex()"));
    assert!(javascript.contains("function stringSplitNestedLiteralElementAssignment()"));
    assert!(javascript.contains("function stringSplitNestedLiteralElementAssignmentSecond()"));
    assert!(javascript.contains("function stringSplitNestedLiteralElementAssignmentLoopRead()"));
    assert!(javascript.contains("function stringSplitNestedLiteralElementAssignmentSwitch()"));
    assert!(javascript.contains("function stringSplitNestedLiteralElementAssignmentConcat()"));
    assert!(javascript.contains("function stringSplitNestedLiteralElementAssignmentMethod()"));
    assert!(javascript.contains("function stringSplitResultIndex()"));
    assert!(javascript.contains("function stringSplitResultIndexSecond()"));
    assert!(javascript.contains("function stringSplitResultIndexLength()"));
    assert!(javascript.contains("function stringSplitResultIndexConcat()"));
    assert!(javascript.contains("function stringSplitResultIndexMethod()"));
    assert!(javascript.contains("function stringSplitResultIndexMethodNumber()"));
    assert!(javascript.contains("function stringSplitResultIndexMethodString()"));
    assert!(javascript.contains("function stringSplitResultIndexVariable()"));
    assert!(javascript.contains("function stringSplitResultIndexVariableSecond()"));
    assert!(javascript.contains("function stringSplitResultIndexVariableLength()"));
    assert!(javascript.contains("function stringSplitResultIndexVariableConcat()"));
    assert!(javascript.contains("function stringSplitResultIndexVariableMethod()"));
    assert!(javascript.contains("function stringSplitResultIndexVariableMethodNumber()"));
    assert!(javascript.contains("function stringSplitResultIndexVariableMethodString()"));
    assert!(javascript.contains("function stringSplitResultIndexParts()"));
    assert!(javascript.contains("function stringSplitResultIndexPartsSecond()"));
    assert!(javascript.contains("function stringSplitResultIndexPartsLength()"));
    assert!(javascript.contains("function stringSplitResultIndexPartsConcat()"));
    assert!(javascript.contains("function stringSplitResultIndexPartsMethod()"));
    assert!(javascript.contains("function stringSplitResultIndexPartsMethodNumber()"));
    assert!(javascript.contains("function stringSplitResultIndexPartsMethodString()"));
    assert!(javascript.contains("function stringSplitResultIndexUpper()"));
    assert!(javascript.contains("function stringSplitResultIndexUpperSecond()"));
    assert!(javascript.contains("function stringSplitResultIndexUpperLength()"));
    assert!(javascript.contains("function stringSplitResultIndexUpperConcat()"));
    assert!(javascript.contains("function stringSplitResultIndexUpperMethod()"));
    assert!(javascript.contains("function stringSplitResultIndexUpperMethodNumber()"));
    assert!(javascript.contains("function stringSplitResultIndexUpperMethodString()"));
    assert!(javascript.contains("function stringSplitResultIndexLoopRead()"));
    assert!(javascript.contains("function stringSplitResultIndexSwitch()"));
    assert!(javascript.contains("function stringSplitResultIndexSwitchVariable()"));
    assert!(javascript.contains("function stringSplitResultIndexSwitchIndex()"));
    assert!(javascript.contains("function stringSplitResultIndexAssignment()"));
    assert!(javascript.contains("function stringSplitResultIndexAssignmentVariable()"));
    assert!(javascript.contains("function stringSplitResultIndexAssignmentParts()"));
    assert!(javascript.contains("function stringSplitResultIndexAssignmentUpper()"));
    assert!(javascript.contains("s.startsWith(\"b\", 1)"));
    assert!(javascript.contains("s.startsWith(\"a\", 1)"));
    assert!(javascript.contains("s.startsWith(\"\", 4)"));
    assert!(javascript.contains("s.startsWith(\"a\", (-1))"));
    assert!(javascript.contains("s.endsWith(\"b\", 2)"));
    assert!(javascript.contains("s.endsWith(\"c\", 2)"));
    assert!(javascript.contains("s.endsWith(\"\", (-1))"));
    assert!(javascript.contains("s.includes(\"b\", 1)"));
    assert!(javascript.contains("s.includes(\"a\", 1)"));
    assert!(javascript.contains("s.includes(\"\", 4)"));
    assert!(javascript.contains("s.startsWith(\"a\", 4)"));
    assert!(javascript.contains("s.includes(\"a\", 4)"));
    assert!(javascript.contains("s.at(0)"));
    assert!(javascript.contains("s.at((-1))"));
    assert!(javascript.contains("s.at((-3))"));
    assert!(javascript.contains("s.at(1)"));
    assert!(javascript.contains("(s.at(0) + s.at((-1)))"));
    assert!(javascript.contains("s.at(0) === s.at((-3))"));
    assert!(javascript.contains("s.concat()"));
    assert!(javascript.contains("s.concat(\"d\", \"e\", \"f\")"));
    assert!(javascript.contains("s.concat(t)"));
    assert!(javascript.contains("s.concat(t, \"!\")"));
    assert!(javascript.contains("s.replace(\"$\", \"x\")"));
    assert!(javascript.contains("s.replaceAll(\"$\", \"x\")"));
    assert!(javascript.contains("s.normalize(\"NFC\")"));
    assert!(javascript.contains("s.normalize(\"NFD\")"));
    assert!(javascript.contains("s.normalize(\"NFKC\")"));
    assert!(javascript.contains("s.normalize(\"NFKD\")"));
    assert!(javascript.contains("s.normalize(f)"));
    assert!(javascript.contains("s.normalize(\"NFC\") === \"abc\""));
    assert!(javascript.contains("(s.normalize(\"NFC\") + \"!\")"));
    assert!(javascript.contains("s.replace(\"b\", \"$&\")"));
    assert!(javascript.contains("s.replace(\"b\", \"$$\")"));
    assert!(javascript.contains("s.replace(\"b\", \"$`\")"));
    assert!(javascript.contains("s.replace(\"b\", \"$'\")"));
    assert!(javascript.contains("s.replace(\"b\", \"$1\")"));
    assert!(javascript.contains("s.replace(\"b\", \"$<x>\")"));
    assert!(javascript.contains("s.replaceAll(\"b\", \"$&\")"));
    assert!(javascript.contains("s.replaceAll(\"b\", \"$$\")"));
    assert!(javascript.contains("s.replaceAll(\"b\", \"$`\")"));
    assert!(javascript.contains("s.replaceAll(\"b\", \"$'\")"));
    assert!(javascript.contains("s.replaceAll(\"b\", \"$1\")"));
    assert!(javascript.contains("s.replaceAll(\"b\", \"$<x>\")"));
    assert!(javascript.contains("s.replace(\"\", \"$&\")"));
    assert!(javascript.contains("s.replace(\"\", \"$`\")"));
    assert!(javascript.contains("s.replace(\"\", \"$'\")"));
    assert!(javascript.contains("s.replace(\"\", \"$$\")"));
    assert!(javascript.contains("s.replaceAll(\"\", \"$&\")"));
    assert!(javascript.contains("s.replaceAll(\"\", \"$`\")"));
    assert!(javascript.contains("s.replaceAll(\"\", \"$'\")"));
    assert!(javascript.contains("s.replaceAll(\"\", \"$$\")"));
    assert!(javascript.contains("s.replace(\"b\", r)"));
    assert!(javascript.contains("s.replaceAll(\"b\", r)"));
    assert!(javascript.contains("s.replace(\"b\", (\"$\" + \"&\"))"));
    assert!(javascript.contains("s.replaceAll(\"b\", (\"$\" + \"&\"))"));
    assert!(javascript.contains("[\"a\", \"b\"]"));
    assert!(javascript.contains("a.length"));
    assert!(javascript.contains("a[0]"));
    assert!(javascript.contains("a[1]"));
    assert!(javascript.contains("(a[0] + a[1])"));
    assert!(javascript.contains("a[0] === a[1]"));
    assert!(javascript.contains("a[0].startsWith(\"a\")"));
    assert!(javascript.contains("a[0].indexOf(\"b\")"));
    assert!(javascript.contains("a[0].toUpperCase()"));
    assert!(javascript.contains("s.split(\",\")"));
    assert!(javascript.contains("s.split(\"\")"));
    assert!(javascript.contains("s.split(\",\", 2)"));
    assert!(javascript.contains("s.split(\",\", 0)"));
    assert!(javascript.contains("s.split(\"z\")"));
    assert!(javascript.contains("s.split(sep)"));
    assert!(javascript.contains("parts.length"));
    assert!(javascript.contains("parts[0]"));
    assert!(javascript.contains("parts[1]"));
    assert!(javascript.contains("(parts[0] + parts[1])"));
    assert!(javascript.contains("parts[0] === parts[1]"));
    assert!(javascript.contains("parts[0].startsWith(\"a\")"));
    assert!(javascript.contains("parts[0].indexOf(\"b\")"));
    assert!(javascript.contains("parts[0].toUpperCase()"));
    assert!(javascript.contains("a = [\"b\", \"c\"]"));
    assert!(javascript.contains("a = [\"d\", \"e\"]"));
    assert!(javascript.contains("a = s.split(\",\")"));
    assert!(javascript.contains("a[0] = \"c\""));
    assert!(javascript.contains("a[1] = \"c\""));
    assert!(javascript.contains("a[0] = s"));
    assert!(javascript.contains("a[0] = (s + \"d\")"));
    assert!(javascript.contains("a[0] = s.toUpperCase()"));
    assert!(javascript.contains("a[0] = a[1]"));
    assert!(javascript.contains("a[0] = parts[1]"));
    assert!(javascript.contains("a[0] = t"));
    assert!(javascript.contains("a[0] = (t + \"d\")"));
    assert!(javascript.contains("a[0] = t.toUpperCase()"));
    assert!(javascript.contains("x.length"));
    assert!(javascript.contains("x.startsWith(\"a\")"));
    assert!(javascript.contains("x.indexOf(\"b\")"));
    assert!(javascript.contains("x.toUpperCase()"));
    assert!(javascript.contains("(x + \"!\")"));
    assert!(javascript.contains("x[0]"));
    assert!(javascript.contains("x === \"a\""));
    assert!(javascript.contains("x === y"));
    assert!(javascript.contains("\"a,b\".split(\",\")"));
    assert!(javascript.contains("\"a,b,c\".split(\",\", 2)"));
    assert!(javascript.contains("\"abc\".split(\"\")"));
    assert!(javascript.contains("\"abc\".split(\"z\")"));
    assert!(javascript.contains("\"a,b,c\".split(\",\", 0)"));
    assert!(javascript.contains("\"\".split(\",\")"));
    assert!(javascript.contains("\"\".split(\"\")"));
    assert!(javascript.contains("\"a,b,\".split(\",\")"));
    assert!(javascript.contains("\"abc\".split(\"x\")"));
    assert!(javascript.contains("\"a,b\".split(sep)"));
    assert!(javascript.contains("parts = \"a,b\".split(\",\")"));
    assert!(javascript.contains("parts[0] = \"c\""));
    assert!(javascript.contains("parts[1] = \"c\""));
    assert!(javascript.contains("\"a,b\".split(\",\")[0]"));
    assert!(javascript.contains("\"a,b\".split(\",\")[1]"));
    assert!(javascript.contains("\"a,b\".split(\",\")[0].length"));
    assert!(javascript.contains("(\"a,b\".split(\",\")[0] + \"x\")"));
    assert!(javascript.contains("\"abc,def\".split(\",\")[0].startsWith(\"a\")"));
    assert!(javascript.contains("\"abc,def\".split(\",\")[0].indexOf(\"b\")"));
    assert!(javascript.contains("\"abc,def\".split(\",\")[0].toUpperCase()"));
    assert!(javascript.contains("s.split(\",\")[0]"));
    assert!(javascript.contains("s.split(\",\")[1]"));
    assert!(javascript.contains("s.split(\",\")[0].length"));
    assert!(javascript.contains("(s.split(\",\")[0] + \"x\")"));
    assert!(javascript.contains("s.split(\",\")[0].startsWith(\"a\")"));
    assert!(javascript.contains("s.split(\",\")[0].indexOf(\"b\")"));
    assert!(javascript.contains("s.split(\",\")[0].toUpperCase()"));
    assert!(javascript.contains("parts[0].split(\",\")[0]"));
    assert!(javascript.contains("parts[1].split(\",\")[0]"));
    assert!(javascript.contains("parts[0].split(\",\")[0].length"));
    assert!(javascript.contains("(parts[0].split(\",\")[0] + \"x\")"));
    assert!(javascript.contains("parts[0].split(\",\")[0].startsWith(\"a\")"));
    assert!(javascript.contains("parts[0].split(\",\")[0].indexOf(\"b\")"));
    assert!(javascript.contains("parts[0].split(\",\")[0].toUpperCase()"));
    assert!(javascript.contains("s.toUpperCase().split(\",\")[0]"));
    assert!(javascript.contains("s.toUpperCase().split(\",\")[1]"));
    assert!(javascript.contains("s.toUpperCase().split(\",\")[0].length"));
    assert!(javascript.contains("(s.toUpperCase().split(\",\")[0] + \"x\")"));
    assert!(javascript.contains("s.toUpperCase().split(\",\")[0].startsWith(\"A\")"));
    assert!(javascript.contains("s.toUpperCase().split(\",\")[0].indexOf(\"B\")"));
    assert!(javascript.contains("s.toUpperCase().split(\",\")[0].toLowerCase()"));
    assert!(javascript.contains("x = \"a,b\".split(\",\")[0]"));
    assert!(javascript.contains("x = s.split(\",\")[0]"));
    assert!(javascript.contains("x = parts[0].split(\",\")[0]"));
    assert!(javascript.contains("x = s.toUpperCase().split(\",\")[0]"));
    assert!(javascript.contains("s.indexOf(\"c\", 2)"));
    assert!(javascript.contains("s.indexOf(\"a\", 1)"));
    assert!(javascript.contains("s.indexOf(\"\", 4)"));
    assert!(javascript.contains("s.indexOf(\"a\", (-1))"));
    assert!(javascript.contains("s.indexOf(\"\", (-1))"));
    assert!(javascript.contains("s.lastIndexOf(\"abc\", 4)"));
    assert!(javascript.contains("s.lastIndexOf(\"abc\", 2)"));
    assert!(javascript.contains("s.lastIndexOf(\"bc\", 0)"));
    assert!(javascript.contains("s.lastIndexOf(\"\", 4)"));
    assert!(javascript.contains("s.lastIndexOf(\"a\", (-1))"));
    assert!(javascript.contains("s.lastIndexOf(\"\", (-1))"));
    assert!(javascript.contains("s === t"));
    assert!(javascript.contains("!(s === t)"));
    assert!(javascript.contains("(s + t)"));
    assert!(javascript.contains("(s + t) === \"abcdef\""));
    assert!(javascript.contains("((s + t) + \"!\")"));
    assert!(javascript.contains("(s + t.toUpperCase())"));
    assert!(javascript.contains("s.toUpperCase() === t"));
    assert!(javascript.contains("s[0] === t"));
    assert!(javascript.contains("(s[0] + s[1])"));
    assert!(javascript.contains("s[0] === s[0]"));
    assert!(javascript.contains("s.charAt(0) === s.charAt(0)"));
    assert!(javascript.contains("(s.charAt(0) + s.charAt(1))"));
    assert!(javascript.contains("a === b"));
    assert!(javascript.contains("!(a === b)"));
    assert!(javascript.contains("b === s.startsWith(\"a\")"));
    assert!(javascript.contains("=== t"));
    assert!(javascript.contains("=== s[0]"));
    assert!(javascript.contains("=== \"a\""));
    assert!(javascript.contains("=== m"));
    assert!(javascript.contains("=== a[1]"));
    assert!(javascript.contains("=== a[0]"));
    assert!(javascript.contains("(\"a\" + \"bc\")"));
    assert!(javascript.contains("(s.charAt(0) + \"bc\")"));
    assert!(javascript.contains("s.toUpperCase()"));
    assert!(javascript.contains("(s.toUpperCase().charAt(0) + \"BC\")"));
    assert!(javascript.contains("((\"a\" + \"b\") + \"c\")"));
    assert!(javascript.contains("(s.toUpperCase().charAt(0).toLowerCase() + \"bc\")"));
    assert!(javascript.contains("=== \"abc\""));
    assert!(javascript.contains("=== \"x\""));
    assert!(javascript.contains("=== \"abcx\""));
    assert!(javascript.contains("=== \"a\""));
    assert!(javascript.contains("=== \"A\""));
    assert!(javascript.contains("s.charAt(0)"));
    assert!(javascript.contains("s.toUpperCase().charAt(0)"));
    assert!(javascript.contains("s[0]"));
    assert!(javascript.contains("(s + \"x\")"));
    assert!(javascript.contains("\"abc\""));
    assert!(javascript.contains("s.charAt(0).startsWith(\"a\")"));
    assert!(javascript.contains("s.toUpperCase().endsWith(\"C\")"));
    assert!(javascript.contains("s.toUpperCase().includes(\"B\")"));
    assert!(javascript.contains("s.toUpperCase().indexOf(\"B\")"));
    assert!(javascript.contains("s.toUpperCase().lastIndexOf(\"B\")"));
    assert!(javascript.contains("s.toUpperCase().charCodeAt(0)"));
    assert!(javascript.contains("s.toUpperCase().localeCompare(\"ABC\")"));
    assert!(
        javascript.contains("s.charAt(0).startsWith(\"a\") && s.toUpperCase().endsWith(\"C\")")
    );
    assert!(javascript.contains("s.toUpperCase().indexOf(\"B\") === 1"));
    assert!(javascript.contains("s.toUpperCase().indexOf(\"B\") + 1"));
    assert!(javascript.contains("!s.charAt(0).startsWith(\"z\")"));
    assert!(javascript.contains("\"abc\".toUpperCase().startsWith(\"A\")"));
    assert!(javascript.contains("\"abc\".toUpperCase().charCodeAt(0)"));
    assert!(javascript.contains("s.charAt(0).toUpperCase()"));
    assert!(javascript.contains("s.toUpperCase().charAt(0)"));
    assert!(javascript.contains("s.trim().toLowerCase()"));
    assert!(javascript.contains("s[0].toUpperCase()"));
    assert!(javascript.contains("s.substring(1, 2).toUpperCase()"));
    assert!(javascript.contains("s.charAt(0).toUpperCase().length"));
    assert!(javascript.contains("s.charAt(0).toUpperCase() === \"A\""));
    assert!(javascript.contains("(s.charAt(0).toUpperCase() + \"!\")"));
    assert!(javascript.contains("s.toUpperCase().charAt(0).toLowerCase()"));
    assert!(javascript.contains("s.toUpperCase().charAt(0).toLowerCase() === \"a\""));
    assert!(javascript.contains("(s.toUpperCase().charAt(0).toLowerCase() + \"!\")"));
    assert!(javascript.contains("s.toUpperCase().charAt(0).toLowerCase().length"));
    assert!(javascript.contains("\"abc\".toUpperCase().length"));
    assert!(javascript.contains("\"abc\".toUpperCase() === \"ABC\""));
    assert!(javascript.contains("new Error(s)"));
    assert!(javascript.contains("new Error((\"a\" + \"b\"))"));
    assert!(javascript.contains("new Error(s.toUpperCase())"));
    assert!(javascript.contains("new Error(s[0])"));
    assert!(javascript.contains("new Error(\"\")"));
    assert!(javascript.contains("new Error(\"x\")"));
    assert!(javascript.contains("new Error((s.charAt(0) + \"x\"))"));
    assert!(javascript.contains("new Error(s.substring(1, 2))"));
    assert!(javascript.contains("new Error(s.trim())"));
    assert!(javascript.contains("new Error(s.repeat(2))"));
    assert!(javascript.contains("s.charAt(0).length"));
    assert!(javascript.contains("s.toUpperCase().length"));
    assert!(javascript.contains("s.substring(1, 2).length"));
    assert!(javascript.contains("s.trim().length"));
    assert!(javascript.contains("s.repeat(2).length"));
    assert!(javascript.contains("s.concat(\"d\").length"));
    assert!(javascript.contains("s.replace(\"a\", \"x\").length"));
    assert!(javascript.contains("s.padStart(5, \"0\").length"));
    assert!(javascript.contains("s.toString().length"));
    assert!(javascript.contains("s.valueOf().length"));
    assert!(javascript.contains("s.slice((-2)).length"));
    assert!(javascript.contains("((s.charAt(0) + \"x\") + \"y\").length"));
    assert!(javascript.contains("s[0].length"));
    assert!(javascript.contains("s.charAt(0).length === 1"));
    assert!(javascript.contains("s.charAt(0).length + 1"));
    assert!(javascript.contains("\"abc\".length"));
    assert!(javascript.contains("(\"a\" + \"b\").length"));
    assert!(javascript.contains("s.charAt(0) === \"a\""));
    assert!(javascript.contains("(s.charAt(0) + \"x\")"));
    assert!(javascript.contains("s.toUpperCase() === \"ABC\""));
    assert!(javascript.contains("s.substring(1, 2) === \"b\""));
    assert!(javascript.contains("s.trim() === \"abc\""));
    assert!(javascript.contains("((s.charAt(0) + \"x\") + \"y\")"));
    assert!(javascript.contains("((s.charAt(0) + \"x\") === \"ax\")"));
    assert!(javascript.contains("!(s.charAt(0) === \"z\")"));
    assert!(javascript.contains("s.charAt(0)"));
    assert!(javascript.contains("s.charAt(3)"));
    assert!(javascript.contains("s.startsWith(\"a\")"));
    assert!(javascript.contains("s.endsWith(\"c\")"));
    assert!(javascript.contains("s.includes(\"b\")"));
    assert!(javascript.contains("s.indexOf(\"b\")"));
    assert!(javascript.contains("s.indexOf(\"z\")"));
    assert!(javascript.contains("s.lastIndexOf(\"b\")"));
    assert!(javascript.contains("s.toUpperCase()"));
    assert!(javascript.contains("s.toLowerCase()"));
    assert!(javascript.contains("s.trim()"));
    assert!(javascript.contains("s.trimStart()"));
    assert!(javascript.contains("s.trimEnd()"));
    assert!(javascript.contains("s.substring(1, 2)"));
    assert!(javascript.contains("s.substring(2, 1)"));
    assert!(javascript.contains("s.slice(1, 2)"));
    assert!(javascript.contains("s.slice((-2))"));
    assert!(javascript.contains("s.repeat(2)"));
    assert!(javascript.contains("s.concat(\"d\")"));
    assert!(javascript.contains("s.replace(\"a\", \"x\")"));
    assert!(javascript.contains("s.replaceAll(\"a\", \"x\")"));
    assert!(javascript.contains("s.padStart(5, \"0\")"));
    assert!(javascript.contains("s.padEnd(5, \"0\")"));
    assert!(javascript.contains("s.charCodeAt(0)"));
    assert!(javascript.contains("s.localeCompare(\"abc\")"));
    assert!(javascript.contains("s.toString()"));
    assert!(javascript.contains("s.valueOf()"));
    assert!(javascript.contains("s[0]"));
    assert!(javascript.contains("s[1]"));
    assert!(javascript.contains("s[2]"));
    assert!(javascript.contains("(s[0] + \"x\")"));
    assert!(javascript.contains("(\"ab\" + \"cde\")"));
    assert!(javascript.contains("(a + \"cd\")"));
    assert!(javascript.contains("(\"a\" + \"bc\")"));
    assert!(javascript.contains("(\"a\" + (\"b\" + \"cde\"))"));
    assert!(javascript.contains("(s + \"cde\")"));
    assert!(javascript.contains("(\"cd\" + a)"));
    assert!(javascript.contains("let s = \"abc\";"));
    assert!(javascript.contains("s.length"));
    assert!(javascript.contains("s === \"abc\""));
    assert!(javascript.contains("!(s === \"def\")"));
    assert!(javascript.contains("s = \"def\";"));
    assert!(javascript.contains("let s = \"\";"));
    assert!(javascript.contains("let s = \"😀\";"));
    assert!(javascript.contains("\"abc\" === \"abc\""));
    assert!(javascript.contains("(!(\"abc\" === \"def\"))"));
    assert!(javascript.contains("let b = a;"));
    assert!(javascript.contains("let x = 1;"));
    assert!(javascript.contains("let x = 2;"));
    assert!(javascript.contains("let x = 3;"));
    assert!(javascript.contains("__tsrs_forof_done_"));
    assert!(javascript.contains("__tsrs_forof_skip_"));
    assert!(javascript.contains("let a = [1, 2, 3];"));
    assert!(javascript.contains("a[1] = 5;"));
    assert!(javascript.contains("a.length"));
    assert!(javascript.contains("Math.atan("));
    assert!(javascript.contains("Math.asin("));
    assert!(javascript.contains("Math.acos("));
    assert!(javascript.contains("Math.atan2("));
    assert!(javascript.contains("Math.hypot("));
    assert!(javascript.contains("Math.PI"));
    assert!(javascript.contains("Math.E"));
    assert!(javascript.contains("Math.SQRT2"));
    assert!(javascript.contains("Math.SQRT1_2"));
    assert!(javascript.contains("Math.LN2"));
    assert!(javascript.contains("Math.LN10"));
    assert!(javascript.contains("Math.LOG2E"));
    assert!(javascript.contains("Math.LOG10E"));
    assert!(javascript.contains("Math.abs("));
    assert!(javascript.contains("Math.min("));
    assert!(javascript.contains("Math.max("));
    assert!(javascript.contains("Math.floor("));
    assert!(javascript.contains("Math.ceil("));
    assert!(javascript.contains("Math.round("));
    assert!(javascript.contains("Math.sign("));
    assert!(javascript.contains("Math.trunc("));
    assert!(javascript.contains("Math.sqrt("));
    assert!(javascript.contains("Math.cbrt("));
    assert!(javascript.contains("Math.exp("));
    assert!(javascript.contains("Math.sin("));
    assert!(javascript.contains("Math.cos("));
    assert!(javascript.contains("Math.log("));
    assert!(javascript.contains("Math.log2("));
    assert!(javascript.contains("Math.log10("));
    assert!(javascript.contains("Math.log1p("));
    assert!(javascript.contains("finally {"));
    assert!(javascript.contains("try {"));
    assert!(javascript.contains("catch (e) {"));
    assert!(javascript.contains("catch {"));
    assert!(javascript.contains("throw new Error(\"negative\")"));
    assert!(javascript.contains("function switchBool(flag, x)"));
    assert!(javascript.contains("__tsrs_switch_"));
    assert!(javascript.contains("function conditionalReturn(x)"));
    assert!(javascript.contains("function conditionalLet(x)"));
    assert!(javascript.contains("function conditionalInfer(x)"));
    assert!(javascript.contains("function conditionalAssign(x)"));
    assert!(javascript.contains("function conditionalBool(x)"));
    assert!(javascript.contains("function conditionalExprStmt(x)"));
    assert!(javascript.contains("function assumed(x)"));
    assert!(javascript.contains("// assume:"));
    assert!(javascript.contains("assertion failed in asserted"));
    assert!(javascript.contains("__result === __old_x"));
    assert!(javascript.contains("__result === (x > 0)"));
}

#[test]
fn emit_trusted_javascript() {
    let program = lower_source("trusted.ts", TRUSTED).expect("trusted fixture should lower");
    let javascript = emit_js(&program).expect("trusted fixture should emit");
    assert!(javascript.contains("function trustedAdd(a, b)"));
    assert!(javascript.contains("precondition failed in trustedAdd"));
    assert!(javascript.contains("postcondition failed in trustedAdd"));
    assert!(javascript.contains("function useTrusted(a)"));
}

#[test]
fn emit_bad_javascript_still_has_runtime_checks() {
    let program = lower_source("bad.ts", BAD).expect("bad fixture should lower");
    let javascript = emit_js(&program).expect("bad fixture should emit");
    assert!(javascript.contains("postcondition failed in bad"));
}

#[test]
fn unknown_call_is_rejected() {
    let source = "// @verified\nfunction caller(x: number): number { return missing(x); }\n";
    let program = lower_source("unknown.ts", source).expect("source should lower");
    let error = emit_js(&program).expect_err("unknown call should be rejected");
    assert!(error.contains("unknown function missing"), "{error}");
}

#[test]
fn void_ensures_is_rejected() {
    let source = "// @ensures true\nfunction f(): void { return; }\n";
    let program = lower_source("void.ts", source).expect("source should lower");
    let error = emit_js(&program).expect_err("void ensures should be rejected");
    assert!(error.contains("ensures on void function f"), "{error}");
}

#[test]
fn emit_forof_javascript() {
    let program = lower_source("forof.ts", FOROF).expect("forof fixture should lower");
    let javascript = emit_js(&program).expect("forof fixture should emit");
    assert!(javascript.contains("function forOfArrayVariableSum()"));
    assert!(javascript.contains("for (let x of a)"));
    assert!(javascript.contains("for (let c of s)"));
    assert!(javascript.contains("for (let x of parts)"));
    assert!(javascript.contains("for (let y of b)"));
    assert!(javascript.contains("if (__tsrs_forof_done_"));
    assert!(javascript.contains("__tsrs_forof_skip_"));
    assert!(javascript.contains("__tsrs_forof_skip_"));
    assert!(javascript.contains("let c = \"a\";"));
    assert!(javascript.contains("let c = \"b\";"));
    assert!(javascript.contains("let c = \"c\";"));
    assert!(javascript.contains("function forOfStringVariableCount()"));
    assert!(javascript.contains("function forOfStringArrayVariableCount()"));
    assert!(javascript.contains("function forOfStringLiteralCount()"));
    assert!(javascript.contains("function forOfStringUnicode()"));
}

#[test]
fn emit_conditional_element_assignment_javascript() {
    let source = "// @verified\nfunction f(flag: boolean): number { let a: string[] = [\"a\"]; a[0] = flag ? \"b\" : \"c\"; return a[0].length; }\n";
    let program = lower_source("conditional.ts", source).expect("source should lower");
    let javascript = emit_js(&program).expect("source should emit");
    assert!(javascript.contains("if (flag) {"));
    assert!(javascript.contains("a[0] = \"b\";"));
    assert!(javascript.contains("a[0] = \"c\";"));
}

#[test]
fn emit_async_javascript() {
    let program = lower_source("async.ts", ASYNC).expect("async fixture should lower");
    let javascript = emit_js(&program).expect("async fixture should emit");
    for expected in [
        "export async function increment(x) {",
        "async function increment(x) {",
        "precondition failed in increment",
        "return ((await x) + 1);",
        "__result === (__old_x + 1)",
        "postcondition failed in increment",
        "(await pause());",
        "return (await (await increment((await identity(n)))));",
        "Math.abs(((await increment(x)) - (await 2)))",
        "((await positive(x)) && (!(await false)))",
        "(await text).split((await \",\"), (await 2))",
        "(await parts[0]).toUpperCase()",
        "throw new Error((await \"failed\"));",
        "throw (await 1);",
        "while ((await (i < 2)))",
        "let items = [(await increment(0)), (await increment(1))];",
        "for await (let item of items)",
        "(await numbers)[(await 0)] = (await 3);",
        "((await numbers).length + (await numbers)[(await 0)])",
        "for await (let label of (await labels))",
        "(await [(await 1), (await 1)])",
        "for await (let word of words)",
        "for await (let c of chars)",
        "assertion failed in snapshot",
        "// assume:",
    ] {
        assert!(javascript.contains(expected), "missing {expected} in {javascript}");
    }
    assert!(!javascript.contains("async function identity"));
    assert!(!javascript.contains("Promise<"));
}

#[test]
fn emit_rejects_unknown_calls_beneath_await() {
    let source = "async function caller(): Promise<number> { return (await missing()) + 1; }";
    let program = lower_source("unknown.ts", source).expect("source should lower");
    let error = emit_js(&program).expect_err("unknown awaited call should be rejected");
    assert!(error.contains("unknown function missing"), "{error}");
}

#[test]
fn loop_continue_and_break_run_runtime_checks() {
    let source = "// @verified\nfunction loopContinue(): number {\n  let i = 0;\n  // @invariant i >= 0\n  while (i < 1) { i = i + 1; continue; }\n  return 0;\n}\n// @verified\nfunction loopBreak(): number {\n  let i = 0;\n  // @invariant i >= 0\n  while (i < 1) { i = i + 1; break; }\n  return 0;\n}\n";
    let program = lower_source("loops.ts", source).expect("loop source should lower");
    let javascript = emit_js(&program).expect("loop source should emit");
    assert!(javascript.contains("__tsrs_loop_"), "{javascript}");
    assert!(javascript.contains("__tsrs_continue_"), "{javascript}");
    assert!(
        javascript.contains("loop invariant failed after iteration in loopContinue"),
        "{javascript}"
    );
    assert!(javascript.contains("loop invariant failed at exit in loopBreak"), "{javascript}");
    assert!(javascript.contains("break __tsrs_loop_"), "{javascript}");
    assert!(javascript.contains("break __tsrs_continue_"), "{javascript}");
}

#[test]
fn postcondition_check_runs_after_finally() {
    let source = "// @ensures result == 1\nfunction resultAfterFinally(): number {\n  try {\n    return 1;\n  } finally {\n    return 1;\n  }\n}\n";
    let program = lower_source("finally.ts", source).expect("finally source should lower");
    let javascript = emit_js(&program).expect("finally source should emit");
    assert!(javascript.contains("function __tsrs_impl_resultAfterFinally()"), "{javascript}");
    let call_index = javascript
        .find("const __result = __tsrs_impl_resultAfterFinally();")
        .expect("wrapper call");
    let check_index =
        javascript.find("postcondition failed in resultAfterFinally").expect("postcondition check");
    assert!(check_index > call_index, "{javascript}");
    let inner_start = javascript.find("function __tsrs_impl_resultAfterFinally()").unwrap();
    let wrapper_start = javascript.find("function resultAfterFinally()").unwrap();
    let inner = &javascript[inner_start..wrapper_start];
    assert!(!inner.contains("postcondition failed"), "{inner}");
}

#[test]
fn break_in_try_finally_checks_invariant_after_finally() {
    let source = "// @verified\nfunction breakFinally(): number {\n  let i = 0;\n  // @invariant i == 0\n  while (true) {\n    try { i = 1; break; } finally { i = 0; }\n  }\n  return i;\n}\n";
    let program = lower_source("finally-break.ts", source).expect("source should lower");
    let javascript = emit_js(&program).expect("source should emit");
    let finally_index = javascript.find("finally {").expect("finally block");
    let check_index = javascript
        .find("loop invariant failed at exit in breakFinally")
        .expect("exit invariant check");
    assert!(check_index > finally_index, "{javascript}");
    assert!(!javascript.contains("loop invariant failed on break"), "{javascript}");
}

#[test]
fn emitted_javascript_runtime_checks_execute() {
    let source = "// @verified\n// @ensures result == 1\nfunction resultAfterFinally(): number {\n  try { return 1; } finally { return 1; }\n}\n// @verified\nfunction loopContinue(): number {\n  let i = 0;\n  // @invariant i >= 0\n  while (i < 1) { i = i + 1; continue; }\n  return i;\n}\n// @verified\nfunction breakFinally(): number {\n  let i = 0;\n  // @invariant i == 0\n  while (true) {\n    try { i = 1; break; } finally { i = 0; }\n  }\n  return i;\n}\n// @verified\nfunction forOfLet(): number {\n  let xs = [1];\n  let n = 0;\n  for (let x of xs) { x = x + 1; n = n + x; }\n  return n;\n}\n// @verified\n// @ensures result == 2\nfunction forOfOverriddenBreak(): number {\n  let xs = [1, 2];\n  let n = 0;\n  for (const x of xs) {\n    try {\n      try { break; } finally { throw 1; }\n    } catch {}\n    n = n + 1;\n  }\n  return n;\n}\n// @verified\n// @ensures result == 1\nfunction surrogateLength(): number { return \"\\uD800\".length; }\n// @verified\n// @ensures result == 2\nfunction surrogatePairLength(): number { let a = \"\\uD83D\"; let b = \"\\uDE00\"; let s = a + b; return s.length; }\n// @verified\n// @ensures result == 1\nfunction surrogatePairEqual(): number { let a = \"\\uD83D\"; let b = \"\\uDE00\"; if ((a + b) == \"😀\") { return 1; } return 0; }\n// @total\nfunction hugeCountdown(n: number): number {\n  // @decreases n\n  while (n > 0) { n = n - 1; }\n  return 0;\n}\n// @ensures result == 1\nfunction badFinally(): number {\n  try { return 1; } finally { return 0; }\n}\n// @verified\nfunction badContinue(): number {\n  let i = 0;\n  // @invariant i == 0\n  while (i < 1) { i = i + 1; continue; }\n  return i;\n}\nfunction negativeMeasure(): number {\n  // @decreases -1\n  do { break; } while (false);\n  return 0;\n}\n";
    let program = lower_source("runtime.ts", source).expect("runtime source should lower");
    let javascript = emit_js(&program).expect("runtime source should emit");
    let Ok(version) = std::process::Command::new("node").arg("--version").output() else {
        return;
    };
    if !version.status.success() {
        return;
    }
    let harness = format!(
        "{javascript}\nconst assert = require(\"assert\");\nassert.strictEqual(resultAfterFinally(), 1);\nassert.strictEqual(loopContinue(), 1);\nassert.strictEqual(breakFinally(), 0);\nassert.strictEqual(forOfLet(), 2);\nassert.strictEqual(forOfOverriddenBreak(), 2);\nassert.strictEqual(surrogateLength(), 1);\nassert.strictEqual(surrogatePairLength(), 2);\nassert.strictEqual(surrogatePairEqual(), 1);\nassert.throws(() => hugeCountdown(18014398509481984), /loop measure did not strictly decrease in hugeCountdown/);\nassert.throws(() => badFinally(), /postcondition failed in badFinally/);\nassert.throws(() => badContinue(), /loop invariant failed after iteration in badContinue/);\nassert.throws(() => negativeMeasure(), /loop measure was negative at entry in negativeMeasure/);\n"
    );
    let path = std::env::temp_dir().join(format!("tsrs-proof-runtime-{}.js", std::process::id()));
    std::fs::write(&path, harness).expect("write runtime test script");
    let output = std::process::Command::new("node").arg(&path).output().expect("run node");
    let _ = std::fs::remove_file(&path);
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn default_export_esm_runtime_checks() {
    let Ok(version) = std::process::Command::new("node").arg("--version").output() else {
        return;
    };
    if !version.status.success() {
        return;
    }
    let valid_source = "// @verified\n// @ensures result == 1\nexport default async function f(): Promise<number> {\n  try { return 1; } finally { return 1; }\n}\n";
    let invalid_source = "// @ensures result == 0\nexport default async function bad(): Promise<number> { return 1; }\n";
    let valid_program = lower_source("valid.ts", valid_source).expect("valid source should lower");
    let invalid_program =
        lower_source("invalid.ts", invalid_source).expect("invalid source should lower");
    let valid_js = emit_js(&valid_program).expect("valid ESM should emit");
    let invalid_js = emit_js(&invalid_program).expect("invalid ESM should emit");
    let dir = std::env::temp_dir().join(format!("tsrs-proof-esm-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create ESM temp dir");
    let valid_path = dir.join("valid.mjs");
    let invalid_path = dir.join("invalid.mjs");
    let harness_path = dir.join("harness.mjs");
    std::fs::write(&valid_path, valid_js).expect("write valid ESM");
    std::fs::write(&invalid_path, invalid_js).expect("write invalid ESM");
    let harness = r#"
import valid, * as validModule from "./valid.mjs";
import bad, * as badModule from "./invalid.mjs";
const keys = (module) => Object.keys(module).sort().join(",");
if (keys(validModule) !== "default") throw new Error(`unexpected valid exports: ${keys(validModule)}`);
if (keys(badModule) !== "default") throw new Error(`unexpected invalid exports: ${keys(badModule)}`);
if ((await valid()) !== 1) throw new Error("valid default export returned the wrong value");
let rejected = false;
try {
  await bad();
} catch (error) {
  rejected = String(error && error.message).includes("postcondition failed in bad");
}
if (!rejected) throw new Error("async default postcondition violation was not rejected");
"#;
    std::fs::write(&harness_path, harness).expect("write ESM harness");
    let output =
        std::process::Command::new("node").arg(&harness_path).output().expect("run ESM harness");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn generated_names_are_hygienic_and_double_underscore_identifiers_work() {
    let source = r"
// @verified
// @ensures result == x + 1
export function __div(x: number): number { return x + 1; }
// @verified
export function __tsrs_impl_g(): number { return 1; }
// @verified
// @ensures result == __result
export function identity(__result: number): number { return __result; }
// @verified
// @ensures result == 3
export function g(): number {
  let __result = 3;
  let q = 4 / 2;
  return __div(1) + q - 1;
}
// @verified
// @ensures result == 1
export function loopHygiene(): number {
  let __tsrs_measure_1 = 0;
  let __tsrs_loop_1 = 0;
  let __tsrs_continue_1 = 0;
  let i = 0;
  // @invariant i >= 0
  // @decreases 1 - i
  while (i < 1) { i = i + 1; }
  return 1 + __tsrs_measure_1 + __tsrs_loop_1 + __tsrs_continue_1;
}
";
    let program = lower_source("hygiene.ts", source).expect("hygiene fixture should lower");
    let javascript = emit_js(&program).expect("hygiene fixture should emit");
    assert!(javascript.contains("function __div_0("), "{javascript}");
    assert!(javascript.contains("__div_0(4, 2)"), "{javascript}");
    assert!(javascript.contains("function __tsrs_impl_g_0("), "{javascript}");
    assert!(javascript.contains("__tsrs_impl_g_0()"), "{javascript}");
    assert!(javascript.contains("const __result_0 = __tsrs_impl_identity("), "{javascript}");
    assert!(javascript.contains("let __tsrs_measure_1_0"), "{javascript}");
    assert!(javascript.contains("__tsrs_loop_1_0: while"), "{javascript}");
    let Ok(version) = std::process::Command::new("node").arg("--version").output() else {
        return;
    };
    if !version.status.success() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("tsrs-proof-hygiene-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create hygiene temp dir");
    let module_path = dir.join("hygiene.mjs");
    let harness_path = dir.join("harness.mjs");
    std::fs::write(&module_path, javascript).expect("write hygiene module");
    let harness = r#"
import * as m from "./hygiene.mjs";
const expectedKeys = "__div,__tsrs_impl_g,g,identity,loopHygiene";
if (Object.keys(m).sort().join(",") !== expectedKeys) {
  throw new Error(`unexpected exports: ${Object.keys(m).sort().join(",")}`);
}
const checks = [
  ["__div", m.__div(1), 2],
  ["__tsrs_impl_g", m.__tsrs_impl_g(), 1],
  ["identity", m.identity(7), 7],
  ["g", m.g(), 3],
  ["loopHygiene", m.loopHygiene(), 1],
];
for (const [name, actual, expected] of checks) {
  if (actual !== expected) throw new Error(`${name} returned ${actual}, expected ${expected}`);
}
"#;
    std::fs::write(&harness_path, harness).expect("write hygiene harness");
    let output = std::process::Command::new("node")
        .arg(&harness_path)
        .output()
        .expect("run hygiene harness");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn differential_javascript_matches_source_semantics() {
    let source = r#"
// @verified
// @ensures result == 1
function resultAfterFinally(): number { try { return 1; } finally { return 1; } }
// @verified
function loopContinue(): number {
  let i = 0;
  // @invariant i >= 0
  while (i < 1) { i = i + 1; continue; }
  return i;
}
// @verified
function breakFinally(): number {
  let i = 0;
  // @invariant i == 0
  while (true) {
    try { i = 1; break; } finally { i = 0; }
  }
  return i;
}
// @verified
function forOfLet(): number {
  let xs = [1];
  let n = 0;
  for (let x of xs) { x = x + 1; n = n + x; }
  return n;
}
// @verified
// @ensures result == 2
function forOfOverriddenBreak(): number {
  let xs = [1, 2];
  let n = 0;
  for (const x of xs) {
    try {
      try { break; } finally { throw 1; }
    } catch {}
    n = n + 1;
  }
  return n;
}
// @verified
// @ensures result == 1
function surrogateLength(): number { return "\uD800".length; }
// @verified
// @ensures result == 2
function surrogatePairLength(): number { let a = "\uD83D"; let b = "\uDE00"; let s = a + b; return s.length; }
// @verified
// @ensures result == 1
function surrogatePairEqual(): number { let a = "\uD83D"; let b = "\uDE00"; if ((a + b) == "😀") { return 1; } return 0; }
// @verified
// @ensures result == 1
function surrogatePairIterate(): number { let a = "\uD83D"; let b = "\uDE00"; let s = a + b; let n = 0; for (const c of s) { n = n + 1; } return n; }
// @verified
// @total
// @requires a >= 0 && b >= 0
// @ensures result == a + b
function add(a: number, b: number): number { return a + b; }
// @verified
// @ensures result == 3
async function asyncAdd(): Promise<number> { return await add(1, 2); }
// @verified
// @ensures result == 2
async function asyncForAwait(): Promise<number> {
  let xs = [1, 2];
  let n = 0;
  for await (const x of xs) {
    try {
      try { break; } finally { throw 1; }
    } catch {}
    n = n + 1;
  }
  return n;
}
// @verified
function passString(s: string): string { return s; }
// @verified
// @ensures result == 1
function countString(s: string): number { return 1; }
// @verified
async function asyncPassString(s: string): Promise<string> { return s; }
"#;
    let (program, report) = tsrs_proof::verify::verify_source_with_program(
        "differential.ts",
        source,
        tsrs_proof::vc::Mode::Strict,
    )
    .expect("differential source should check and verify");
    assert!(!report.has_failures(), "{}", tsrs_proof::verify::format_report(&report));
    let plain_js =
        tsrs_proof::compiler::emit_js("differential.ts", source).expect("plain source should emit");
    let checked_js = emit_js(&program).expect("checked source should emit");
    let names = [
        "resultAfterFinally",
        "loopContinue",
        "breakFinally",
        "forOfLet",
        "forOfOverriddenBreak",
        "surrogateLength",
        "surrogatePairLength",
        "surrogatePairEqual",
        "surrogatePairIterate",
        "add",
        "asyncAdd",
        "asyncForAwait",
        "passString",
        "countString",
        "asyncPassString",
    ];
    let exports = format!("export {{ {} }};", names.join(", "));
    let Ok(version) = std::process::Command::new("node").arg("--version").output() else {
        return;
    };
    if !version.status.success() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("tsrs-proof-diff-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create differential temp dir");
    let plain_path = dir.join("plain.mjs");
    let checked_path = dir.join("checked.mjs");
    let harness_path = dir.join("harness.mjs");
    std::fs::write(&plain_path, format!("{plain_js}\n{exports}\n")).expect("write plain module");
    std::fs::write(&checked_path, format!("{checked_js}\n{exports}\n"))
        .expect("write checked module");
    let harness = r#"
import * as plain from "./plain.mjs";
import * as checked from "./checked.mjs";
const calls = [
  ["resultAfterFinally", []],
  ["loopContinue", []],
  ["breakFinally", []],
  ["forOfLet", []],
  ["forOfOverriddenBreak", []],
  ["surrogateLength", []],
  ["surrogatePairLength", []],
  ["surrogatePairEqual", []],
  ["surrogatePairIterate", []],
  ["add", [2, 3]],
  ["asyncAdd", []],
  ["asyncForAwait", []],
  ["passString", ["hello"]],
  ["countString", ["hello"]],
  ["asyncPassString", ["hello"]],
];
const run = async (module, name, args) => {
  try {
    return { ok: true, value: await module[name](...args) };
  } catch (error) {
    return { ok: false, error: String(error && error.message) };
  }
};
const mismatches = [];
for (const [name, args] of calls) {
  const left = await run(plain, name, args);
  const right = await run(checked, name, args);
  if (JSON.stringify(left) !== JSON.stringify(right)) {
    mismatches.push({ name, left, right });
  }
}
if (mismatches.length) {
  console.error(JSON.stringify(mismatches, null, 2));
  process.exit(1);
}
"#;
    std::fs::write(&harness_path, harness).expect("write differential harness");
    let output = std::process::Command::new("node")
        .arg(&harness_path)
        .output()
        .expect("run differential harness");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn module_callee_is_not_shadowed_by_contract_snapshot() {
    let source = "// @verified\nfunction __old_x(): number { return 1; }\n// @verified\nfunction f(x: number): number { return __old_x(); }\n";
    let program = lower_source("shadow.ts", source).expect("source should lower");
    let javascript = emit_js(&program).expect("generated snapshot must not shadow module callee");
    assert!(javascript.contains("const __old_x_0 = x;"), "{javascript}");
    assert!(javascript.contains("return __old_x();"), "{javascript}");
}

#[test]
fn arithmetic_grouping_is_preserved_by_ast_emission() {
    let source = "// @verified\n// @ensures result == (a + b) * c\nfunction left(a: number, b: number, c: number): number { return (a + b) * c; }\n// @verified\n// @ensures result == a * (b + c)\nfunction right(a: number, b: number, c: number): number { return a * (b + c); }\n// @verified\n// @ensures result == a - (b - c)\nfunction nested(a: number, b: number, c: number): number { return a - (b - c); }\n";
    let program = lower_source("grouping.ts", source).expect("source should lower");
    let javascript = emit_js(&program).expect("source should emit");
    let Ok(version) = std::process::Command::new("node").arg("--version").output() else {
        return;
    };
    if !version.status.success() {
        return;
    }
    let directory =
        std::env::temp_dir().join(format!("tsrs-proof-grouping-{}", std::process::id()));
    std::fs::create_dir_all(&directory).expect("create grouping dir");
    let module = directory.join("grouping.mjs");
    let harness = directory.join("harness.mjs");
    let exports = format!(
        "export {{ {} }};",
        program
            .functions
            .iter()
            .map(|function| function.name.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    );
    let mut module_source = javascript;
    module_source.push('\n');
    module_source.push_str(&exports);
    module_source.push('\n');
    std::fs::write(&module, module_source).expect("write grouping module");
    std::fs::write(
        &harness,
        "import { left, right, nested } from \"./grouping.mjs\";\nif (left(2, 3, 4) !== 20) process.exit(1);\nif (right(2, 3, 4) !== 14) process.exit(2);\nif (nested(10, 3, 2) !== 9) process.exit(3);\n",
    )
    .expect("write grouping harness");
    let output =
        std::process::Command::new("node").arg(&harness).output().expect("run grouping harness");
    let _ = std::fs::remove_dir_all(&directory);
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn extended_proof_runtime() {
    let source = include_str!("../fixtures/extensions.ts");
    let program = lower_source("extensions.ts", source).expect("lower extended fixture");
    let js = emit_js(&program).expect("emit extended fixture");
    if std::process::Command::new("node").arg("--version").output().is_err() {
        return;
    }
    let checks = r#"
import assert from "node:assert/strict";
assert.equal(shared(), 5);
assert.equal(box(), 6);
assert.equal(pair(2, 4), 6);
assert.equal(unicode().length, 2);
assert.equal(floating(), 43);
assert.equal(square(5), 36);
assert.equal(ready(), "ready");
assert.equal(await iterate(), 10);
assert.equal(caught(), 1);
assert.equal(payload(), 7);
assert.equal(await promises(), 5);
assert.equal(nested(7), 3);
assert.equal(nested(1), 1);
assert.equal(recover(-7), -7);
assert.equal(forward(2), 2);
assert.throws(() => forward(-3), e => e === -3);
"#;
    let output = std::process::Command::new("node")
        .args(["--input-type=module", "-e", &format!("{js}\n{checks}")])
        .output()
        .expect("execute extended proof checks");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}
