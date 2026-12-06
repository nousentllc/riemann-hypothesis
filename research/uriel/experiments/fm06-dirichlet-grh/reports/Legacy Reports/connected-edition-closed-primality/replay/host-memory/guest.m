#import <Foundation/Foundation.h>
#import <Virtualization/Virtualization.h>

@interface Observer : NSObject <VZVirtualMachineDelegate>
@end
@implementation Observer
- (void)guestDidStopVirtualMachine:(VZVirtualMachine *)vm { exit(0); }
- (void)virtualMachine:(VZVirtualMachine *)vm didStopWithError:(NSError *)e {
    fprintf(stderr, "%s\n", e.description.UTF8String); exit(2);
}
@end

int main(int argc, char **argv) {
    if (argc != 3 || !VZVirtualMachine.supported) return 3;
    @autoreleasepool {
        VZVirtualMachineConfiguration *config = [VZVirtualMachineConfiguration new];
        config.CPUCount = 2;
        config.memorySize = 3ULL * 1024 * 1024 * 1024;
        NSURL *(^path)(char *) = ^NSURL *(char *s) {
            return [NSURL fileURLWithPath:[NSString stringWithUTF8String:s]];
        };
        VZLinuxBootLoader *boot = [[VZLinuxBootLoader alloc] initWithKernelURL:path(argv[1])];
        boot.initialRamdiskURL = path(argv[2]);
        boot.commandLine = @"console=hvc0 rdinit=/fm06-init panic=-1 quiet";
        config.bootLoader = boot;
        VZVirtioConsoleDeviceSerialPortConfiguration *console = [[VZVirtioConsoleDeviceSerialPortConfiguration alloc] init];
        console.attachment = [[VZFileHandleSerialPortAttachment alloc] initWithFileHandleForReading:nil
            fileHandleForWriting:[NSFileHandle fileHandleWithStandardOutput]];
        config.serialPorts = @[console];
        config.entropyDevices = @[[[VZVirtioEntropyDeviceConfiguration alloc] init]];
        NSError *error = nil;
        if (![config validateWithError:&error]) {fprintf(stderr,"%s\n",error.description.UTF8String); return 4;}
        static VZVirtualMachine *vm;
        static Observer *observer;
        vm = [[VZVirtualMachine alloc] initWithConfiguration:config];
        observer = [Observer new];
        vm.delegate = observer;
        [vm startWithCompletionHandler:^(NSError *e) {
            if (e) {fprintf(stderr,"%s\n",e.description.UTF8String); exit(5);}
        }];
        dispatch_main();
    }
}
